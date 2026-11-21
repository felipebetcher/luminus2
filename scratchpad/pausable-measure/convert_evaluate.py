#!/usr/bin/env python3
"""Turns the functions of evaluation (`evaluate.rs`) that take the work
into coroutines of the frame stack (`pausable.rs`): each keeps its plain
signature, which drives its coroutine, and the coroutines call each other
by `call!`. Calls out of evaluate.rs stay plain. It reads evaluate.rs as
the commit before the conversion has it:

    git checkout 701f8dd2 -- compiler/crates/luminus_checker/src/evaluate.rs
    python3 convert_evaluate.py [--nest results/evaluate-stacked-edges.txt]
    python3 convert_evaluate.py --forms FORMS.py...

`--forms` takes files, each of which defines FORMS, a text for each
function that replaces this one's (an empty text deletes the function);
it may change NEW, and set TEST and EXTRA, code put beside the macros.
"""
import os, re

HERE = os.path.dirname(os.path.abspath(__file__))
PATH = os.path.join(HERE, "../../compiler/crates/luminus_checker/src/evaluate.rs")

NEW = {}

NEW["evaluate"] = '''
    /// The value of `term`, read in `source` under `instance` and
    /// `environment`.
    pub fn evaluate(
        self,
        work: &mut Work<'_>,
        source: Source,
        instance: Instance,
        environment: Environment,
        term: Term,
    ) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run(work, self.evaluate_c(source, instance, environment, term))
        })
    }

    /// `evaluate`: a resume point (`waiting.rs`).
    fn evaluate_c(
        self,
        source: Source,
        instance: Instance,
        environment: Environment,
        term: Term,
    ) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            let closure = Closure {
                source,
                instance,
                term,
                environment,
            };
            resume_point!(
                resume,
                HOW_evaluate_evaluated,
                Call::Evaluated {
                    closure,
                    read: self.under(()),
                },
                self.evaluated_c(closure),
                Value
            )
        }
    }
'''

NEW["evaluated"] = '''
    /// The value of `closure`: the level of a closure evaluated, a resume
    /// point (`waiting.rs`).
    pub(crate) fn evaluated(self, work: &mut Work<'_>, closure: Closure) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run(work, self.evaluated_c(closure)))
    }

    fn evaluated_c(self, closure: Closure) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            let Some(key) = self.kept(closure) else {
                return call!(resume, self.evaluate_form_c(closure));
            };
            // A value is kept where computing it ended, with the answers it
            // read; read from where it is kept, it reads them again
            // (`waiting.rs`).
            let store = self.store();
            let mark = resume.work().read_mark();
            let kept = match store.evaluations.get(&key) {
                Some(kept) => kept,
                None => {
                    let value = call!(resume, self.evaluate_form_c(closure))?;
                    let kept = Kept {
                        value,
                        reads: resume.work().reads_since(store, mark),
                    };
                    store.evaluations.fill(key, kept);
                    kept
                }
            };
            self.read_again(resume.work(), kept.reads)?;
            Ok(kept.value)
        }
    }
'''

NEW["evaluate_form"] = '''
    fn evaluate_form_c(self, closure: Closure) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            let Closure {
                source,
                instance,
                term,
                environment,
            } = closure;
            resume.work().step()?;
            let block = self.world.source(source);
            let store = self.store();
            Ok(match block.form(term) {
                Form::Variable(index) => {
                    store.lookup(environment, index).ok_or(Wrong::Malformed)?
                }
                Form::Mention(target, site) => {
                    let (global, instance) = self.global(source, instance, target, site);
                    self.mention(global, instance)?
                }
                Form::Sort(class, site) => {
                    let level = match site {
                        None => store.lowest(),
                        Some(site) => self.sort_level(resume.work(), source, instance, site)?,
                    };
                    store.value(Node::Sort { class, level })
                }
                Form::FunctionType { kind, .. } => store.value(Node::FunctionType {
                    kind: known_kind(kind)?,
                    closure,
                }),
                Form::Function { kind, .. } => store.value(Node::Function {
                    kind: known_kind(kind)?,
                    closure,
                }),
                Form::Application {
                    function,
                    arguments,
                } => {
                    let function =
                        call!(resume, self.evaluate_c(source, instance, environment, function))?;
                    let mut values = Vec::with_capacity(arguments.len());
                    for argument in arguments.iter() {
                        let value = call!(
                            resume,
                            self.evaluate_c(source, instance, environment, argument)
                        )?;
                        values.push(value);
                    }
                    call!(resume, self.apply_c(function, Slice::of(&values)))?
                }
                Form::TupleType { .. } => store.value(Node::TupleType(closure)),
                Form::Tuple { fields } => {
                    let mut values = Vec::with_capacity(fields.len());
                    for field in fields.iter() {
                        let value = call!(
                            resume,
                            self.evaluate_c(source, instance, environment, field)
                        )?;
                        values.push(value);
                    }
                    store.value(Node::Tuple(store.values(&values)))
                }
                Form::Projection { value, field } => {
                    let value =
                        call!(resume, self.evaluate_c(source, instance, environment, value))?;
                    call!(resume, self.project_c(value, field))?
                }
                Form::Match { scrutinee, .. } => {
                    let scrutinee =
                        call!(resume, self.evaluate_c(source, instance, environment, scrutinee))?;
                    call!(resume, self.match_value_c(scrutinee, closure))?
                }
                Form::Sequence { statements, .. } => call!(
                    resume,
                    self.sequence_from_c(closure, (statements.start().word(), 0), None)
                )?,
                Form::Number { .. } | Form::Offset { .. } | Form::List { .. } => {
                    self.literal(resume.work(), closure)?
                }
                // A proof nothing opens, of its goal, which is closed
                // (`features/decided.rs`).
                Form::Decided { goal, .. } => {
                    let proposition = call!(
                        resume,
                        self.evaluate_c(source, instance, Environment::EMPTY, goal)
                    )?;
                    store.value(Node::Proof { proposition })
                }
                Form::Cast {
                    from, to, value, ..
                } => {
                    let from = call!(resume, self.evaluate_c(source, instance, environment, from))?;
                    let to = call!(resume, self.evaluate_c(source, instance, environment, to))?;
                    let value =
                        call!(resume, self.evaluate_c(source, instance, environment, value))?;
                    self.cast(from, to, value)
                }
                Form::Ap {
                    family,
                    left,
                    right,
                    ..
                } => {
                    let family =
                        call!(resume, self.evaluate_c(source, instance, environment, family))?;
                    let left = call!(resume, self.evaluate_c(source, instance, environment, left))?;
                    let right =
                        call!(resume, self.evaluate_c(source, instance, environment, right))?;
                    store.value(Node::Ap {
                        family,
                        left,
                        right,
                    })
                }
                Form::Field { at, type_, field } => {
                    let at = call!(resume, self.evaluate_c(source, instance, environment, at))?;
                    let type_ =
                        call!(resume, self.evaluate_c(source, instance, environment, type_))?;
                    call!(resume, self.field_address_c(at, type_, field))?
                }
                Form::Array { .. } => self.array_value(resume.work(), closure)?,
                // A list of cells seen as an array is the list.
                Form::Sized { cells, .. } => {
                    call!(resume, self.evaluate_c(source, instance, environment, cells))?
                }
                // A move gives new tokens, which nothing opens.
                Form::Cut { .. } | Form::Mend { .. } => self.store().value(Node::Waits {
                    head: Head::Moved(closure),
                    spine: Spine::NONE,
                }),
                Form::Unknown { .. } => {
                    return Err(Wrong::Unread(block.tag(term)));
                }
            })
        }
    }
'''

NEW["apply"] = '''
    /// `function` given `arguments`.
    pub fn apply(
        self,
        work: &mut Work<'_>,
        function: Value,
        arguments: &[Value],
    ) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run(work, self.apply_c(function, Slice::of(arguments))))
    }

    fn apply_c(self, function: Value, arguments: Slice<Value>) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            let arguments = arguments.read();
            resume.work().step()?;
            let store = self.store();
            Ok(match store.node(function) {
                Node::Function { closure, .. } => {
                    let block = self.world.source(closure.source);
                    let Form::Function { binders, body, .. } = block.form(closure.term) else {
                        return Err(Wrong::Malformed);
                    };
                    if binders.len() != arguments.len() {
                        return Err(Wrong::Malformed);
                    }
                    let mut environment = closure.environment;
                    for argument in arguments {
                        environment = store.push(environment, *argument);
                    }
                    call!(
                        resume,
                        self.evaluate_c(closure.source, closure.instance, environment, body)
                    )?
                }
                Node::Rigid {
                    global,
                    instance,
                    arguments: given,
                } => {
                    let mut all = store.list(given).to_vec();
                    all.extend_from_slice(arguments);
                    self.constructed(global, instance, &all)
                }
                Node::Waits { head, spine } => store.value(Node::Waits {
                    head,
                    spine: store.extend(spine, Elimination::Apply(store.values(arguments))),
                }),
                // A proof of a function type given its binders is a proof of
                // its result there.
                Node::Proof { proposition } => {
                    let proposition = call!(resume, self.weak_head_c(proposition))?;
                    let Node::FunctionType { closure, .. } = store.node(proposition) else {
                        return Err(Wrong::Malformed);
                    };
                    if self.binders(closure) != arguments.len() {
                        return Err(Wrong::Malformed);
                    }
                    let proposition = call!(resume, self.result_c(closure, Slice::of(arguments)))?;
                    store.value(Node::Proof { proposition })
                }
                Node::Family(family) => resume.work().nested(|work| {
                    self.family_applied(work, store.family_of(family), arguments)
                })?,
                _ => return Err(Wrong::Malformed),
            })
        }
    }
'''

NEW["project"] = '''
    /// The field `field` of `value`.
    pub fn project(self, work: &mut Work<'_>, value: Value, field: u32) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run(work, self.project_c(value, field)))
    }

    fn project_c(self, value: Value, field: u32) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            resume.work().step()?;
            let store = self.store();
            let value = call!(resume, self.weak_head_c(value))?;
            Ok(match store.node(value) {
                Node::Tuple(fields) => *store
                    .list(fields)
                    .get(field as usize)
                    .ok_or(Wrong::Malformed)?,
                // A record: its fields stand after the parameters of its type.
                Node::Rigid {
                    global, arguments, ..
                } => {
                    let parameters = self.parameters_of_constructor(global)?;
                    *store
                        .list(arguments)
                        .get(parameters as usize + field as usize)
                        .ok_or(Wrong::Malformed)?
                }
                Node::Waits { head, spine } => store.value(Node::Waits {
                    head,
                    spine: store.extend(spine, Elimination::Project(field)),
                }),
                _ => return Err(Wrong::Malformed),
            })
        }
    }
'''

NEW["field_address"] = '''
    /// The address of the field `field` of the record in the cell at
    /// `at`, of the type `type_`: a step nothing opens, on an address
    /// that waits (`language/memory.md`, A record in a cell).
    #[allow(dead_code)]
    pub fn field_address(
        self,
        work: &mut Work<'_>,
        at: Value,
        type_: Value,
        field: u32,
    ) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run(work, self.field_address_c(at, type_, field)))
    }

    fn field_address_c(self, at: Value, type_: Value, field: u32) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            resume.work().step()?;
            let store = self.store();
            let at = call!(resume, self.weak_head_c(at))?;
            match store.node(at) {
                Node::Waits { head, spine } => Ok(store.value(Node::Waits {
                    head,
                    spine: store.extend(spine, Elimination::Field { type_, field }),
                })),
                _ => Err(Wrong::Malformed),
            }
        }
    }
'''

NEW["match_value"] = '''
    /// The `match` of `closure` on `scrutinee`: the branch of its
    /// constructor where it is a constructor applied, and a value that
    /// waits where it waits.
    #[allow(dead_code)]
    pub fn match_value(
        self,
        work: &mut Work<'_>,
        scrutinee: Value,
        closure: Closure,
    ) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run(work, self.match_value_c(scrutinee, closure)))
    }

    fn match_value_c(self, scrutinee: Value, closure: Closure) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            resume.work().step()?;
            let store = self.store();
            let scrutinee = call!(resume, self.weak_head_c(scrutinee))?;
            if let Some((global, _, arguments)) = self.rigid_parts(scrutinee) {
                let block = self.world.source(global.source);
                let Some(Declaration::Constructor { number, .. }) =
                    block.declaration(global.member)
                else {
                    return Err(Wrong::Malformed);
                };
                return call!(
                    resume,
                    self.branch_value_c(closure, number, Slice::of(&arguments))
                );
            }
            // A proof the checker is not shown takes the branch its type
            // takes; a value that waits is read so where its head is.
            if let Node::Proof { .. } = store.node(scrutinee)
                && let Ok(Some(arguments)) = caught(
                    resume
                        .work()
                        .nested(|work| self.taken_by_its_type(work, scrutinee)),
                )?
            {
                return call!(resume, self.branch_value_c(closure, 0, Slice::of(&arguments)));
            }
            match store.node(scrutinee) {
                Node::Waits { head, spine } => Ok(store.value(Node::Waits {
                    head,
                    spine: store.extend(spine, Elimination::Match(closure)),
                })),
                // A proof whose type takes no one branch gives a proof of the
                // motive at it: a `match` on a proof gives no data but where
                // its type has one constructor (rule 4 of Rules).
                Node::Proof { .. } | Node::Ap { .. } => {
                    let block = self.world.source(closure.source);
                    let Form::Match { motive, .. } = block.form(closure.term) else {
                        return Err(Wrong::Malformed);
                    };
                    let motive = block.branch_form(motive).body;
                    let environment = store.push(closure.environment, scrutinee);
                    let proposition = call!(
                        resume,
                        self.evaluate_c(closure.source, closure.instance, environment, motive)
                    )?;
                    Ok(store.value(Node::Proof { proposition }))
                }
                _ => Err(Wrong::Malformed),
            }
        }
    }
'''

NEW["branch_value"] = '''
    /// The branch a `match` takes for the constructor `number` applied to
    /// `arguments`, its own or the default.
    fn branch_value_c(
        self,
        closure: Closure,
        number: u32,
        arguments: Slice<Value>,
    ) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            let block = self.world.source(closure.source);
            let Form::Match {
                branches, default, ..
            } = block.form(closure.term)
            else {
                return Err(Wrong::Malformed);
            };
            let branch = branches.get(number).or(default).ok_or(Wrong::Malformed)?;
            call!(resume, self.branch_under_c(closure, branch, arguments))
        }
    }
'''

NEW["branch_under"] = '''
    /// A branch read under `closure`'s environment, given a constructor
    /// applied to `arguments`: its fields are the last of the arguments,
    /// and each hypothesis a proof of what it states.
    fn branch_under_c(
        self,
        closure: Closure,
        branch: luminus_terms::Branch,
        arguments: Slice<Value>,
    ) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            let block = self.world.source(closure.source);
            let form = block.branch_form(branch);
            let environment = call!(
                resume,
                self.fields_and_proofs_c(closure, arguments, form.fields(), form.hypotheses)
            )?;
            call!(
                resume,
                self.evaluate_c(closure.source, closure.instance, environment, form.body)
            )
        }
    }
'''

NEW["fields_and_proofs"] = '''
    /// `closure`'s environment with the last `fields` of `arguments`, then
    /// a proof of what each of `hypotheses` states, read under the names
    /// before it.
    pub(crate) fn fields_and_proofs(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        arguments: &[Value],
        fields: usize,
        hypotheses: luminus_terms::Terms<'_>,
    ) -> Result<Environment, Wrong> {
        work.nested(|work| {
            pausable::run(
                work,
                self.fields_and_proofs_c(closure, Slice::of(arguments), fields, hypotheses),
            )
        })
    }

    fn fields_and_proofs_c(
        self,
        closure: Closure,
        arguments: Slice<Value>,
        fields: usize,
        hypotheses: luminus_terms::Terms<'_>,
    ) -> impl Pausable<Environment> {
        #[coroutine]
        move |mut resume: Resume| {
            let arguments = arguments.read();
            let skipped = arguments
                .len()
                .checked_sub(fields)
                .ok_or(Wrong::Malformed)?;
            let store = self.store();
            let mut environment = self.extended(closure.environment, &arguments[skipped..]);
            for hypothesis in hypotheses.iter() {
                let proposition = call!(
                    resume,
                    self.evaluate_c(closure.source, closure.instance, environment, hypothesis)
                )?;
                environment = store.push(environment, store.value(Node::Proof { proposition }));
            }
            Ok(environment)
        }
    }
'''

NEW["sequence_from"] = '''
    /// The value of a sequence from the statement at `cursor` on, `closure`
    /// the sequence under the environment of the `before` names the
    /// statements before it bind: each statement gives the values of its
    /// names, in a loop, and the result is read under all of them.
    /// `taken`, where it is given, is the value the statement at `cursor`
    /// takes apart.
    ///
    /// A binding's name is its value. Where the checker reads a body, a
    /// value that runs a call that is no term makes its name a new value
    /// in the context (`features/sequences.rs`); a value read here is one
    /// of a body read elsewhere, of a definition that is no action, whose
    /// calls through its function values are terms once those are known
    /// (`language/theory.md`, rule 6 of Rules).
    pub fn sequence_from(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        (cursor, before): (u32, u32),
        taken: Option<Value>,
    ) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run(work, self.sequence_from_c(closure, (cursor, before), taken))
        })
    }

    fn sequence_from_c(
        self,
        closure: Closure,
        (cursor, before): (u32, u32),
        taken: Option<Value>,
    ) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            let block = self.world.source(closure.source);
            let Form::Sequence { statements, result } = block.form(closure.term) else {
                return Err(Wrong::Malformed);
            };
            let store = self.store();
            let (source, instance) = (closure.source, closure.instance);
            let mut taken = taken;
            let mut environment = closure.environment;
            let mut cursor = statements.at(cursor);
            let mut before = before;
            while let Some((statement, next)) = statements.read(cursor) {
                resume.work().step()?;
                let here = Closure {
                    environment,
                    ..closure
                };
                let at = move |before| {
                    store.statement(StatementClosure {
                        closure: here,
                        cursor: cursor.word(),
                        before,
                    })
                };
                match statement {
                    SequenceStatement::Bind { value, .. } => {
                        let value =
                            call!(resume, self.evaluate_c(source, instance, environment, value))?;
                        environment = store.push(environment, value);
                    }
                    SequenceStatement::Open { value, names } => {
                        let value =
                            call!(resume, self.evaluate_c(source, instance, environment, value))?;
                        for field in 0..names.len() as u32 {
                            let projected = call!(resume, self.project_c(value, field))?;
                            environment = store.push(environment, projected);
                        }
                    }
                    // A join point is its head; a label's entry is the value
                    // of the sequence from here.
                    SequenceStatement::Join { value, ends, .. } => {
                        let head = store.value(Node::Waits {
                            head: Head::Join(at(before)),
                            spine: Spine::NONE,
                        });
                        environment = store.push(environment, head);
                        if let Ends::Rest(_) = ends {
                            return call!(
                                resume,
                                self.evaluate_c(source, instance, environment, value)
                            );
                        }
                    }
                    SequenceStatement::Take {
                        value,
                        type_,
                        constructor,
                        names,
                        hypotheses,
                        others,
                        default,
                    } => {
                        let scrutinee = match taken.take() {
                            Some(scrutinee) => scrutinee,
                            None => call!(
                                resume,
                                self.evaluate_c(source, instance, environment, value)
                            )?,
                        };
                        let scrutinee = call!(resume, self.weak_head_c(scrutinee))?;
                        // A proof the checker is not shown is taken apart as
                        // a `match` takes it: by its type where that takes one
                        // constructor, and otherwise to a proof of the motive.
                        let by_type = match store.node(scrutinee) {
                            Node::Proof { .. } => {
                                match caught(
                                    resume
                                        .work()
                                        .nested(|work| self.taken_by_its_type(work, scrutinee)),
                                )? {
                                    Ok(Some(arguments)) => Some((0, arguments)),
                                    Ok(None) | Err(_) => None,
                                }
                            }
                            _ => None,
                        };
                        let parts = match by_type {
                            Some((number, arguments)) => Some((number, arguments)),
                            None => match self.rigid_parts(scrutinee) {
                                Some((global, _, arguments)) => {
                                    let Some(Declaration::Constructor { number, .. }) = self
                                        .world
                                        .source(global.source)
                                        .declaration(global.member)
                                    else {
                                        return Err(Wrong::Malformed);
                                    };
                                    Some((number, arguments))
                                }
                                None => None,
                            },
                        };
                        match (parts, store.node(scrutinee)) {
                            (Some((number, arguments)), _) => {
                                if number != constructor {
                                    let branch =
                                        others.get(number).or(default).ok_or(Wrong::Malformed)?;
                                    return call!(
                                        resume,
                                        self.branch_under_c(here, branch, Slice::of(&arguments))
                                    );
                                }
                                let fields = names
                                    .len()
                                    .checked_sub(hypotheses.len())
                                    .ok_or(Wrong::Malformed)?;
                                environment = call!(
                                    resume,
                                    self.fields_and_proofs_c(
                                        here,
                                        Slice::of(&arguments),
                                        fields,
                                        hypotheses
                                    )
                                )?;
                            }
                            (None, Node::Waits { head, spine }) => {
                                return Ok(store.value(Node::Waits {
                                    head,
                                    spine: store.extend(spine, Elimination::Take(at(before))),
                                }));
                            }
                            (None, Node::Proof { .. } | Node::Ap { .. }) => {
                                let proposition = call!(
                                    resume,
                                    self.evaluate_c(source, instance, environment, type_)
                                )?;
                                return Ok(store.value(Node::Proof { proposition }));
                            }
                            _ => return Err(Wrong::Malformed),
                        }
                    }
                }
                before += statement.slots();
                cursor = next;
            }
            call!(resume, self.evaluate_c(source, instance, environment, result))
        }
    }
'''

NEW["join_opened"] = '''
    /// A join point given the eliminations of `spine`, where it opens: one
    /// that states how its calls go down opens to its function under its
    /// own name; a label, called, to the rest of its sequence under its
    /// name and the arguments. A name not called, and an `unbounded` join
    /// point, stay as they are.
    fn join_opened_c(self, join: Statement, spine: Spine) -> impl Pausable<Option<Value>> {
        #[coroutine]
        move |mut resume: Resume| {
            let store = self.store();
            let statement = store.statement_closure(join);
            let closure = statement.closure;
            let block = self.world.source(closure.source);
            let Form::Sequence { statements, .. } = block.form(closure.term) else {
                return Err(Wrong::Malformed);
            };
            let Some((SequenceStatement::Join { value, ends, .. }, next)) =
                statements.read(statements.at(statement.cursor))
            else {
                return Err(Wrong::Malformed);
            };
            let eliminations = store.eliminations(spine);
            let Some(Elimination::Apply(arguments)) = eliminations.first().copied() else {
                return Ok(None);
            };
            let name = store.value(Node::Waits {
                head: Head::Join(join),
                spine: Spine::NONE,
            });
            let environment = store.push(closure.environment, name);
            let called = match ends {
                Ends::Unbounded => return Ok(None),
                Ends::Order(_) => {
                    let function = call!(
                        resume,
                        self.evaluate_c(closure.source, closure.instance, environment, value)
                    )?;
                    call!(
                        resume,
                        self.apply_c(function, Slice::of(store.list(arguments)))
                    )?
                }
                Ends::Rest(parameters) => {
                    if parameters.len() != store.list(arguments).len() {
                        return Err(Wrong::Malformed);
                    }
                    call!(
                        resume,
                        self.sequence_from_c(
                            Closure {
                                environment: self.extended(environment, store.list(arguments)),
                                ..closure
                            },
                            (next.word(), statement.before + 1 + parameters.len() as u32),
                            None,
                        )
                    )?
                }
            };
            let mut rest = Spine::NONE;
            for elimination in &eliminations[1..] {
                rest = store.extend(rest, *elimination);
            }
            call!(resume, self.eliminated_c(called, rest)).map(Some)
        }
    }
'''

NEW["weak_head"] = '''
    /// `value` with what waits at its head opened: each definition
    /// unfolded, as far as the clock lets it, and each variable a branch
    /// solved read as its solution.
    pub fn weak_head(self, work: &mut Work<'_>, value: Value) -> Result<Value, Wrong> {
        if !matches!(self.store().node(value), Node::Waits { .. }) {
            return Ok(value);
        }
        work.nested(|work| pausable::run(work, self.weak_head_c(value)))
    }

    fn weak_head_c(self, value: Value) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            if !matches!(self.store().node(value), Node::Waits { .. }) {
                return Ok(value);
            }
            resume_point!(
                resume,
                HOW_weak_head_opened,
                Call::Opened(self.under(value)),
                self.opened_c(value),
                Value
            )
        }
    }
'''

NEW["opened"] = '''
    /// The weak head of `value`, which waits: the level of a head opened,
    /// a resume point (`waiting.rs`).
    pub(crate) fn opened(self, work: &mut Work<'_>, value: Value) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run(work, self.opened_c(value)))
    }

    fn opened_c(self, value: Value) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            let store = self.store();
            // The head is kept, for the value and for each it opened to, each
            // with the answers its own opening read (`waiting.rs`).
            let mark = resume.work().read_mark();
            let key = self.under(value);
            let kept = match store.heads.get(&key) {
                Some(kept) => kept,
                None => {
                    let mut opened = vec![(value, mark)];
                    let mut at = value;
                    while let Some(next) = call!(resume, self.open_c(at))? {
                        at = next;
                        opened.push((at, resume.work().read_mark()));
                    }
                    for &(each, from) in &opened[1..] {
                        let reads = resume.work().reads_since(store, from);
                        let _ = store.heads.get_or_compute(self.under(each), &mut (), |_| {
                            Ok::<_, ()>(Kept { value: at, reads })
                        });
                    }
                    let kept = Kept {
                        value: at,
                        reads: resume.work().reads_since(store, mark),
                    };
                    store.heads.fill(key, kept);
                    kept
                }
            };
            self.read_again(resume.work(), kept.reads)?;
            Ok(kept.value)
        }
    }
'''

NEW["open"] = '''
    /// `value` with what waits at its head opened one step: a variable a
    /// branch solved read as its solution, a call the rules compute
    /// computed (`number_values.rs`, `declared.rs`), a definition
    /// unfolded as far as the clock lets it. None where its head opens no
    /// further.
    pub fn open(self, work: &mut Work<'_>, value: Value) -> Result<Option<Value>, Wrong> {
        if !matches!(self.store().node(value), Node::Waits { .. }) {
            return Ok(None);
        }
        work.nested(|work| pausable::run(work, self.open_c(value)))
    }

    fn open_c(self, value: Value) -> impl Pausable<Option<Value>> {
        #[coroutine]
        move |mut resume: Resume| {
            if !matches!(self.store().node(value), Node::Waits { .. }) {
                return Ok(None);
            }
            resume_point!(
                resume,
                HOW_open_stepped,
                Call::Stepped(self.under(value)),
                self.stepped_c(value),
                Option<Value>
            )
        }
    }
'''

NEW["stepped"] = '''
    /// `value`, which waits, opened one step: the level of a head opened
    /// one step, a resume point (`waiting.rs`).
    pub(crate) fn stepped(self, work: &mut Work<'_>, value: Value) -> Result<Option<Value>, Wrong> {
        work.nested(|work| pausable::run(work, self.stepped_c(value)))
    }

    fn stepped_c(self, value: Value) -> impl Pausable<Option<Value>> {
        #[coroutine]
        move |mut resume: Resume| {
            let store = self.store();
            let Node::Waits { head, spine } = store.node(value) else {
                return Ok(None);
            };
            let opened = match head {
                Head::Variable(level) => match self.store().refined(self.refinements, level) {
                    Some(solution) => {
                        resume.work().step()?;
                        return call!(resume, self.eliminated_c(solution, spine)).map(Some);
                    }
                    None => None,
                },
                Head::Global(global, instance) => {
                    match resume
                        .work()
                        .nested(|work| self.computed(work, global, instance, spine))?
                    {
                        Some(computed) => Some(computed),
                        None => resume
                            .work()
                            .nested(|work| self.call_opened(work, global, instance, spine))?,
                    }
                }
                Head::Cast(cast) => resume
                    .work()
                    .nested(|work| self.cast_opened(work, cast, spine))?,
                Head::Join(statement) => call!(resume, self.join_opened_c(statement, spine))?,
                Head::Repeated(_) | Head::Moved(_) => None,
            };
            let opened = match opened {
                Some(opened) => Some(opened),
                None => call!(resume, self.match_by_type_c(head, spine))?,
            };
            if opened.is_some() {
                resume.work().step()?;
            }
            Ok(opened)
        }
    }
'''

NEW["match_by_type"] = '''
    /// A value that waits, at the first `match` in its spine read as the
    /// branch its scrutinee's type takes (`equality.rs`,
    /// `taken_by_its_type`): none where there is none, or the type takes
    /// none.
    fn match_by_type_c(self, head: Head, spine: Spine) -> impl Pausable<Option<Value>> {
        #[coroutine]
        move |mut resume: Resume| {
            let store = self.store();
            let eliminations = store.eliminations(spine);
            let Some(at) = eliminations
                .iter()
                .position(|elimination| matches!(elimination, Elimination::Match(_)))
            else {
                return Ok(None);
            };
            let Elimination::Match(closure) = eliminations[at] else {
                return Ok(None);
            };
            let mut before = Spine::NONE;
            for elimination in &eliminations[..at] {
                before = store.extend(before, *elimination);
            }
            let scrutinee = store.value(Node::Waits {
                head,
                spine: before,
            });
            // A type not found takes no branch by its type.
            let Ok(Some(arguments)) = caught(self.taken_by_its_type(resume.work(), scrutinee))?
            else {
                return Ok(None);
            };
            let taken = call!(resume, self.branch_value_c(closure, 0, Slice::of(&arguments)))?;
            call!(
                resume,
                self.eliminate_c(taken, Slice::of(&eliminations[at + 1..]))
            )
            .map(Some)
        }
    }
'''

NEW["eliminated"] = '''
    /// `value` given the eliminations of `spine`, outermost first.
    #[allow(dead_code)]
    pub fn eliminated(
        self,
        work: &mut Work<'_>,
        value: Value,
        spine: Spine,
    ) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run(work, self.eliminated_c(value, spine)))
    }

    fn eliminated_c(self, value: Value, spine: Spine) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            let eliminations = self.store().eliminations(spine);
            call!(resume, self.eliminate_c(value, Slice::of(&eliminations)))
        }
    }
'''

NEW["eliminate"] = '''
    /// `value` given `eliminations`, in order.
    pub fn eliminate(
        self,
        work: &mut Work<'_>,
        value: Value,
        eliminations: &[Elimination],
    ) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run(work, self.eliminate_c(value, Slice::of(eliminations))))
    }

    fn eliminate_c(self, value: Value, eliminations: Slice<Elimination>) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            let eliminations = eliminations.read();
            let mut value = value;
            for &elimination in eliminations {
                value = match elimination {
                    Elimination::Apply(arguments) => {
                        let arguments = self.store().list(arguments).to_vec();
                        call!(resume, self.apply_c(value, Slice::of(&arguments)))?
                    }
                    Elimination::Project(field) => call!(resume, self.project_c(value, field))?,
                    Elimination::Field { type_, field } => {
                        call!(resume, self.field_address_c(value, type_, field))?
                    }
                    Elimination::Match(closure) => {
                        call!(resume, self.match_value_c(value, closure))?
                    }
                    Elimination::Take(statement) => {
                        let statement = self.store().statement_closure(statement);
                        call!(
                            resume,
                            self.sequence_from_c(
                                statement.closure,
                                (statement.cursor, statement.before),
                                Some(value),
                            )
                        )?
                    }
                };
            }
            Ok(value)
        }
    }
'''

NEW["binder_type"] = '''
    /// The type of binder `index` of a function type or a tuple type, with
    /// `before` the values of the binders before it.
    pub fn binder_type(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        before: &[Value],
    ) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run(work, self.binder_type_c(closure, Slice::of(before))))
    }

    fn binder_type_c(self, closure: Closure, before: Slice<Value>) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            let before = before.read();
            let block = self.world.source(closure.source);
            let binders = match block.form(closure.term) {
                Form::FunctionType { binders, .. }
                | Form::Function { binders, .. }
                | Form::TupleType { binders } => binders,
                _ => return Err(Wrong::Malformed),
            };
            let binder = binders.get(before.len());
            let environment = self.extended(closure.environment, before);
            call!(
                resume,
                self.evaluate_c(closure.source, closure.instance, environment, binder.type_)
            )
        }
    }
'''

NEW["result"] = '''
    /// The result of a function type, given the value of every binder.
    pub fn result(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        binders: &[Value],
    ) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run(work, self.result_c(closure, Slice::of(binders))))
    }

    fn result_c(self, closure: Closure, binders: Slice<Value>) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            let binders = binders.read();
            let block = self.world.source(closure.source);
            let Form::FunctionType { result, .. } = block.form(closure.term) else {
                return Err(Wrong::Malformed);
            };
            let environment = self.extended(closure.environment, binders);
            call!(
                resume,
                self.evaluate_c(closure.source, closure.instance, environment, result)
            )
        }
    }
'''

HEADER = '''
/// A call of a resume point in a coroutine (`waiting.rs`,
/// `Work::resume_point`): what the frame being taken up hands back, or
/// `LEVEL` called, its result recorded, or the frame of `CALL` noted
/// where it stopped.
#[allow(unused_macros)]
macro_rules! resume_point {
    ($resume:ident, $how:ident, $call:expr, $level:expr, $type:ty) => {{
        if let Some((gave, _)) = $resume.work().handed_back() {
            return gave.map(<$type as Recorded>::taken);
        }
        let mark = $resume.work().mark();
        let result = $how!($resume, $level);
        match result {
            Err(Wrong::Stopped) => $resume.work().stopped_in(mark, $call),
            result => $resume
                .work()
                .ended(mark, result.map(Recorded::given), &[]),
        }
        result
    }};
}
'''

TEST = '\n#[cfg(test)]\nmod frame_sizes {\n    use super::*;\n\n    /// The bytes of what `make` gives, never called.\n    fn bytes<A, R>(_: impl FnOnce(A) -> R) -> usize {\n        std::mem::size_of::<R>()\n    }\n\n    /// The bytes of each coroutine of evaluation, as the frame stack\n    /// holds it: `cargo test -p luminus_checker frame_sizes -- --nocapture`.\n    #[test]\n    fn frame_sizes() {\n        let sizes = [\n            ("evaluate", bytes(|(r, s, i, e, t): (Reader<\'_, \'_>, Source, Instance, Environment, Term)| r.evaluate_c(s, i, e, t))),\n            ("evaluated", bytes(|(r, c): (Reader<\'_, \'_>, Closure)| r.evaluated_c(c))),\n            ("evaluate_form", bytes(|(r, c): (Reader<\'_, \'_>, Closure)| r.evaluate_form_c(c))),\n            ("apply", bytes(|(r, v, a): (Reader<\'_, \'_>, Value, Slice<Value>)| r.apply_c(v, a))),\n            ("project", bytes(|(r, v): (Reader<\'_, \'_>, Value)| r.project_c(v, 0))),\n            ("field_address", bytes(|(r, v): (Reader<\'_, \'_>, Value)| r.field_address_c(v, v, 0))),\n            ("match_value", bytes(|(r, v, c): (Reader<\'_, \'_>, Value, Closure)| r.match_value_c(v, c))),\n            ("branch_value", bytes(|(r, c, a): (Reader<\'_, \'_>, Closure, Slice<Value>)| r.branch_value_c(c, 0, a))),\n            ("branch_under", bytes(|(r, c, b, a): (Reader<\'_, \'_>, Closure, luminus_terms::Branch, Slice<Value>)| r.branch_under_c(c, b, a))),\n            ("fields_and_proofs", bytes(|(r, c, a, h): (Reader<\'_, \'_>, Closure, Slice<Value>, luminus_terms::Terms<\'_>)| r.fields_and_proofs_c(c, a, 0, h))),\n            ("sequence_from", bytes(|(r, c): (Reader<\'_, \'_>, Closure)| r.sequence_from_c(c, (0, 0), None))),\n            ("join_opened", bytes(|(r, s, p): (Reader<\'_, \'_>, Statement, Spine)| r.join_opened_c(s, p))),\n            ("weak_head", bytes(|(r, v): (Reader<\'_, \'_>, Value)| r.weak_head_c(v))),\n            ("opened", bytes(|(r, v): (Reader<\'_, \'_>, Value)| r.opened_c(v))),\n            ("open", bytes(|(r, v): (Reader<\'_, \'_>, Value)| r.open_c(v))),\n            ("stepped", bytes(|(r, v): (Reader<\'_, \'_>, Value)| r.stepped_c(v))),\n            ("match_by_type", bytes(|(r, h, p): (Reader<\'_, \'_>, Head, Spine)| r.match_by_type_c(h, p))),\n            ("eliminated", bytes(|(r, v, p): (Reader<\'_, \'_>, Value, Spine)| r.eliminated_c(v, p))),\n            ("eliminate", bytes(|(r, v, e): (Reader<\'_, \'_>, Value, Slice<Elimination>)| r.eliminate_c(v, e))),\n            ("binder_type", bytes(|(r, c, b): (Reader<\'_, \'_>, Closure, Slice<Value>)| r.binder_type_c(c, b))),\n            ("result", bytes(|(r, c, b): (Reader<\'_, \'_>, Closure, Slice<Value>)| r.result_c(c, b))),\n        ];\n        let reader = std::mem::size_of::<Reader<\'_, \'_>>();\n        println!("Reader {reader} B, Closure {} B, Value {} B", std::mem::size_of::<Closure>(), std::mem::size_of::<Value>());\n        for (name, size) in sizes {\n            println!("frame\\t{name}\\t{size}");\n        }\n    }\n}\n'

def span(lines, name):
    """The lines of the function `name`, its doc comment with it."""
    pattern = re.compile(rf"^    (pub(\(crate\))? )?fn {name}\b")
    at = next(i for i, line in enumerate(lines) if pattern.match(line))
    start = at
    while lines[start - 1].lstrip().startswith("///") or lines[start - 1].lstrip().startswith("#["):
        start -= 1
    end = next(i for i in range(at, len(lines)) if lines[i] == "    }")
    return start, end + 1

# With `--nest EDGES`, a call on an edge EDGES does not list (`caller
# callee calls` lines, from subgraph.py) nests the callee in the caller.
import sys
stacked = None
if "--nest" in sys.argv:
    stacked = set()
    for line in open(sys.argv[sys.argv.index("--nest") + 1]):
        if not line.startswith("#") and line.strip():
            caller, callee, _ = line.split()
            stacked.add((caller, callee))
for name in list(NEW):
    def how(match):
        callee = match.group(2)
        if stacked is None or (name, callee) in stacked:
            return match.group(0)
        return "nest!(" + match.group(1) + "self." + callee + "_c("
    NEW[name] = re.sub(r"call!\((\s*resume,\s*)self\.(\w+)_c\(", how, NEW[name])
    for caller, callee in (("evaluate", "evaluated"), ("weak_head", "opened"), ("open", "stepped")):
        nests = stacked is not None and (caller, callee) not in stacked
        NEW[name] = NEW[name].replace(f"HOW_{caller}_{callee}", "nest" if nests else "call")

EXTRA = ""
if "--forms" in sys.argv:
    for path in sys.argv[sys.argv.index("--forms") + 1:]:
        scope = {"NEW": NEW, "TEST": TEST}
        exec(open(path).read(), scope)
        NEW.update(scope["FORMS"])
        TEST = scope.get("TEST", TEST)
        EXTRA += scope.get("EXTRA", "")

text = open(PATH).read()
lines = text.split("\n")
for name, new in NEW.items():
    start, end = span(lines, name)
    lines[start:end] = new.strip("\n").split("\n")
text = "\n".join(lines)
text = text.replace(
    "use crate::waiting::{Call, Work, caught};",
    "#[allow(unused_imports)]\nuse crate::pausable::{\n    self, Pausable, Resume, Slice, Start, Values, call, done_try, nest, tri, wait,\n};\n"
    "#[allow(unused_imports)]\nuse crate::waiting::{Call, Mark, RECORDS, Recorded, Work, caught};",
)
text = text.replace("\n/// Where a computation reads:", HEADER + EXTRA + "\n/// Where a computation reads:", 1)
text = text.replace(
    "//! Time: O(the steps of the computation)",
    "//! Each function that takes the work is a coroutine of the frame stack\n"
    "//! (`pausable.rs`) beside the plain function that drives it, and the\n"
    "//! coroutines call each other by `call!`.\n//!\n"
    "//! Time: O(the steps of the computation)",
    1,
)
text = text.rstrip("\n") + "\n" + TEST
# A function the forms delete leaves its doc comment's blank line.
text = re.sub(r"\n\n\n+", "\n\n", text)
open(PATH, "w").write(text)
print("converted", len(NEW), "functions")
