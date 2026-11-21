# The functions of evaluation in start form (`convert_evaluate.py --forms
# forms_start.py`): what a macro writes of a pausable function so that a
# call that ends before it reaches a call that may wait pushes no frame.
#
# The rule, written by hand here as a macro would apply it:
#
# - `f(ARGS)` becomes `f_start(resume, ARGS) -> Start<RESULT>`, plain code.
#   Its statements run as written until the first statement that holds an
#   `.await`; `?` there gives `Start::Done(Err(..))` (`done_try!`), and a
#   value `Start::Done(..)`.
# - Where that statement branches (`match`, `if`, `let .. else`), the
#   branches with no `.await` stay plain, and each branch with one becomes
#   `return begin(resume, COROUTINE)`, COROUTINE that branch and every
#   statement after the branching one, written as a coroutine. A loop
#   whose body awaits is not split: where its first turn is known not to
#   run (an iterator that is empty), the plain part goes on; otherwise the
#   loop and what follows it are the coroutine.
# - `return CALL.await` and a tail `Ok(CALL.await?)` forward the callee's
#   start (`return callee_start(..)`), no frame for the caller, unless an
#   argument borrows a local of the caller (a `Slice` of a `Vec` it made),
#   which the caller's frame must keep.
# - In a coroutine, `CALL.await` is `wait!(resume, callee_start(..))`: no
#   frame where the callee ends in its plain part.
# - `begin` runs the coroutine at once in place, reserving its frame, and
#   writes it to the frame only where it yields.

TEST = ""

FORMS = {}

FORMS["evaluate"] = '''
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
            pausable::run_start(work, |resume| {
                self.evaluate_start(resume, source, instance, environment, term)
            })
        })
    }

    /// `evaluate`: a resume point (`waiting.rs`).
    fn evaluate_start(
        self,
        resume: Resume,
        source: Source,
        instance: Instance,
        environment: Environment,
        term: Term,
    ) -> Start<Result<Value, Wrong>> {
        let closure = Closure {
            source,
            instance,
            term,
            environment,
        };
        if !RECORDS {
            return self.evaluated_start(resume, closure);
        }
        if let Some((gave, _)) = resume.work().handed_back() {
            return Start::Done(gave.map(<Value as Recorded>::taken));
        }
        let mark = resume.work().mark();
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let result = wait!(resume, self.evaluated_start(resume, closure));
                match result {
                    Err(Wrong::Stopped) => resume.work().stopped_in(
                        mark,
                        Call::Evaluated {
                            closure,
                            read: self.under(()),
                        },
                    ),
                    result => resume.work().ended(mark, result.map(Recorded::given), &[]),
                }
                result
            },
        )
    }
'''

FORMS["evaluated"] = '''
    /// The value of `closure`: the level of a closure evaluated, a resume
    /// point (`waiting.rs`).
    pub(crate) fn evaluated(self, work: &mut Work<'_>, closure: Closure) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run_start(work, |resume| self.evaluated_start(resume, closure)))
    }

    fn evaluated_start(self, resume: Resume, closure: Closure) -> Start<Result<Value, Wrong>> {
        let Some(key) = self.kept(closure) else {
            return self.evaluate_form_start(resume, closure);
        };
        // A value is kept where computing it ended, with the answers it
        // read; read from where it is kept, it reads them again
        // (`waiting.rs`).
        let store = self.store();
        let mark = resume.work().read_mark();
        let kept = match store.evaluations.get(&key) {
            Some(kept) => kept,
            None => {
                return pausable::begin(
                    resume,
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {
                        let value = wait!(resume, self.evaluate_form_start(resume, closure))?;
                        let kept = Kept {
                            value,
                            reads: resume.work().reads_since(store, mark),
                        };
                        store.evaluations.fill(key, kept);
                        self.read_again(resume.work(), kept.reads)?;
                        Ok(kept.value)
                    },
                );
            }
        };
        Start::Done(self.read_again(resume.work(), kept.reads).map(|()| kept.value))
    }
'''

FORMS["evaluate_form"] = '''
    fn evaluate_form_start(self, resume: Resume, closure: Closure) -> Start<Result<Value, Wrong>> {
        let Closure {
            source,
            instance,
            term,
            environment,
        } = closure;
        done_try!(resume.work().step());
        let block = self.world.source(source);
        let store = self.store();
        let value = match block.form(term) {
            Form::Variable(index) => {
                done_try!(store.lookup(environment, index).ok_or(Wrong::Malformed))
            }
            Form::Mention(target, site) => {
                let (global, instance) = self.global(source, instance, target, site);
                done_try!(self.mention(global, instance))
            }
            Form::Sort(class, site) => {
                let level = match site {
                    None => store.lowest(),
                    Some(site) => done_try!(self.sort_level(resume.work(), source, instance, site)),
                };
                store.value(Node::Sort { class, level })
            }
            Form::FunctionType { kind, .. } => store.value(Node::FunctionType {
                kind: done_try!(known_kind(kind)),
                closure,
            }),
            Form::Function { kind, .. } => store.value(Node::Function {
                kind: done_try!(known_kind(kind)),
                closure,
            }),
            Form::Application {
                function,
                arguments,
            } => {
                return pausable::begin(
                    resume,
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {
                        let function = wait!(
                            resume,
                            self.evaluate_start(resume, source, instance, environment, function)
                        )?;
                        let mut values = Vec::with_capacity(arguments.len());
                        for argument in arguments.iter() {
                            let value = wait!(
                                resume,
                                self.evaluate_start(resume, source, instance, environment, argument)
                            )?;
                            values.push(value);
                        }
                        wait!(resume, self.apply_start(resume, function, Slice::of(&values)))
                    },
                );
            }
            Form::TupleType { .. } => store.value(Node::TupleType(closure)),
            Form::Tuple { fields } => {
                return pausable::begin(
                    resume,
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {
                        let mut values = Vec::with_capacity(fields.len());
                        for field in fields.iter() {
                            let value = wait!(
                                resume,
                                self.evaluate_start(resume, source, instance, environment, field)
                            )?;
                            values.push(value);
                        }
                        Ok(store.value(Node::Tuple(store.values(&values))))
                    },
                );
            }
            Form::Projection { value, field } => {
                return pausable::begin(
                    resume,
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {
                        let value = wait!(
                            resume,
                            self.evaluate_start(resume, source, instance, environment, value)
                        )?;
                        wait!(resume, self.project_start(resume, value, field))
                    },
                );
            }
            Form::Match { scrutinee, .. } => {
                return pausable::begin(
                    resume,
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {
                        let scrutinee = wait!(
                            resume,
                            self.evaluate_start(resume, source, instance, environment, scrutinee)
                        )?;
                        wait!(resume, self.match_value_start(resume, scrutinee, closure))
                    },
                );
            }
            Form::Sequence { statements, .. } => {
                return self.sequence_from_start(
                    resume,
                    closure,
                    (statements.start().word(), 0),
                    None,
                );
            }
            Form::Number { .. } | Form::Offset { .. } | Form::List { .. } => {
                done_try!(self.literal(resume.work(), closure))
            }
            // A proof nothing opens, of its goal, which is closed
            // (`features/decided.rs`).
            Form::Decided { goal, .. } => {
                return pausable::begin(
                    resume,
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {
                        let proposition = wait!(
                            resume,
                            self.evaluate_start(resume, source, instance, Environment::EMPTY, goal)
                        )?;
                        Ok(store.value(Node::Proof { proposition }))
                    },
                );
            }
            Form::Cast {
                from, to, value, ..
            } => {
                return pausable::begin(
                    resume,
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {
                        let from = wait!(
                            resume,
                            self.evaluate_start(resume, source, instance, environment, from)
                        )?;
                        let to = wait!(
                            resume,
                            self.evaluate_start(resume, source, instance, environment, to)
                        )?;
                        let value = wait!(
                            resume,
                            self.evaluate_start(resume, source, instance, environment, value)
                        )?;
                        Ok(self.cast(from, to, value))
                    },
                );
            }
            Form::Ap {
                family,
                left,
                right,
                ..
            } => {
                return pausable::begin(
                    resume,
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {
                        let family = wait!(
                            resume,
                            self.evaluate_start(resume, source, instance, environment, family)
                        )?;
                        let left = wait!(
                            resume,
                            self.evaluate_start(resume, source, instance, environment, left)
                        )?;
                        let right = wait!(
                            resume,
                            self.evaluate_start(resume, source, instance, environment, right)
                        )?;
                        Ok(store.value(Node::Ap {
                            family,
                            left,
                            right,
                        }))
                    },
                );
            }
            Form::Field { at, type_, field } => {
                return pausable::begin(
                    resume,
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {
                        let at = wait!(
                            resume,
                            self.evaluate_start(resume, source, instance, environment, at)
                        )?;
                        let type_ = wait!(
                            resume,
                            self.evaluate_start(resume, source, instance, environment, type_)
                        )?;
                        wait!(resume, self.field_address_start(resume, at, type_, field))
                    },
                );
            }
            Form::Array { .. } => done_try!(self.array_value(resume.work(), closure)),
            // A list of cells seen as an array is the list.
            Form::Sized { cells, .. } => {
                return self.evaluate_start(resume, source, instance, environment, cells);
            }
            // A move gives new tokens, which nothing opens.
            Form::Cut { .. } | Form::Mend { .. } => store.value(Node::Waits {
                head: Head::Moved(closure),
                spine: Spine::NONE,
            }),
            Form::Unknown { .. } => {
                return Start::Done(Err(Wrong::Unread(block.tag(term))));
            }
        };
        Start::Done(Ok(value))
    }
'''

FORMS["apply"] = '''
    /// `function` given `arguments`.
    pub fn apply(
        self,
        work: &mut Work<'_>,
        function: Value,
        arguments: &[Value],
    ) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| {
                self.apply_start(resume, function, Slice::of(arguments))
            })
        })
    }

    pub(crate) fn apply_start(
        self,
        resume: Resume,
        function: Value,
        arguments: Slice<Value>,
    ) -> Start<Result<Value, Wrong>> {
        let values = arguments.read();
        done_try!(resume.work().step());
        let store = self.store();
        let value = match store.node(function) {
            Node::Function { closure, .. } => {
                let block = self.world.source(closure.source);
                let Form::Function { binders, body, .. } = block.form(closure.term) else {
                    return Start::Done(Err(Wrong::Malformed));
                };
                if binders.len() != values.len() {
                    return Start::Done(Err(Wrong::Malformed));
                }
                let mut environment = closure.environment;
                for argument in values {
                    environment = store.push(environment, *argument);
                }
                return self.evaluate_start(
                    resume,
                    closure.source,
                    closure.instance,
                    environment,
                    body,
                );
            }
            Node::Rigid {
                global,
                instance,
                arguments: given,
            } => {
                let mut all = store.list(given).to_vec();
                all.extend_from_slice(values);
                self.constructed(global, instance, &all)
            }
            Node::Waits { head, spine } => store.value(Node::Waits {
                head,
                spine: store.extend(spine, Elimination::Apply(store.values(values))),
            }),
            // A proof of a function type given its binders is a proof of
            // its result there.
            Node::Proof { proposition } => {
                return pausable::begin(
                    resume,
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {
                        let proposition = wait!(resume, self.weak_head_start(resume, proposition))?;
                        let Node::FunctionType { closure, .. } = store.node(proposition) else {
                            return Err(Wrong::Malformed);
                        };
                        if self.binders(closure) != arguments.read().len() {
                            return Err(Wrong::Malformed);
                        }
                        let proposition = wait!(resume, self.result_start(resume, closure, arguments))?;
                        Ok(store.value(Node::Proof { proposition }))
                    },
                );
            }
            Node::Family(family) => done_try!(resume.work().nested(|work| {
                self.family_applied(work, store.family_of(family), values)
            })),
            _ => return Start::Done(Err(Wrong::Malformed)),
        };
        Start::Done(Ok(value))
    }
'''

FORMS["project"] = '''
    /// The field `field` of `value`.
    pub fn project(self, work: &mut Work<'_>, value: Value, field: u32) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run_start(work, |resume| self.project_start(resume, value, field)))
    }

    pub(crate) fn project_start(self, resume: Resume, value: Value, field: u32) -> Start<Result<Value, Wrong>> {
        done_try!(resume.work().step());
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let store = self.store();
                let value = wait!(resume, self.weak_head_start(resume, value))?;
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
            },
        )
    }
'''

FORMS["field_address"] = '''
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
        work.nested(|work| {
            pausable::run_start(work, |resume| self.field_address_start(resume, at, type_, field))
        })
    }

    fn field_address_start(
        self,
        resume: Resume,
        at: Value,
        type_: Value,
        field: u32,
    ) -> Start<Result<Value, Wrong>> {
        done_try!(resume.work().step());
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let store = self.store();
                let at = wait!(resume, self.weak_head_start(resume, at))?;
                match store.node(at) {
                    Node::Waits { head, spine } => Ok(store.value(Node::Waits {
                        head,
                        spine: store.extend(spine, Elimination::Field { type_, field }),
                    })),
                    _ => Err(Wrong::Malformed),
                }
            },
        )
    }
'''

FORMS["match_value"] = '''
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
        work.nested(|work| {
            pausable::run_start(work, |resume| self.match_value_start(resume, scrutinee, closure))
        })
    }

    fn match_value_start(
        self,
        resume: Resume,
        scrutinee: Value,
        closure: Closure,
    ) -> Start<Result<Value, Wrong>> {
        done_try!(resume.work().step());
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let store = self.store();
                let scrutinee = wait!(resume, self.weak_head_start(resume, scrutinee))?;
                if let Some((global, _, arguments)) = self.rigid_parts(scrutinee) {
                    let block = self.world.source(global.source);
                    let Some(Declaration::Constructor { number, .. }) =
                        block.declaration(global.member)
                    else {
                        return Err(Wrong::Malformed);
                    };
                    return wait!(
                        resume,
                        self.branch_value_start(resume, closure, number, Slice::of(&arguments))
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
                    return wait!(
                        resume,
                        self.branch_value_start(resume, closure, 0, Slice::of(&arguments))
                    );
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
                        let proposition = wait!(
                            resume,
                            self.evaluate_start(
                                resume,
                                closure.source,
                                closure.instance,
                                environment,
                                motive
                            )
                        )?;
                        Ok(store.value(Node::Proof { proposition }))
                    }
                    _ => Err(Wrong::Malformed),
                }
            },
        )
    }
'''

FORMS["branch_value"] = '''
    /// The branch a `match` takes for the constructor `number` applied to
    /// `arguments`, its own or the default.
    fn branch_value_start(
        self,
        resume: Resume,
        closure: Closure,
        number: u32,
        arguments: Slice<Value>,
    ) -> Start<Result<Value, Wrong>> {
        let block = self.world.source(closure.source);
        let Form::Match {
            branches, default, ..
        } = block.form(closure.term)
        else {
            return Start::Done(Err(Wrong::Malformed));
        };
        let branch = done_try!(branches.get(number).or(default).ok_or(Wrong::Malformed));
        self.branch_under_start(resume, closure, branch, arguments)
    }
'''

FORMS["branch_under"] = '''
    /// A branch read under `closure`'s environment, given a constructor
    /// applied to `arguments`: its fields are the last of the arguments,
    /// and each hypothesis a proof of what it states.
    fn branch_under_start(
        self,
        resume: Resume,
        closure: Closure,
        branch: luminus_terms::Branch,
        arguments: Slice<Value>,
    ) -> Start<Result<Value, Wrong>> {
        let block = self.world.source(closure.source);
        let form = block.branch_form(branch);
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let environment = wait!(
                    resume,
                    self.fields_and_proofs_start(
                        resume,
                        closure,
                        arguments,
                        form.fields(),
                        form.hypotheses
                    )
                )?;
                wait!(
                    resume,
                    self.evaluate_start(
                        resume,
                        closure.source,
                        closure.instance,
                        environment,
                        form.body
                    )
                )
            },
        )
    }
'''

FORMS["fields_and_proofs"] = '''
    /// `closure`'s environment with the last `fields` of `arguments`, then
    /// a proof of what each of `hypotheses` states, read under the names
    /// before it.
    #[allow(dead_code)]
    pub(crate) fn fields_and_proofs(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        arguments: &[Value],
        fields: usize,
        hypotheses: luminus_terms::Terms<'_>,
    ) -> Result<Environment, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| {
                self.fields_and_proofs_start(resume, closure, Slice::of(arguments), fields, hypotheses)
            })
        })
    }

    pub(crate) fn fields_and_proofs_start(
        self,
        resume: Resume,
        closure: Closure,
        arguments: Slice<Value>,
        fields: usize,
        hypotheses: luminus_terms::Terms<'_>,
    ) -> Start<Result<Environment, Wrong>> {
        let arguments = arguments.read();
        let skipped = done_try!(arguments.len().checked_sub(fields).ok_or(Wrong::Malformed));
        let environment = self.extended(closure.environment, &arguments[skipped..]);
        // A loop that waits: where its first turn does not run, the plain
        // part goes on.
        let mut remaining = hypotheses.iter();
        let Some(first) = remaining.next() else {
            return Start::Done(Ok(environment));
        };
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Environment, Wrong> {
                let store = self.store();
                let mut environment = environment;
                let mut remaining = remaining;
                let mut next = Some(first);
                while let Some(hypothesis) = next {
                    let proposition = wait!(
                        resume,
                        self.evaluate_start(
                            resume,
                            closure.source,
                            closure.instance,
                            environment,
                            hypothesis
                        )
                    )?;
                    environment = store.push(environment, store.value(Node::Proof { proposition }));
                    next = remaining.next();
                }
                Ok(environment)
            },
        )
    }
'''

FORMS["sequence_from"] = '''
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
    #[allow(dead_code)]
    pub fn sequence_from(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        (cursor, before): (u32, u32),
        taken: Option<Value>,
    ) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| {
                self.sequence_from_start(resume, closure, (cursor, before), taken)
            })
        })
    }

    pub(crate) fn sequence_from_start(
        self,
        resume: Resume,
        closure: Closure,
        (cursor, before): (u32, u32),
        taken: Option<Value>,
    ) -> Start<Result<Value, Wrong>> {
        let block = self.world.source(closure.source);
        let Form::Sequence { statements, result } = block.form(closure.term) else {
            return Start::Done(Err(Wrong::Malformed));
        };
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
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
                            let value = wait!(
                                resume,
                                self.evaluate_start(resume, source, instance, environment, value)
                            )?;
                            environment = store.push(environment, value);
                        }
                        SequenceStatement::Open { value, names } => {
                            let value = wait!(
                                resume,
                                self.evaluate_start(resume, source, instance, environment, value)
                            )?;
                            for field in 0..names.len() as u32 {
                                let projected =
                                    wait!(resume, self.project_start(resume, value, field))?;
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
                                return wait!(
                                    resume,
                                    self.evaluate_start(resume, source, instance, environment, value)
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
                                None => wait!(
                                    resume,
                                    self.evaluate_start(resume, source, instance, environment, value)
                                )?,
                            };
                            let scrutinee = wait!(resume, self.weak_head_start(resume, scrutinee))?;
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
                                        let branch = others
                                            .get(number)
                                            .or(default)
                                            .ok_or(Wrong::Malformed)?;
                                        return wait!(
                                            resume,
                                            self.branch_under_start(
                                                resume,
                                                here,
                                                branch,
                                                Slice::of(&arguments)
                                            )
                                        );
                                    }
                                    let fields = names
                                        .len()
                                        .checked_sub(hypotheses.len())
                                        .ok_or(Wrong::Malformed)?;
                                    environment = wait!(
                                        resume,
                                        self.fields_and_proofs_start(
                                            resume,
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
                                    let proposition = wait!(
                                        resume,
                                        self.evaluate_start(resume, source, instance, environment, type_)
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
                wait!(
                    resume,
                    self.evaluate_start(resume, source, instance, environment, result)
                )
            },
        )
    }
'''

FORMS["join_opened"] = '''
    /// A join point given the eliminations of `spine`, where it opens: one
    /// that states how its calls go down opens to its function under its
    /// own name; a label, called, to the rest of its sequence under its
    /// name and the arguments. A name not called, and an `unbounded` join
    /// point, stay as they are.
    fn join_opened_start(
        self,
        resume: Resume,
        join: Statement,
        spine: Spine,
    ) -> Start<Result<Option<Value>, Wrong>> {
        let store = self.store();
        let statement = store.statement_closure(join);
        let closure = statement.closure;
        let block = self.world.source(closure.source);
        let Form::Sequence { statements, .. } = block.form(closure.term) else {
            return Start::Done(Err(Wrong::Malformed));
        };
        let Some((SequenceStatement::Join { value, ends, .. }, next)) =
            statements.read(statements.at(statement.cursor))
        else {
            return Start::Done(Err(Wrong::Malformed));
        };
        let eliminations = store.eliminations(spine);
        let Some(Elimination::Apply(arguments)) = eliminations.first().copied() else {
            return Start::Done(Ok(None));
        };
        let name = store.value(Node::Waits {
            head: Head::Join(join),
            spine: Spine::NONE,
        });
        let environment = store.push(closure.environment, name);
        if let Ends::Unbounded = ends {
            return Start::Done(Ok(None));
        }
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                let called = match ends {
                    Ends::Unbounded => return Ok(None),
                    Ends::Order(_) => {
                        let function = wait!(
                            resume,
                            self.evaluate_start(
                                resume,
                                closure.source,
                                closure.instance,
                                environment,
                                value
                            )
                        )?;
                        wait!(
                            resume,
                            self.apply_start(resume, function, Slice::of(store.list(arguments)))
                        )?
                    }
                    Ends::Rest(parameters) => {
                        if parameters.len() != store.list(arguments).len() {
                            return Err(Wrong::Malformed);
                        }
                        wait!(
                            resume,
                            self.sequence_from_start(
                                resume,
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
                wait!(resume, self.eliminated_start(resume, called, rest)).map(Some)
            },
        )
    }
'''

FORMS["weak_head"] = '''
    /// `value` with what waits at its head opened: each definition
    /// unfolded, as far as the clock lets it, and each variable a branch
    /// solved read as its solution.
    pub fn weak_head(self, work: &mut Work<'_>, value: Value) -> Result<Value, Wrong> {
        if !matches!(self.store().node(value), Node::Waits { .. }) {
            return Ok(value);
        }
        work.nested(|work| pausable::run_start(work, |resume| self.weak_head_start(resume, value)))
    }

    fn weak_head_start(self, resume: Resume, value: Value) -> Start<Result<Value, Wrong>> {
        if !matches!(self.store().node(value), Node::Waits { .. }) {
            return Start::Done(Ok(value));
        }
        if !RECORDS {
            return self.opened_start(resume, value);
        }
        if let Some((gave, _)) = resume.work().handed_back() {
            return Start::Done(gave.map(<Value as Recorded>::taken));
        }
        let mark = resume.work().mark();
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let result = wait!(resume, self.opened_start(resume, value));
                match result {
                    Err(Wrong::Stopped) => {
                        resume.work().stopped_in(mark, Call::Opened(self.under(value)))
                    }
                    result => resume.work().ended(mark, result.map(Recorded::given), &[]),
                }
                result
            },
        )
    }
'''

FORMS["opened"] = '''
    /// The weak head of `value`, which waits: the level of a head opened,
    /// a resume point (`waiting.rs`).
    pub(crate) fn opened(self, work: &mut Work<'_>, value: Value) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run_start(work, |resume| self.opened_start(resume, value)))
    }

    fn opened_start(self, resume: Resume, value: Value) -> Start<Result<Value, Wrong>> {
        let store = self.store();
        // The head is kept, for the value and for each it opened to, each
        // with the answers its own opening read (`waiting.rs`).
        let mark = resume.work().read_mark();
        let key = self.under(value);
        if let Some(kept) = store.heads.get(&key) {
            return Start::Done(self.read_again(resume.work(), kept.reads).map(|()| kept.value));
        }
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let mut opened = vec![(value, mark)];
                let mut at = value;
                while let Some(next) = wait!(resume, self.open_start(resume, at))? {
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
                self.read_again(resume.work(), kept.reads)?;
                Ok(kept.value)
            },
        )
    }
'''

FORMS["open"] = '''
    /// `value` with what waits at its head opened one step: a variable a
    /// branch solved read as its solution, a call the rules compute
    /// computed (`number_values.rs`, `declared.rs`), a definition
    /// unfolded as far as the clock lets it. None where its head opens no
    /// further.
    pub fn open(self, work: &mut Work<'_>, value: Value) -> Result<Option<Value>, Wrong> {
        if !matches!(self.store().node(value), Node::Waits { .. }) {
            return Ok(None);
        }
        work.nested(|work| pausable::run_start(work, |resume| self.open_start(resume, value)))
    }

    fn open_start(self, resume: Resume, value: Value) -> Start<Result<Option<Value>, Wrong>> {
        if !matches!(self.store().node(value), Node::Waits { .. }) {
            return Start::Done(Ok(None));
        }
        if !RECORDS {
            return self.stepped_start(resume, value);
        }
        if let Some((gave, _)) = resume.work().handed_back() {
            return Start::Done(gave.map(<Option<Value> as Recorded>::taken));
        }
        let mark = resume.work().mark();
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                let result = wait!(resume, self.stepped_start(resume, value));
                match result {
                    Err(Wrong::Stopped) => {
                        resume.work().stopped_in(mark, Call::Stepped(self.under(value)))
                    }
                    result => resume.work().ended(mark, result.map(Recorded::given), &[]),
                }
                result
            },
        )
    }
'''

FORMS["stepped"] = '''
    /// `value`, which waits, opened one step: the level of a head opened
    /// one step, a resume point (`waiting.rs`).
    pub(crate) fn stepped(self, work: &mut Work<'_>, value: Value) -> Result<Option<Value>, Wrong> {
        work.nested(|work| pausable::run_start(work, |resume| self.stepped_start(resume, value)))
    }

    fn stepped_start(self, resume: Resume, value: Value) -> Start<Result<Option<Value>, Wrong>> {
        let store = self.store();
        let Node::Waits { head, spine } = store.node(value) else {
            return Start::Done(Ok(None));
        };
        let opened = match head {
            Head::Variable(level) => match self.store().refined(self.refinements, level) {
                Some(solution) => {
                    done_try!(resume.work().step());
                    return pausable::begin(
                        resume,
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                            wait!(resume, self.eliminated_start(resume, solution, spine)).map(Some)
                        },
                    );
                }
                None => None,
            },
            Head::Global(global, instance) => {
                match done_try!(resume
                    .work()
                    .nested(|work| self.computed(work, global, instance, spine)))
                {
                    Some(computed) => Some(computed),
                    None => done_try!(resume
                        .work()
                        .nested(|work| self.call_opened(work, global, instance, spine))),
                }
            }
            Head::Cast(cast) => {
                done_try!(resume.work().nested(|work| self.cast_opened(work, cast, spine)))
            }
            Head::Join(statement) => {
                return pausable::begin(
                    resume,
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                        let opened = wait!(resume, self.join_opened_start(resume, statement, spine))?;
                        let opened = match opened {
                            Some(opened) => Some(opened),
                            None => wait!(resume, self.match_by_type_start(resume, head, spine))?,
                        };
                        if opened.is_some() {
                            resume.work().step()?;
                        }
                        Ok(opened)
                    },
                );
            }
            Head::Repeated(_) | Head::Moved(_) => None,
        };
        let opened = match opened {
            Some(opened) => Some(opened),
            None => {
                return pausable::begin(
                    resume,
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                        let opened = wait!(resume, self.match_by_type_start(resume, head, spine))?;
                        if opened.is_some() {
                            resume.work().step()?;
                        }
                        Ok(opened)
                    },
                );
            }
        };
        done_try!(resume.work().step());
        Start::Done(Ok(opened))
    }
'''

FORMS["match_by_type"] = '''
    /// A value that waits, at the first `match` in its spine read as the
    /// branch its scrutinee's type takes (`equality.rs`,
    /// `taken_by_its_type`): none where there is none, or the type takes
    /// none.
    fn match_by_type_start(
        self,
        resume: Resume,
        head: Head,
        spine: Spine,
    ) -> Start<Result<Option<Value>, Wrong>> {
        let store = self.store();
        let eliminations = store.eliminations(spine);
        let Some(at) = eliminations
            .iter()
            .position(|elimination| matches!(elimination, Elimination::Match(_)))
        else {
            return Start::Done(Ok(None));
        };
        let Elimination::Match(closure) = eliminations[at] else {
            return Start::Done(Ok(None));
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
        let Ok(Some(arguments)) =
            done_try!(caught(self.taken_by_its_type(resume.work(), scrutinee)))
        else {
            return Start::Done(Ok(None));
        };
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                let taken = wait!(
                    resume,
                    self.branch_value_start(resume, closure, 0, Slice::of(&arguments))
                )?;
                wait!(
                    resume,
                    self.eliminate_start(resume, taken, Slice::of(&eliminations[at + 1..]))
                )
                .map(Some)
            },
        )
    }
'''

FORMS["eliminated"] = '''
    /// `value` given the eliminations of `spine`, outermost first.
    #[allow(dead_code)]
    pub fn eliminated(
        self,
        work: &mut Work<'_>,
        value: Value,
        spine: Spine,
    ) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run_start(work, |resume| self.eliminated_start(resume, value, spine)))
    }

    fn eliminated_start(self, resume: Resume, value: Value, spine: Spine) -> Start<Result<Value, Wrong>> {
        let eliminations = self.store().eliminations(spine);
        if eliminations.is_empty() {
            return Start::Done(Ok(value));
        }
        // The callee reads the eliminations from this frame, which keeps
        // them.
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                wait!(resume, self.eliminate_start(resume, value, Slice::of(&eliminations)))
            },
        )
    }
'''

FORMS["eliminate"] = '''
    /// `value` given `eliminations`, in order.
    pub fn eliminate(
        self,
        work: &mut Work<'_>,
        value: Value,
        eliminations: &[Elimination],
    ) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| {
                self.eliminate_start(resume, value, Slice::of(eliminations))
            })
        })
    }

    fn eliminate_start(
        self,
        resume: Resume,
        value: Value,
        eliminations: Slice<Elimination>,
    ) -> Start<Result<Value, Wrong>> {
        if eliminations.read().is_empty() {
            return Start::Done(Ok(value));
        }
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let eliminations = eliminations.read();
                let mut value = value;
                for &elimination in eliminations {
                    value = match elimination {
                        Elimination::Apply(arguments) => {
                            let arguments = self.store().list(arguments).to_vec();
                            wait!(resume, self.apply_start(resume, value, Slice::of(&arguments)))?
                        }
                        Elimination::Project(field) => {
                            wait!(resume, self.project_start(resume, value, field))?
                        }
                        Elimination::Field { type_, field } => {
                            wait!(resume, self.field_address_start(resume, value, type_, field))?
                        }
                        Elimination::Match(closure) => {
                            wait!(resume, self.match_value_start(resume, value, closure))?
                        }
                        Elimination::Take(statement) => {
                            let statement = self.store().statement_closure(statement);
                            wait!(
                                resume,
                                self.sequence_from_start(
                                    resume,
                                    statement.closure,
                                    (statement.cursor, statement.before),
                                    Some(value),
                                )
                            )?
                        }
                    };
                }
                Ok(value)
            },
        )
    }
'''

FORMS["binder_type"] = '''
    /// The type of binder `index` of a function type or a tuple type, with
    /// `before` the values of the binders before it.
    pub fn binder_type(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        before: &[Value],
    ) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| self.binder_type_start(resume, closure, Slice::of(before)))
        })
    }

    pub(crate) fn binder_type_start(
        self,
        resume: Resume,
        closure: Closure,
        before: Slice<Value>,
    ) -> Start<Result<Value, Wrong>> {
        let before = before.read();
        let block = self.world.source(closure.source);
        let binders = match block.form(closure.term) {
            Form::FunctionType { binders, .. }
            | Form::Function { binders, .. }
            | Form::TupleType { binders } => binders,
            _ => return Start::Done(Err(Wrong::Malformed)),
        };
        let binder = binders.get(before.len());
        let environment = self.extended(closure.environment, before);
        self.evaluate_start(
            resume,
            closure.source,
            closure.instance,
            environment,
            binder.type_,
        )
    }
'''

FORMS["result"] = '''
    /// The result of a function type, given the value of every binder.
    pub fn result(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        binders: &[Value],
    ) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| self.result_start(resume, closure, Slice::of(binders)))
        })
    }

    pub(crate) fn result_start(
        self,
        resume: Resume,
        closure: Closure,
        binders: Slice<Value>,
    ) -> Start<Result<Value, Wrong>> {
        let binders = binders.read();
        let block = self.world.source(closure.source);
        let Form::FunctionType { result, .. } = block.form(closure.term) else {
            return Start::Done(Err(Wrong::Malformed));
        };
        let environment = self.extended(closure.environment, binders);
        self.evaluate_start(resume, closure.source, closure.instance, environment, result)
    }
'''
