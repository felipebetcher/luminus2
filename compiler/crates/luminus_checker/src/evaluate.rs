//! Evaluation (`language/theory.md`, Conversion and equality): a term read
//! under an environment gives a value of the store, by normalization by
//! evaluation. A plain function of the world: it changes nothing a rule
//! reads, and what it makes is interned.
//!
//! A definition is not unfolded where it is mentioned: its value waits on
//! it (`Head::Global`), and `weak_head` unfolds it where the head of a
//! value is read, by the clock of the block in work. A definition of a
//! block admitted before always unfolds, where its kind of declaration
//! lets it.
//!
//! A step that reads the answer of a question its rule holds no reply to
//! (a layout, a property of a type: `waiting.rs`) stops the computation
//! there.
//!
//! What evaluating a closure gives, and what opening a value to its weak
//! head gives, is kept in the store by all it read (`values.rs`,
//! `ReadUnder`), for every rule, where computing it ended: with the
//! answers it read (`Kept`). A rule that reads it again reads it in one
//! lookup, and reads those answers again from its own replies; the first
//! it holds no reply to stops it. So a value kept saves the steps that
//! made it and never changes what a rule gives, whichever rule kept it:
//! what it read is a pure function of the key and of the replies the
//! reader holds.
//!
//! Each function that takes the work is a coroutine of the frame stack
//! (`pausable.rs`) beside the plain function that drives it, and the
//! coroutines call each other by `call!`.
//!
//! Time: O(the steps of the computation), each bounded by the budget the
//! rule gives, and expected O(1) for each closure or value kept. Space:
//! the values made, in the store, and one entry for each kept.

use luminus_terms::{Declaration, Ends, Form, Known, Read, SequenceStatement, Target, Term};

use crate::World;
#[allow(unused_imports)]
use crate::pausable::{
    self, Pausable, Resume, Slice, Start, Values, call, done_try, nest, tri, wait,
};
use crate::values::{
    Closure, Elimination, Environment, Global, Head, Instance, Kept, Node, ReadUnder, Refinements,
    Source, Spine, Statement, StatementClosure, Store, Value,
};
#[allow(unused_imports)]
use crate::waiting::{Call, Mark, RECORDS, Recorded, Work, caught};
use crate::world::{Clock, Context, Wrong};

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
            result => $resume.work().ended(mark, result.map(Recorded::given), &[]),
        }
        result
    }};
}

/// The start of a resume point (`waiting.rs`) where `record`: what the
/// frame taken up hands back (`Err`), or the mark of the call.
fn point_start<T: Recorded>(
    resume: Resume,
    record: bool,
) -> Result<Option<Mark>, Result<T, Wrong>> {
    if !record || !RECORDS {
        return Ok(None);
    }
    if let Some((gave, _)) = resume.work().handed_back() {
        return Err(gave.map(T::taken));
    }
    Ok(Some(resume.work().mark()))
}

/// The end of a resume point started at `mark`: what the call gave
/// recorded, or its frame noted where it stopped.
fn point_end<T: Recorded>(
    resume: Resume,
    mark: Option<Mark>,
    call: impl FnOnce() -> Call,
    result: Result<T, Wrong>,
) -> Result<T, Wrong> {
    if let Some(mark) = mark {
        match result {
            Err(Wrong::Stopped) => resume.work().stopped_in(mark, call()),
            result => resume.work().ended(mark, result.map(Recorded::given), &[]),
        }
    }
    result
}

/// Where a computation reads: the world, the clock of the block in
/// work, what the branches around it learned of its variables, the
/// context that gives their types, and how many variables are bound
/// where it reads, so that a variable it binds is new. A unification
/// learns ahead of its context, and a comparison binds past it, so each
/// is kept apart.
#[derive(Clone, Copy)]
pub struct Reader<'w, 'b> {
    pub world: &'w World<'b>,
    pub clock: Clock,
    pub refinements: Refinements,
    pub context: Context,
    pub depth: u32,
}

impl std::fmt::Debug for Reader<'_, '_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "Reader({:?})", self.under(()))
    }
}

impl<'w, 'b> Reader<'w, 'b> {
    /// The reader that reads where `read` is read.
    pub(crate) fn of<T>(world: &'w World<'b>, read: ReadUnder<T>) -> Self {
        Reader {
            world,
            clock: read.clock,
            refinements: read.refinements,
            context: read.context,
            depth: read.depth,
        }
    }

    pub fn store(self) -> &'w Store {
        &self.world.store
    }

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
        let closure = Closure {
            source,
            instance,
            term,
            environment,
        };
        work.nested(|work| {
            pausable::run_start(work, |resume| self.evaluate_start(resume, closure, true))
        })
    }

    /// The value of `closure`: a resume point where `record`
    /// (`waiting.rs`), kept by all it read where it is kept, and the
    /// value of its form.
    pub(crate) fn evaluate_start(
        self,
        resume: Resume,
        closure: Closure,
        record: bool,
    ) -> Start<Result<Value, Wrong>> {
        let mark = match point_start::<Value>(resume, record) {
            Ok(mark) => mark,
            Err(gave) => return Start::Done(gave),
        };
        // A value is kept where computing it ended, with the answers it
        // read; read from where it is kept, it reads them again
        // (`waiting.rs`).
        let key = self.kept(closure);
        let store = self.store();
        let read_mark = resume.work().read_mark();
        // The end of the level, on each of its exits.
        let end = move |resume: Resume, value: Result<Value, Wrong>| {
            let result = match (value, key) {
                (Ok(value), Some(key)) => {
                    let kept = Kept {
                        value,
                        reads: resume.work().reads_since(store, read_mark),
                    };
                    store.evaluations.fill(key, kept);
                    self.read_again(resume.work(), kept.reads).map(|()| value)
                }
                (value, _) => value,
            };
            point_end(
                resume,
                mark,
                || Call::Evaluated {
                    closure,
                    read: self.under(()),
                },
                result,
            )
        };
        if let Some(key) = key
            && let Some(kept) = store.evaluations.get(&key)
        {
            let reads_mark = resume.work().read_mark();
            let result = self
                .read_again(resume.work(), kept.reads)
                .map(|()| kept.value);
            if matches!(result, Err(Wrong::Stopped)) && pausable::may_wait(resume) {
                resume.work().unstop(reads_mark);
                return pausable::begin_made(resume, move || {
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {
                        let mut index = 0;
                        loop {
                            let reads = self.store().reads_of(kept.reads);
                            if index == reads.len() {
                                break;
                            }
                            let wanted = reads[index];
                            if resume.work().read_now(wanted) {
                                index += 1;
                                continue;
                            }
                            pausable::ask(resume, wanted);
                            resume = yield pausable::Signal::Pushed;
                        }
                        point_end(
                            resume,
                            mark,
                            || Call::Evaluated {
                                closure,
                                read: self.under(()),
                            },
                            Ok(kept.value),
                        )
                    }
                });
            }
            return Start::Done(point_end(
                resume,
                mark,
                || Call::Evaluated {
                    closure,
                    read: self.under(()),
                },
                result,
            ));
        }
        let Closure {
            source,
            instance,
            term,
            environment,
        } = closure;
        let block = self.world.source(source);
        let value: Result<Value, Wrong> = 'level: {
            tri!('level, resume.work().step());
            Ok(match block.form(term) {
                Form::Variable(index) => {
                    tri!('level, store.lookup(environment, index).ok_or(Wrong::Malformed))
                }
                Form::Mention(target, site) => {
                    let (global, instance) = self.global(source, instance, target, site);
                    tri!('level, self.mention(global, instance))
                }
                Form::Sort(class, site) => {
                    let level = match site {
                        None => store.lowest(),
                        Some(site) => {
                            tri!('level, self.sort_level(resume.work(), source, instance, site))
                        }
                    };
                    store.value(Node::Sort { class, level })
                }
                Form::FunctionType { kind, .. } => store.value(Node::FunctionType {
                    kind: tri!('level, known_kind(kind)),
                    closure,
                }),
                Form::Function { kind, .. } => store.value(Node::Function {
                    kind: tri!('level, known_kind(kind)),
                    closure,
                }),
                Form::Application {
                    function,
                    arguments,
                } => {
                    return pausable::begin_made(resume, move || {
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value: Result<Value, Wrong> = 'arm: {
                                let function = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: function, ..closure }, true))
                                );
                                let values = pausable::alloc::<Value>(resume, arguments.len());
                                let mut index = 0;
                                while index < arguments.len() {
                                    let argument = arguments.get(index);
                                    let value = tri!(
                                        'arm,
                                        wait!(resume, self.evaluate_start(resume, Closure { term: argument, ..closure }, true))
                                    );
                                    pausable::set(resume, values, index, value);
                                    index += 1;
                                }
                                let value =
                                    wait!(resume, self.apply_start(resume, function, values));
                                pausable::free(resume, values);
                                value
                            };
                            end(resume, value)
                        }
                    });
                }
                Form::TupleType { .. } => store.value(Node::TupleType(closure)),
                Form::Tuple { fields } => {
                    return pausable::begin_made(resume, move || {
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value: Result<Value, Wrong> = 'arm: {
                                let values = pausable::alloc::<Value>(resume, fields.len());
                                let mut index = 0;
                                while index < fields.len() {
                                    let field = fields.get(index);
                                    let value = tri!(
                                        'arm,
                                        wait!(resume, self.evaluate_start(resume, Closure { term: field, ..closure }, true))
                                    );
                                    pausable::set(resume, values, index, value);
                                    index += 1;
                                }
                                let tuple = store.value(Node::Tuple(
                                    store.values(pausable::read(resume, values)),
                                ));
                                pausable::free(resume, values);
                                Ok(tuple)
                            };
                            end(resume, value)
                        }
                    });
                }
                Form::Projection { value, field } => {
                    return pausable::begin_made(resume, move || {
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value: Result<Value, Wrong> = 'arm: {
                                let value = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: value, ..closure }, true))
                                );
                                wait!(resume, self.project_start(resume, value, field))
                            };
                            end(resume, value)
                        }
                    });
                }
                Form::Match { scrutinee, .. } => {
                    return pausable::begin_made(resume, move || {
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value: Result<Value, Wrong> = 'arm: {
                                let scrutinee = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: scrutinee, ..closure }, true))
                                );
                                wait!(resume, self.match_value_start(resume, scrutinee, closure))
                            };
                            end(resume, value)
                        }
                    });
                }
                Form::Sequence { statements, .. } => {
                    return pausable::begin_made(resume, move || {
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value = wait!(
                                resume,
                                self.sequence_from_start(
                                    resume,
                                    closure,
                                    (statements.start().word(), 0),
                                    None
                                )
                            );
                            end(resume, value)
                        }
                    });
                }
                Form::Number { .. } | Form::Offset { .. } | Form::List { .. } => {
                    tri!('level, self.literal(resume.work(), closure))
                }
                // A proof nothing opens, of its goal, which is closed
                // (`features/decided.rs`).
                Form::Decided { goal, .. } => {
                    return pausable::begin_made(resume, move || {
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let goal = Closure {
                                term: goal,
                                environment: Environment::EMPTY,
                                ..closure
                            };
                            let value = wait!(resume, self.evaluate_start(resume, goal, true))
                                .map(|proposition| store.value(Node::Proof { proposition }));
                            end(resume, value)
                        }
                    });
                }
                Form::Cast {
                    from, to, value, ..
                } => {
                    return pausable::begin_made(resume, move || {
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value: Result<Value, Wrong> = 'arm: {
                                let from = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: from, ..closure }, true))
                                );
                                let to = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: to, ..closure }, true))
                                );
                                let value = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: value, ..closure }, true))
                                );
                                Ok(self.cast(from, to, value))
                            };
                            end(resume, value)
                        }
                    });
                }
                Form::Ap {
                    family,
                    left,
                    right,
                    ..
                } => {
                    return pausable::begin_made(resume, move || {
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value: Result<Value, Wrong> = 'arm: {
                                let family = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: family, ..closure }, true))
                                );
                                let left = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: left, ..closure }, true))
                                );
                                let right = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: right, ..closure }, true))
                                );
                                Ok(store.value(Node::Ap {
                                    family,
                                    left,
                                    right,
                                }))
                            };
                            end(resume, value)
                        }
                    });
                }
                Form::Field { at, type_, field } => {
                    return pausable::begin_made(resume, move || {
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value: Result<Value, Wrong> = 'arm: {
                                let at = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: at, ..closure }, true))
                                );
                                let type_ = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: type_, ..closure }, true))
                                );
                                wait!(resume, self.field_address_start(resume, at, type_, field))
                            };
                            end(resume, value)
                        }
                    });
                }
                Form::Array { .. } => tri!('level, self.array_value(resume.work(), closure)),
                // A list of cells seen as an array is the list.
                Form::Sized { cells, .. } => {
                    return pausable::begin_made(resume, move || {
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value = wait!(
                                resume,
                                self.evaluate_start(
                                    resume,
                                    Closure {
                                        term: cells,
                                        ..closure
                                    },
                                    true
                                )
                            );
                            end(resume, value)
                        }
                    });
                }
                // A move gives new tokens, which nothing opens.
                Form::Cut { .. } | Form::Mend { .. } => store.value(Node::Waits {
                    head: Head::Moved(closure),
                    spine: Spine::NONE,
                }),
                Form::Unknown { .. } => break 'level Err(Wrong::Unread(block.tag(term))),
            })
        };
        Start::Done(end(resume, value))
    }

    /// The value of `closure`: the level of a closure evaluated, as
    /// replay takes it up.
    pub(crate) fn evaluated(self, work: &mut Work<'_>, closure: Closure) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| self.evaluate_start(resume, closure, false))
        })
    }

    /// What the value of `closure` is kept by, where it is kept: the
    /// closure with what evaluating it reads. A term of the block in work
    /// reads the clock, and under variables what this reader holds of
    /// them; a term of a finished block under no variable reads nothing
    /// but itself. A term of a finished block under variables is read by
    /// a computation, which makes its environments new: it is not kept,
    /// nor a form whose value is its closure or a lookup, made again for
    /// less than keeping it costs.
    fn kept(self, closure: Closure) -> Option<ReadUnder<Closure>> {
        if let Form::Variable(_)
        | Form::Mention(..)
        | Form::Sort(..)
        | Form::FunctionType { .. }
        | Form::Function { .. }
        | Form::TupleType { .. } = self.world.source(closure.source).form(closure.term)
        {
            return None;
        }
        let closed = closure.environment == Environment::EMPTY;
        let work = closure.source == Source::Work;
        if !closed && !work {
            return None;
        }
        let under = self.under(closure);
        Some(ReadUnder {
            clock: if work { under.clock } else { Clock::FINISHED },
            ..if closed {
                ReadUnder::closed(closure)
            } else {
                under
            }
        })
    }

    /// The member a mention names, and the instance it is read under: a
    /// mention of a member of another block is an instance of its own
    /// (`language/theory.md`, Universes), and a mention at a site that is
    /// a path is the mention at its end, under those on its way.
    pub fn global(
        self,
        source: Source,
        instance: Instance,
        target: Target,
        site: Option<luminus_terms::Site>,
    ) -> (Global, Instance) {
        match target {
            Target::Own(member) => (Global { source, member }, instance),
            Target::Imported(import) => {
                let source_of_site = source;
                let (block, member) = self.world.source(source).imported(import);
                let source = self.store().source(block);
                let instance = match site {
                    Some(site) => self.under_mention(source_of_site, instance, site),
                    None => self.store().instance(instance, None),
                };
                (Global { source, member }, instance)
            }
        }
    }

    /// The value a mention of `global` stands for: a `type` or a
    /// constructor is a value of its own; anything else waits on it.
    pub fn mention(self, global: Global, instance: Instance) -> Result<Value, Wrong> {
        let declaration = self.declaration(global).ok_or(Wrong::Undeclared)?;
        let store = self.store();
        Ok(match declaration {
            Declaration::Former { .. } | Declaration::Constructor { .. } => {
                self.constructed(global, instance, &[])
            }
            _ => store.value(Node::Waits {
                head: Head::Global(global, instance),
                spine: Spine::NONE,
            }),
        })
    }

    /// The declaration of a member, as the clock lets the block in work
    /// see it: a member not declared yet has none.
    pub fn declaration(self, global: Global) -> Option<Declaration> {
        let block = self.world.source(global.source);
        if global.source == Source::Work {
            let written = block.written(global.member)?;
            if global.member.index() >= self.clock.declared as usize
                || written.declared > self.clock.position
            {
                return None;
            }
            let declaration = block.declaration(global.member)?;
            return Some(match declaration {
                Declaration::Former { type_, .. } if written.defined > self.clock.position => {
                    Declaration::Declared { type_ }
                }
                declaration => declaration,
            });
        }
        block.declaration(global.member)
    }

    /// Whether a definition unfolds: one of the block in work only once
    /// its cycle is whole on the clock, and a lemma and an action never
    /// (`language/theory.md`, Lemmas; rule 6 of Rules: a call of an
    /// action never reduces).
    pub(crate) fn unfolds(self, global: Global) -> bool {
        let block = self.world.source(global.source);
        if block.gives_proof(global.member) || block.acts(global.member).is_action() {
            return false;
        }
        if global.source != Source::Work {
            return true;
        }
        self.world
            .block
            .termination(global.member)
            .is_some_and(|termination| termination.closed < self.clock.position)
    }

    /// `function` given `arguments`.
    pub fn apply(
        self,
        work: &mut Work<'_>,
        function: Value,
        arguments: &[Value],
    ) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| {
                self.apply_start(resume, function, pausable::push(resume, arguments))
            })
        })
    }

    pub(crate) fn apply_start(
        self,
        resume: Resume,
        function: Value,
        arguments: Values<Value>,
    ) -> Start<Result<Value, Wrong>> {
        let values = pausable::read(resume, arguments);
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
                    Closure {
                        source: closure.source,
                        instance: closure.instance,
                        environment: environment,
                        term: body,
                    },
                    true,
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
                return pausable::begin_made(resume, move || {
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {
                        let proposition =
                            wait!(resume, self.weak_head_start(resume, proposition, true))?;
                        let Node::FunctionType { closure, .. } = store.node(proposition) else {
                            return Err(Wrong::Malformed);
                        };
                        if self.binders(closure) != arguments.len() {
                            return Err(Wrong::Malformed);
                        }
                        let proposition =
                            wait!(resume, self.result_start(resume, closure, arguments))?;
                        Ok(store.value(Node::Proof { proposition }))
                    }
                });
            }
            Node::Family(family) => done_try!(
                resume
                    .work()
                    .nested(|work| { self.family_applied(work, store.family_of(family), values) })
            ),
            _ => return Start::Done(Err(Wrong::Malformed)),
        };
        Start::Done(Ok(value))
    }

    /// The field `field` of `value`.
    pub fn project(self, work: &mut Work<'_>, value: Value, field: u32) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| self.project_start(resume, value, field))
        })
    }

    pub(crate) fn project_start(
        self,
        resume: Resume,
        value: Value,
        field: u32,
    ) -> Start<Result<Value, Wrong>> {
        done_try!(resume.work().step());
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let store = self.store();
                let value = wait!(resume, self.weak_head_start(resume, value, true))?;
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
        })
    }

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
            pausable::run_start(work, |resume| {
                self.field_address_start(resume, at, type_, field)
            })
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
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let store = self.store();
                let at = wait!(resume, self.weak_head_start(resume, at, true))?;
                match store.node(at) {
                    Node::Waits { head, spine } => Ok(store.value(Node::Waits {
                        head,
                        spine: store.extend(spine, Elimination::Field { type_, field }),
                    })),
                    _ => Err(Wrong::Malformed),
                }
            }
        })
    }

    /// The address a field address is of, and the number of its field;
    /// none for any other value.
    pub(crate) fn field_of(
        self,
        work: &mut Work<'_>,
        address: Value,
    ) -> Result<Option<(Value, u32)>, Wrong> {
        let store = self.store();
        let address = self.weak_head(work, address)?;
        let Node::Waits { head, spine } = store.node(address) else {
            return Ok(None);
        };
        let mut eliminations = store.eliminations(spine);
        let Some(Elimination::Field { field, .. }) = eliminations.pop() else {
            return Ok(None);
        };
        let spine = eliminations
            .into_iter()
            .fold(Spine::NONE, |spine, elimination| {
                store.extend(spine, elimination)
            });
        Ok(Some((store.value(Node::Waits { head, spine }), field)))
    }

    /// How many parameters the `type` of a constructor has: the
    /// arguments of a value of it that are no fields.
    pub fn parameters_of_constructor(self, constructor: Global) -> Result<u32, Wrong> {
        let block = self.world.source(constructor.source);
        let Some(Declaration::Constructor { former, .. }) = block.declaration(constructor.member)
        else {
            return Err(Wrong::Malformed);
        };
        match block.declaration(former) {
            Some(Declaration::Former { parameters, .. }) => Ok(parameters),
            _ => Err(Wrong::Malformed),
        }
    }

    /// How many binders the declared type of a member has: none where it
    /// is no function type.
    pub fn declared_binders(self, global: Global) -> Option<usize> {
        let block = self.world.source(global.source);
        let declaration = block.declaration(global.member)?;
        Some(match block.form(declaration.type_()) {
            Form::FunctionType { binders, .. } => binders.len(),
            _ => 0,
        })
    }

    /// How many fields a constructor has, where its `type` is a record:
    /// of one constructor and no index, and no quotient. Such a value
    /// converts with its constructor applied to its projections
    /// (`language/theory.md`, Eta).
    pub fn record_fields(self, constructor: Global) -> Option<usize> {
        let block = self.world.source(constructor.source);
        let Some(Declaration::Constructor { former, .. }) = block.declaration(constructor.member)
        else {
            return None;
        };
        let Some(Declaration::Former { parameters, .. }) = block.declaration(former) else {
            return None;
        };
        let former_global = Global {
            source: constructor.source,
            member: former,
        };
        let indexed = self.declared_binders(former_global)? != parameters as usize;
        let quotient = matches!(block.known(former), Some(Known::Quotient { .. }));
        if indexed || quotient || block.constructors(former).len() != 1 {
            return None;
        }
        self.declared_binders(constructor)?
            .checked_sub(parameters as usize)
    }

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
            pausable::run_start(work, |resume| {
                self.match_value_start(resume, scrutinee, closure)
            })
        })
    }

    fn match_value_start(
        self,
        resume: Resume,
        scrutinee: Value,
        closure: Closure,
    ) -> Start<Result<Value, Wrong>> {
        done_try!(resume.work().step());
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let store = self.store();
                let scrutinee = wait!(resume, self.weak_head_start(resume, scrutinee, true))?;
                let rigid = self
                    .rigid_parts(scrutinee)
                    .map(|(global, _, arguments)| (global, pausable::push_vec(resume, arguments)));
                if let Some((global, arguments)) = rigid {
                    let block = self.world.source(global.source);
                    let Some(Declaration::Constructor { number, .. }) =
                        block.declaration(global.member)
                    else {
                        return Err(Wrong::Malformed);
                    };
                    let value = wait!(
                        resume,
                        self.branch_value_start(resume, closure, number, arguments)
                    );
                    pausable::free(resume, arguments);
                    return value;
                }
                // A proof the checker is not shown takes the branch its type
                // takes; a value that waits is read so where its head is.
                let by_type = match store.node(scrutinee) {
                    Node::Proof { .. } => match caught(
                        resume
                            .work()
                            .nested(|work| self.taken_by_its_type(work, scrutinee)),
                    )? {
                        Ok(Some(arguments)) => Some(pausable::push_vec(resume, arguments)),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(arguments) = by_type {
                    let value = wait!(
                        resume,
                        self.branch_value_start(resume, closure, 0, arguments)
                    );
                    pausable::free(resume, arguments);
                    return value;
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
                                Closure {
                                    source: closure.source,
                                    instance: closure.instance,
                                    environment: environment,
                                    term: motive
                                },
                                true
                            )
                        )?;
                        Ok(store.value(Node::Proof { proposition }))
                    }
                    _ => Err(Wrong::Malformed),
                }
            }
        })
    }

    /// The branch a `match` takes for the constructor `number` applied to
    /// `arguments`, its own or the default.
    fn branch_value_start(
        self,
        resume: Resume,
        closure: Closure,
        number: u32,
        arguments: Values<Value>,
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

    /// A branch read under `closure`'s environment, given a constructor
    /// applied to `arguments`: its fields are the last of the arguments,
    /// and each hypothesis a proof of what it states.
    fn branch_under_start(
        self,
        resume: Resume,
        closure: Closure,
        branch: luminus_terms::Branch,
        arguments: Values<Value>,
    ) -> Start<Result<Value, Wrong>> {
        let block = self.world.source(closure.source);
        let form = block.branch_form(branch);
        pausable::begin_made(resume, move || {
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
                        Closure {
                            source: closure.source,
                            instance: closure.instance,
                            environment: environment,
                            term: form.body
                        },
                        true
                    )
                )
            }
        })
    }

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
                self.fields_and_proofs_start(
                    resume,
                    closure,
                    pausable::push(resume, arguments),
                    fields,
                    hypotheses,
                )
            })
        })
    }

    pub(crate) fn fields_and_proofs_start(
        self,
        resume: Resume,
        closure: Closure,
        arguments: Values<Value>,
        fields: usize,
        hypotheses: luminus_terms::Terms<'_>,
    ) -> Start<Result<Environment, Wrong>> {
        let arguments = pausable::read(resume, arguments);
        let skipped = done_try!(arguments.len().checked_sub(fields).ok_or(Wrong::Malformed));
        let environment = self.extended(closure.environment, &arguments[skipped..]);
        // A loop that waits: where its first turn does not run, the plain
        // part goes on.
        if hypotheses.is_empty() {
            return Start::Done(Ok(environment));
        }
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<Environment, Wrong> {
                let store = self.store();
                let mut environment = environment;
                let mut index = 0;
                while index < hypotheses.len() {
                    let hypothesis = hypotheses.get(index);
                    let proposition = wait!(
                        resume,
                        self.evaluate_start(
                            resume,
                            Closure {
                                source: closure.source,
                                instance: closure.instance,
                                environment: environment,
                                term: hypothesis
                            },
                            true
                        )
                    )?;
                    environment = store.push(environment, store.value(Node::Proof { proposition }));
                    index += 1;
                }
                Ok(environment)
            }
        })
    }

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
        pausable::begin_made(resume, move || {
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
                                self.evaluate_start(
                                    resume,
                                    Closure {
                                        source: source,
                                        instance: instance,
                                        environment: environment,
                                        term: value
                                    },
                                    true
                                )
                            )?;
                            environment = store.push(environment, value);
                        }
                        SequenceStatement::Open { value, names } => {
                            let value = wait!(
                                resume,
                                self.evaluate_start(
                                    resume,
                                    Closure {
                                        source: source,
                                        instance: instance,
                                        environment: environment,
                                        term: value
                                    },
                                    true
                                )
                            )?;
                            let mut field = 0;
                            while field < names.len() as u32 {
                                let projected =
                                    wait!(resume, self.project_start(resume, value, field))?;
                                environment = store.push(environment, projected);
                                field += 1;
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
                                    self.evaluate_start(
                                        resume,
                                        Closure {
                                            source: source,
                                            instance: instance,
                                            environment: environment,
                                            term: value
                                        },
                                        true
                                    )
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
                                    self.evaluate_start(
                                        resume,
                                        Closure {
                                            source: source,
                                            instance: instance,
                                            environment: environment,
                                            term: value
                                        },
                                        true
                                    )
                                )?,
                            };
                            let scrutinee =
                                wait!(resume, self.weak_head_start(resume, scrutinee, true))?;
                            // A proof the checker is not shown is taken apart as
                            // a `match` takes it: by its type where that takes one
                            // constructor, and otherwise to a proof of the motive.
                            let by_type =
                                match store.node(scrutinee) {
                                    Node::Proof { .. } => {
                                        match caught(resume.work().nested(|work| {
                                            self.taken_by_its_type(work, scrutinee)
                                        }))? {
                                            Ok(Some(arguments)) => {
                                                Some((0, pausable::push_vec(resume, arguments)))
                                            }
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
                                        Some((number, pausable::push_vec(resume, arguments)))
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
                                        let value = wait!(
                                            resume,
                                            self.branch_under_start(
                                                resume, here, branch, arguments
                                            )
                                        );
                                        pausable::free(resume, arguments);
                                        return value;
                                    }
                                    let fields = names
                                        .len()
                                        .checked_sub(hypotheses.len())
                                        .ok_or(Wrong::Malformed)?;
                                    environment = wait!(
                                        resume,
                                        self.fields_and_proofs_start(
                                            resume, here, arguments, fields, hypotheses
                                        )
                                    )?;
                                    pausable::free(resume, arguments);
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
                                        self.evaluate_start(
                                            resume,
                                            Closure {
                                                source: source,
                                                instance: instance,
                                                environment: environment,
                                                term: type_
                                            },
                                            true
                                        )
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
                    self.evaluate_start(
                        resume,
                        Closure {
                            source: source,
                            instance: instance,
                            environment: environment,
                            term: result
                        },
                        true
                    )
                )
            }
        })
    }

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
        let mut rest = Spine::NONE;
        for elimination in &eliminations[1..] {
            rest = store.extend(rest, *elimination);
        }
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                let called = match ends {
                    Ends::Unbounded => return Ok(None),
                    Ends::Order(_) => {
                        let function = wait!(
                            resume,
                            self.evaluate_start(
                                resume,
                                Closure {
                                    source: closure.source,
                                    instance: closure.instance,
                                    environment: environment,
                                    term: value
                                },
                                true
                            )
                        )?;
                        let given = pausable::push(resume, store.list(arguments));
                        let applied = wait!(resume, self.apply_start(resume, function, given))?;
                        pausable::free(resume, given);
                        applied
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
                wait!(resume, self.eliminated_start(resume, called, rest)).map(Some)
            }
        })
    }

    /// `subject` with all this reader reads it under.
    pub(crate) fn under<T>(self, subject: T) -> ReadUnder<T> {
        ReadUnder {
            subject,
            clock: self.clock,
            refinements: self.refinements,
            context: self.context,
            depth: self.depth,
        }
    }

    /// `value` with what waits at its head opened: each definition
    /// unfolded, as far as the clock lets it, and each variable a branch
    /// solved read as its solution.
    pub fn weak_head(self, work: &mut Work<'_>, value: Value) -> Result<Value, Wrong> {
        if !matches!(self.store().node(value), Node::Waits { .. }) {
            return Ok(value);
        }
        work.nested(|work| {
            pausable::run_start(work, |resume| self.weak_head_start(resume, value, true))
        })
    }

    /// The weak head of `value`: a resume point where `record`
    /// (`waiting.rs`), kept for the value and for each it opened to.
    pub(crate) fn weak_head_start(
        self,
        resume: Resume,
        value: Value,
        record: bool,
    ) -> Start<Result<Value, Wrong>> {
        if !matches!(self.store().node(value), Node::Waits { .. }) {
            return Start::Done(Ok(value));
        }
        let mark = match point_start::<Value>(resume, record) {
            Ok(mark) => mark,
            Err(gave) => return Start::Done(gave),
        };
        let store = self.store();
        // The head is kept, for the value and for each it opened to, each
        // with the answers its own opening read (`waiting.rs`).
        let read_mark = resume.work().read_mark();
        let key = self.under(value);
        if let Some(kept) = store.heads.get(&key) {
            let reads_mark = resume.work().read_mark();
            let result = self
                .read_again(resume.work(), kept.reads)
                .map(|()| kept.value);
            if matches!(result, Err(Wrong::Stopped)) && pausable::may_wait(resume) {
                resume.work().unstop(reads_mark);
                return pausable::begin_made(resume, move || {
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {
                        let mut index = 0;
                        loop {
                            let reads = self.store().reads_of(kept.reads);
                            if index == reads.len() {
                                break;
                            }
                            let wanted = reads[index];
                            if resume.work().read_now(wanted) {
                                index += 1;
                                continue;
                            }
                            pausable::ask(resume, wanted);
                            resume = yield pausable::Signal::Pushed;
                        }
                        point_end(
                            resume,
                            mark,
                            || Call::Opened(self.under(value)),
                            Ok(kept.value),
                        )
                    }
                });
            }
            return Start::Done(point_end(
                resume,
                mark,
                || Call::Opened(self.under(value)),
                result,
            ));
        }
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let result: Result<Value, Wrong> = 'level: {
                    let mut opened = pausable::push(resume, &[(value, read_mark)]);
                    let mut at = value;
                    while let Some(next) =
                        tri!('level, wait!(resume, self.open_start(resume, at, true)))
                    {
                        at = next;
                        opened = pausable::grow(resume, opened, (at, resume.work().read_mark()));
                    }
                    for &(each, from) in &pausable::read(resume, opened)[1..] {
                        let reads = resume.work().reads_since(store, from);
                        let _ = store.heads.get_or_compute(self.under(each), &mut (), |_| {
                            Ok::<_, ()>(Kept { value: at, reads })
                        });
                    }
                    let kept = Kept {
                        value: at,
                        reads: resume.work().reads_since(store, read_mark),
                    };
                    store.heads.fill(key, kept);
                    pausable::free(resume, opened);
                    self.read_again(resume.work(), kept.reads)
                        .map(|()| kept.value)
                };
                point_end(resume, mark, || Call::Opened(self.under(value)), result)
            }
        })
    }

    /// The weak head of `value`, which waits: the level of a head opened,
    /// as replay takes it up.
    pub(crate) fn opened(self, work: &mut Work<'_>, value: Value) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| self.weak_head_start(resume, value, false))
        })
    }

    /// `value` with what waits at its head opened one step: a variable a
    /// branch solved read as its solution, a call the rules compute
    /// computed (`number_values.rs`, `declared.rs`), a definition
    /// unfolded as far as the clock lets it. None where its head opens no
    /// further.
    pub fn open(self, work: &mut Work<'_>, value: Value) -> Result<Option<Value>, Wrong> {
        if !matches!(self.store().node(value), Node::Waits { .. }) {
            return Ok(None);
        }
        work.nested(|work| pausable::run_start(work, |resume| self.open_start(resume, value, true)))
    }

    /// `value` opened one step: a resume point where `record`
    /// (`waiting.rs`).
    fn open_start(
        self,
        resume: Resume,
        value: Value,
        record: bool,
    ) -> Start<Result<Option<Value>, Wrong>> {
        let store = self.store();
        let Node::Waits { head, spine } = store.node(value) else {
            return Start::Done(Ok(None));
        };
        let mark = match point_start::<Option<Value>>(resume, record) {
            Ok(mark) => mark,
            Err(gave) => return Start::Done(gave),
        };
        // The end of the level, on each of its exits.
        let end = move |resume: Resume, result: Result<Option<Value>, Wrong>| {
            point_end(resume, mark, || Call::Stepped(self.under(value)), result)
        };
        let result: Result<Option<Value>, Wrong> = 'level: {
            let opened = match head {
                Head::Variable(level) => match self.store().refined(self.refinements, level) {
                    Some(solution) => {
                        tri!('level, resume.work().step());
                        return pausable::begin_made(resume, move || {
                            #[coroutine]
                            move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                                let result =
                                    wait!(resume, self.eliminated_start(resume, solution, spine))
                                        .map(Some);
                                end(resume, result)
                            }
                        });
                    }
                    None => None,
                },
                Head::Global(global, instance) => {
                    match tri!(
                        'level,
                        resume
                            .work()
                            .nested(|work| self.computed(work, global, instance, spine))
                    ) {
                        Some(computed) => Some(computed),
                        None => tri!(
                            'level,
                            resume
                                .work()
                                .nested(|work| self.call_opened(work, global, instance, spine))
                        ),
                    }
                }
                Head::Cast(cast) => tri!(
                    'level,
                    resume.work().nested(|work| self.cast_opened(work, cast, spine))
                ),
                Head::Join(statement) => {
                    return pausable::begin_made(resume, move || {
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                            let result: Result<Option<Value>, Wrong> = 'arm: {
                                let opened = tri!('arm, wait!(resume, self.join_opened_start(resume, statement, spine)));
                                let opened = match opened {
                                    Some(opened) => Some(opened),
                                    None => tri!(
                                        'arm,
                                        wait!(resume, self.match_by_type_start(resume, head, spine))
                                    ),
                                };
                                if opened.is_some() {
                                    tri!('arm, resume.work().step());
                                }
                                Ok(opened)
                            };
                            end(resume, result)
                        }
                    });
                }
                Head::Repeated(_) | Head::Moved(_) => None,
            };
            match opened {
                Some(opened) => {
                    tri!('level, resume.work().step());
                    Ok(Some(opened))
                }
                None => {
                    return pausable::begin_made(resume, move || {
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                            let result: Result<Option<Value>, Wrong> = 'arm: {
                                let opened = tri!(
                                    'arm,
                                    wait!(resume, self.match_by_type_start(resume, head, spine))
                                );
                                if opened.is_some() {
                                    tri!('arm, resume.work().step());
                                }
                                Ok(opened)
                            };
                            end(resume, result)
                        }
                    });
                }
            }
        };
        Start::Done(end(resume, result))
    }

    /// `value`, which waits, opened one step: the level of a head opened
    /// one step, as replay takes it up.
    pub(crate) fn stepped(self, work: &mut Work<'_>, value: Value) -> Result<Option<Value>, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| self.open_start(resume, value, false))
        })
    }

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
        let eliminations = pausable::push_vec(resume, eliminations);
        let arguments = pausable::push_vec(resume, arguments);
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                let taken = wait!(
                    resume,
                    self.branch_value_start(resume, closure, 0, arguments)
                )?;
                let value = wait!(
                    resume,
                    self.eliminate_start(resume, taken, eliminations.from(at + 1))
                )
                .map(Some);
                pausable::free(resume, eliminations);
                value
            }
        })
    }

    /// `value` given the eliminations of `spine`, outermost first.
    #[allow(dead_code)]
    pub fn eliminated(
        self,
        work: &mut Work<'_>,
        value: Value,
        spine: Spine,
    ) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| self.eliminated_start(resume, value, spine))
        })
    }

    fn eliminated_start(
        self,
        resume: Resume,
        value: Value,
        spine: Spine,
    ) -> Start<Result<Value, Wrong>> {
        let eliminations = self.store().eliminations(spine);
        if eliminations.is_empty() {
            return Start::Done(Ok(value));
        }
        let eliminations = pausable::push_vec(resume, eliminations);
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let value = wait!(resume, self.eliminate_start(resume, value, eliminations));
                pausable::free(resume, eliminations);
                value
            }
        })
    }

    /// `value` given `eliminations`, in order.
    pub fn eliminate(
        self,
        work: &mut Work<'_>,
        value: Value,
        eliminations: &[Elimination],
    ) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| {
                self.eliminate_start(resume, value, pausable::push(resume, eliminations))
            })
        })
    }

    fn eliminate_start(
        self,
        resume: Resume,
        value: Value,
        eliminations: Values<Elimination>,
    ) -> Start<Result<Value, Wrong>> {
        if eliminations.len() == 0 {
            return Start::Done(Ok(value));
        }
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let mut value = value;
                let mut index = 0;
                while index < eliminations.len() {
                    let elimination = pausable::read(resume, eliminations)[index];
                    index += 1;
                    value = match elimination {
                        Elimination::Apply(arguments) => {
                            let arguments = pausable::push(resume, self.store().list(arguments));
                            let applied =
                                wait!(resume, self.apply_start(resume, value, arguments))?;
                            pausable::free(resume, arguments);
                            applied
                        }
                        Elimination::Project(field) => {
                            wait!(resume, self.project_start(resume, value, field))?
                        }
                        Elimination::Field { type_, field } => wait!(
                            resume,
                            self.field_address_start(resume, value, type_, field)
                        )?,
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
            }
        })
    }

    /// The type of binder `index` of a function type or a tuple type, with
    /// `before` the values of the binders before it.
    pub fn binder_type(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        before: &[Value],
    ) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| {
                self.binder_type_start(resume, closure, pausable::push(resume, before))
            })
        })
    }

    pub(crate) fn binder_type_start(
        self,
        resume: Resume,
        closure: Closure,
        before: Values<Value>,
    ) -> Start<Result<Value, Wrong>> {
        let before = pausable::read(resume, before);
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
            Closure {
                source: closure.source,
                instance: closure.instance,
                environment: environment,
                term: binder.type_,
            },
            true,
        )
    }

    /// The result of a function type, given the value of every binder.
    pub fn result(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        binders: &[Value],
    ) -> Result<Value, Wrong> {
        work.nested(|work| {
            pausable::run_start(work, |resume| {
                self.result_start(resume, closure, pausable::push(resume, binders))
            })
        })
    }

    pub(crate) fn result_start(
        self,
        resume: Resume,
        closure: Closure,
        binders: Values<Value>,
    ) -> Start<Result<Value, Wrong>> {
        let binders = pausable::read(resume, binders);
        let block = self.world.source(closure.source);
        let Form::FunctionType { result, .. } = block.form(closure.term) else {
            return Start::Done(Err(Wrong::Malformed));
        };
        let environment = self.extended(closure.environment, binders);
        self.evaluate_start(
            resume,
            Closure {
                source: closure.source,
                instance: closure.instance,
                environment: environment,
                term: result,
            },
            true,
        )
    }

    /// The mark written on binder `index` of the form of a closure.
    pub fn binder_mark(self, closure: Closure, index: usize) -> Option<luminus_terms::Class> {
        match self.world.source(closure.source).form(closure.term) {
            Form::FunctionType { binders, .. }
            | Form::Function { binders, .. }
            | Form::TupleType { binders } => binders.get(index).mark,
            _ => None,
        }
    }

    /// How many binders the form of a closure has.
    pub fn binders(self, closure: Closure) -> usize {
        match self.world.source(closure.source).form(closure.term) {
            Form::FunctionType { binders, .. }
            | Form::Function { binders, .. }
            | Form::TupleType { binders } => binders.len(),
            _ => 0,
        }
    }

    pub fn extended(self, environment: Environment, values: &[Value]) -> Environment {
        values.iter().fold(environment, |environment, value| {
            self.store().push(environment, *value)
        })
    }
}

/// The kind a frozen term states.
fn known_kind<U>(kind: luminus_terms::Kinded<U>) -> Result<luminus_terms::Kind, Wrong> {
    match kind {
        luminus_terms::Kinded::Is(kind) => Ok(kind),
        luminus_terms::Kinded::Waits(_) => Err(Wrong::Malformed),
    }
}
