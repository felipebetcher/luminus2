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
use crate::pausable::{self, Pausable, Resume, Slice, call, nest};
use crate::values::{
    Closure, Elimination, Environment, Global, Head, Instance, Kept, Node, ReadUnder, Refinements,
    Source, Spine, Statement, StatementClosure, Store, Value,
};
use crate::waiting::{Call, Recorded, Work, caught};
use crate::world::{Clock, Context, Wrong};

/// A call of a resume point in a coroutine (`waiting.rs`,
/// `Work::resume_point`): what the frame being taken up hands back, or
/// `LEVEL` called, its result recorded, or the frame of `CALL` noted
/// where it stopped.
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
                call,
                Call::Evaluated {
                    closure,
                    read: self.under(()),
                },
                self.evaluated_c(closure),
                Value
            )
        }
    }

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
                    let function = call!(
                        resume,
                        self.evaluate_c(source, instance, environment, function)
                    )?;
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
                    let value = call!(
                        resume,
                        self.evaluate_c(source, instance, environment, value)
                    )?;
                    call!(resume, self.project_c(value, field))?
                }
                Form::Match { scrutinee, .. } => {
                    let scrutinee = call!(
                        resume,
                        self.evaluate_c(source, instance, environment, scrutinee)
                    )?;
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
                    let value = call!(
                        resume,
                        self.evaluate_c(source, instance, environment, value)
                    )?;
                    self.cast(from, to, value)
                }
                Form::Ap {
                    family,
                    left,
                    right,
                    ..
                } => {
                    let family = call!(
                        resume,
                        self.evaluate_c(source, instance, environment, family)
                    )?;
                    let left = call!(resume, self.evaluate_c(source, instance, environment, left))?;
                    let right = call!(
                        resume,
                        self.evaluate_c(source, instance, environment, right)
                    )?;
                    store.value(Node::Ap {
                        family,
                        left,
                        right,
                    })
                }
                Form::Field { at, type_, field } => {
                    let at = call!(resume, self.evaluate_c(source, instance, environment, at))?;
                    let type_ = call!(
                        resume,
                        self.evaluate_c(source, instance, environment, type_)
                    )?;
                    call!(resume, self.field_address_c(at, type_, field))?
                }
                Form::Array { .. } => self.array_value(resume.work(), closure)?,
                // A list of cells seen as an array is the list.
                Form::Sized { cells, .. } => call!(
                    resume,
                    self.evaluate_c(source, instance, environment, cells)
                )?,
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
                Node::Family(family) => resume
                    .work()
                    .nested(|work| self.family_applied(work, store.family_of(family), arguments))?,
                _ => return Err(Wrong::Malformed),
            })
        }
    }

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
                return call!(
                    resume,
                    self.branch_value_c(closure, 0, Slice::of(&arguments))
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
                        let value = call!(
                            resume,
                            self.evaluate_c(source, instance, environment, value)
                        )?;
                        environment = store.push(environment, value);
                    }
                    SequenceStatement::Open { value, names } => {
                        let value = call!(
                            resume,
                            self.evaluate_c(source, instance, environment, value)
                        )?;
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
                                    let Some(Declaration::Constructor { number, .. }) =
                                        self.world.source(global.source).declaration(global.member)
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
            call!(
                resume,
                self.evaluate_c(source, instance, environment, result)
            )
        }
    }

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
                call,
                Call::Opened(self.under(value)),
                self.opened_c(value),
                Value
            )
        }
    }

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
                call,
                Call::Stepped(self.under(value)),
                self.stepped_c(value),
                Option<Value>
            )
        }
    }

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
            let taken = call!(
                resume,
                self.branch_value_c(closure, 0, Slice::of(&arguments))
            )?;
            call!(
                resume,
                self.eliminate_c(taken, Slice::of(&eliminations[at + 1..]))
            )
            .map(Some)
        }
    }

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

#[cfg(test)]
mod frame_sizes {
    use super::*;

    /// The bytes of what `make` gives, never called.
    fn bytes<A, R>(_: impl FnOnce(A) -> R) -> usize {
        std::mem::size_of::<R>()
    }

    /// The bytes of each coroutine of evaluation, as the frame stack
    /// holds it: `cargo test -p luminus_checker frame_sizes -- --nocapture`.
    #[test]
    fn frame_sizes() {
        let sizes = [
            (
                "evaluate",
                bytes(
                    |(r, s, i, e, t): (Reader<'_, '_>, Source, Instance, Environment, Term)| {
                        r.evaluate_c(s, i, e, t)
                    },
                ),
            ),
            (
                "evaluated",
                bytes(|(r, c): (Reader<'_, '_>, Closure)| r.evaluated_c(c)),
            ),
            (
                "evaluate_form",
                bytes(|(r, c): (Reader<'_, '_>, Closure)| r.evaluate_form_c(c)),
            ),
            (
                "apply",
                bytes(|(r, v, a): (Reader<'_, '_>, Value, Slice<Value>)| r.apply_c(v, a)),
            ),
            (
                "project",
                bytes(|(r, v): (Reader<'_, '_>, Value)| r.project_c(v, 0)),
            ),
            (
                "field_address",
                bytes(|(r, v): (Reader<'_, '_>, Value)| r.field_address_c(v, v, 0)),
            ),
            (
                "match_value",
                bytes(|(r, v, c): (Reader<'_, '_>, Value, Closure)| r.match_value_c(v, c)),
            ),
            (
                "branch_value",
                bytes(|(r, c, a): (Reader<'_, '_>, Closure, Slice<Value>)| {
                    r.branch_value_c(c, 0, a)
                }),
            ),
            (
                "branch_under",
                bytes(
                    |(r, c, b, a): (
                        Reader<'_, '_>,
                        Closure,
                        luminus_terms::Branch,
                        Slice<Value>,
                    )| r.branch_under_c(c, b, a),
                ),
            ),
            (
                "fields_and_proofs",
                bytes(
                    |(r, c, a, h): (
                        Reader<'_, '_>,
                        Closure,
                        Slice<Value>,
                        luminus_terms::Terms<'_>,
                    )| r.fields_and_proofs_c(c, a, 0, h),
                ),
            ),
            (
                "sequence_from",
                bytes(|(r, c): (Reader<'_, '_>, Closure)| r.sequence_from_c(c, (0, 0), None)),
            ),
            (
                "join_opened",
                bytes(|(r, s, p): (Reader<'_, '_>, Statement, Spine)| r.join_opened_c(s, p)),
            ),
            (
                "weak_head",
                bytes(|(r, v): (Reader<'_, '_>, Value)| r.weak_head_c(v)),
            ),
            (
                "opened",
                bytes(|(r, v): (Reader<'_, '_>, Value)| r.opened_c(v)),
            ),
            ("open", bytes(|(r, v): (Reader<'_, '_>, Value)| r.open_c(v))),
            (
                "stepped",
                bytes(|(r, v): (Reader<'_, '_>, Value)| r.stepped_c(v)),
            ),
            (
                "match_by_type",
                bytes(|(r, h, p): (Reader<'_, '_>, Head, Spine)| r.match_by_type_c(h, p)),
            ),
            (
                "eliminated",
                bytes(|(r, v, p): (Reader<'_, '_>, Value, Spine)| r.eliminated_c(v, p)),
            ),
            (
                "eliminate",
                bytes(|(r, v, e): (Reader<'_, '_>, Value, Slice<Elimination>)| r.eliminate_c(v, e)),
            ),
            (
                "binder_type",
                bytes(|(r, c, b): (Reader<'_, '_>, Closure, Slice<Value>)| r.binder_type_c(c, b)),
            ),
            (
                "result",
                bytes(|(r, c, b): (Reader<'_, '_>, Closure, Slice<Value>)| r.result_c(c, b)),
            ),
        ];
        let reader = std::mem::size_of::<Reader<'_, '_>>();
        println!(
            "Reader {reader} B, Closure {} B, Value {} B",
            std::mem::size_of::<Closure>(),
            std::mem::size_of::<Value>()
        );
        for (name, size) in sizes {
            println!("frame\t{name}\t{size}");
        }
    }
}
