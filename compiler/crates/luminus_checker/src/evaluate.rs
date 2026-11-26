//! Evaluation (`language/theory.md`, Conversion and equality): a term read
//! under an environment gives a value of the store, by normalization by
//! evaluation. A function of the world: it changes nothing a rule reads,
//! and what it makes is interned.
//!
//! A definition is not unfolded where it is mentioned: its value waits on
//! it (`Head::Global`), and `weak_head` unfolds it where the head of a
//! value is read, by the clock of the block in work. A definition of a
//! block admitted before always unfolds, where its kind of declaration
//! lets it.
//!
//! Each function that may read an answer is a waiting function
//! (`#[waits]`): a step that reads the answer of a question its rule
//! holds no reply to (a layout, a property of a type: `waiting.rs`) waits
//! there in place for it, and goes on with it. What one keeps across a
//! wait that is no `Copy` value (the arguments of an application, the
//! eliminations of a spine) is frozen in the region of its run, through
//! the reader (`InRun`): a function takes a slice, of the world or of
//! the region.
//!
//! What evaluating a closure gives, and what opening a value to its weak
//! head gives, is kept in the store by all it read (`values.rs`,
//! `ReadUnder`), for every rule, where computing it ended: with the
//! questions it read and their answers (`Kept`). A rule that reads it
//! again reads it in one lookup, and reads those questions again from
//! its own replies, waiting for each it holds no reply to; it takes the
//! value where each answer is the one the value read, and else computes
//! its own, as where none is kept. So a value kept saves the steps that
//! made it and never changes what a rule gives, whichever rule kept it:
//! what it read is a pure function of the key and of the answers. A hole
//! another attempt told another term, or a kind a round assumed another
//! way, is an answer that differs.
//!
//! Each node evaluated and each head opened spends one of the run's fuel
//! (`luminus_rules::Runs::FUEL`), a value kept nothing.
//!
//! Time: O(the steps of the computation), each bounded by the fuel of the
//! run, and expected O(1) for each closure
//! or value kept. Space:
//! the values made, in the store, and one entry for each kept; the frames
//! of the calls in progress, on the run's stacks, and what they froze, in
//! the run's region.

use luminus_rules::{Chain, InRun, Region, Spent, waits};
use luminus_terms::{Declaration, Ends, Form, Kinded, Known, SequenceStatement, Target, Term};

use crate::World;
use crate::holes::Holes;
use crate::member_facts::Now;
use crate::values::{
    AtItsHead, Closure, Elimination, Environment, FunctionKind, Global, Head, HolesThrough,
    Instance, Kept, Node, ReadUnder, Refinements, Source, Spine, Statement, StatementClosure,
    Store, Value, Waiting, WeakHead,
};
use crate::waiting::caught;
use crate::world::{Clock, Context, Wrong};

/// How a reader reads a form that projects, matches or takes the field
/// of a value that waits: opened, as evaluation reads a glued value in the
/// elaboration-zoo, or as it stands, as its `quote` does.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reading {
    /// The value opened to its weak head, which the elimination reduces,
    /// or is added to where that waits.
    Opened,
    /// Where a value is read to be written back as a term (`folded`):
    /// the elimination is added to the value as it stands, nothing opened,
    /// as the source writes it. A term written so need not be reduced, and
    /// its writer opens a head only where it cannot write it as it stands.
    /// So a closure read under new variables meets a recursive call folded,
    /// writing it never unfolds the call again, and the reading costs the
    /// form, not what its calls compute. A head is always opened as
    /// `Opened` reads.
    Folded,
}

/// Where a computation reads: the world, the clock of the block in
/// work, what the branches around it learned of its variables, the
/// context that gives their types, and how many variables are bound
/// where it reads, so that a variable it binds is new. A unification
/// learns ahead of its context, and a comparison binds past it, so each
/// is kept apart.
#[derive(Clone, Copy)]
pub struct Reader<'w, 'b, R = Region<'w>> {
    pub world: &'w World<'b>,
    /// The region of the run the reader reads in, whose lifetime is
    /// `'w`; none where it is made outside a run, to be read in one
    /// (`within`).
    pub region: R,
    pub clock: Clock,
    pub refinements: Refinements,
    pub context: Context,
    pub depth: u32,
    pub reading: Reading,
}

impl<R: Copy> std::fmt::Debug for Reader<'_, '_, R> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "Reader({:?})", self.under(()))
    }
}

impl<'w, 'b, R: Copy> Reader<'w, 'b, R> {
    /// This reader, reading in `context`: its variables, their types and
    /// what the branches around learned of them.
    pub fn in_context(self, context: Context) -> Self {
        Reader {
            refinements: self.world.refinements(context),
            context,
            depth: self.world.depth(context),
            ..self
        }
    }

    /// This reader, reading a form as a value written back as a term is
    /// read (`Reading::Folded`).
    pub fn folded(self) -> Self {
        Reader {
            reading: Reading::Folded,
            ..self
        }
    }
}

impl<'w, 'b> Reader<'w, 'b, ()> {
    /// The reader that reads where `read` is read, made outside a run.
    pub fn of<T>(world: &'w World<'b>, read: ReadUnder<T>) -> Self {
        Reader {
            world,
            region: (),
            clock: read.clock,
            refinements: read.refinements,
            context: read.context,
            depth: read.depth,
            reading: Reading::Opened,
        }
    }
}

impl<'b> World<'b> {
    /// The reader in the run of `region`, at `clock`, in `context`.
    pub(crate) fn reader_in<'w>(
        &'w self,
        region: Region<'w>,
        clock: Clock,
        context: Context,
    ) -> Reader<'w, 'b> {
        Reader {
            world: self,
            region,
            clock,
            refinements: self.refinements(context),
            context,
            depth: self.depth(context),
            reading: Reading::Opened,
        }
    }
}

impl<'w> InRun<'w> for Reader<'w, '_> {
    fn region(self) -> Region<'w> {
        self.region
    }
}

impl<'w, 'b, R: Copy> Reader<'w, 'b, R> {
    /// This reader, read in the run whose region is `region`.
    pub fn in_run<'run>(self, region: Region<'run>) -> Reader<'run, 'b>
    where
        'w: 'run,
    {
        Reader {
            world: self.world,
            region,
            clock: self.clock,
            refinements: self.refinements,
            context: self.context,
            depth: self.depth,
            reading: Reading::Opened,
        }
    }

    pub fn store(self) -> &'w Store {
        &self.world.store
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
}

impl<'w, 'b> Reader<'w, 'b> {
    /// The value of `term`, read in `source` under `instance` and
    /// `environment`. Where the closure is kept (`kept`), its value is
    /// read from where it is, with the answers it read; and computed and
    /// kept where it is not.
    #[waits]
    pub fn evaluate(
        self,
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
        // What a folded reading gives is read once, by its writer.
        let Some(key) = self
            .kept(closure)
            .filter(|_| self.reading == Reading::Opened)
        else {
            return self.evaluate_form(closure).await;
        };
        let store = self.store();
        let kept = store.evaluations.get(&key);
        if let Some(kept) = kept
            && self.reread(kept.reads).await?
        {
            return Ok(kept.value);
        }
        let mark = self.read_mark();
        let value = self.evaluate_form(closure).await?;
        // Kept by the first run to end computing it: one that waited
        // meanwhile may find it kept by another, read under other answers.
        if store.evaluations.get(&key).is_none() {
            let reads = self.read_since(mark);
            store.evaluations.fill(key, Kept { value, reads });
        }
        Ok(value)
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
        let work = closure.source.members() == Source::Work;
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

    #[waits]
    fn evaluate_form(self, closure: Closure) -> Result<Value, Wrong> {
        self.region.spend(1).map_err(|Spent| Wrong::Bound)?;
        let Closure {
            source,
            instance,
            term,
            environment,
        } = closure;
        let block = self.world.source(source);
        let store = self.store();
        Ok(match block.form(term) {
            Form::Variable(index) => store.lookup(environment, index).ok_or(Wrong::Malformed)?,
            Form::Mention(target, site) => {
                let (global, instance) = self.global(source, instance, target, site);
                self.mention(global, instance).await?
            }
            Form::Sort(class, site) => {
                let level = match site {
                    None => store.lowest(),
                    Some(site) => self.sort_level(source, instance, site).await?,
                };
                store.value(Node::Sort { class, level })
            }
            Form::FunctionType {
                kind: Kinded::Waits(cell),
                ..
            }
            | Form::Function {
                kind: Kinded::Waits(cell),
                ..
            } if cell.named().is_none() => store.value(Node::Waits {
                head: Waiting::KindHole {
                    hole: cell,
                    closure,
                },
                spine: Spine::NONE,
            }),
            Form::FunctionType { kind, .. } => store.value(Node::FunctionType {
                kind: FunctionKind::of(kind),
                closure,
            }),
            Form::Function { kind, .. } => store.value(Node::Function {
                kind: FunctionKind::of(kind),
                closure,
            }),
            Form::Application {
                function,
                arguments,
            } => {
                let function = self
                    .evaluate(source, instance, environment, function)
                    .await?;
                let mut values: &[Value] = &[];
                for index in 0..arguments.len() {
                    let argument = arguments.get(index);
                    let value = self
                        .evaluate(source, instance, environment, argument)
                        .await?;
                    values = self.with(values, value);
                }
                self.apply(function, values).await?
            }
            Form::TupleType { .. } => store.value(Node::TupleType(closure)),
            Form::Tuple { fields } => {
                let mut values: &[Value] = &[];
                for index in 0..fields.len() {
                    let field = fields.get(index);
                    let value = self.evaluate(source, instance, environment, field).await?;
                    values = self.with(values, value);
                }
                store.value(Node::Tuple(store.values(values)))
            }
            Form::Projection { value, field } => {
                let value = self.evaluate(source, instance, environment, value).await?;
                self.project(value, field).await?
            }
            Form::Match { scrutinee, .. } => {
                let scrutinee = self
                    .evaluate(source, instance, environment, scrutinee)
                    .await?;
                self.match_value(scrutinee, closure).await?
            }
            Form::Sequence { statements, .. } => {
                self.sequence_from(closure, (statements.start().word(), 0), None)
                    .await?
            }
            Form::Number { .. } | Form::Offset { .. } | Form::List { .. } => {
                self.literal(closure).await?
            }
            // A proof nothing opens, of its goal, which is closed
            // (`features/decided.rs`). Read folded, it keeps its term, to
            // be written back as it is, and opens to that proof.
            Form::Decided { .. } => match self.reading {
                Reading::Opened => self.decided_opened(closure).await?,
                Reading::Folded => store.value(Node::Waits {
                    head: Head::Decided(Closure {
                        environment: Environment::EMPTY,
                        ..closure
                    })
                    .into(),
                    spine: Spine::NONE,
                }),
            },
            Form::Cast {
                from, to, value, ..
            } => {
                let from = self.evaluate(source, instance, environment, from).await?;
                let to = self.evaluate(source, instance, environment, to).await?;
                let value = self.evaluate(source, instance, environment, value).await?;
                self.cast(from, to, value)
            }
            Form::Ap {
                family,
                left,
                right,
                ..
            } => {
                let family = self.evaluate(source, instance, environment, family).await?;
                let left = self.evaluate(source, instance, environment, left).await?;
                let right = self.evaluate(source, instance, environment, right).await?;
                store.value(Node::Ap {
                    family,
                    left,
                    right,
                })
            }
            Form::Field { at, type_, field } => {
                let at = self.evaluate(source, instance, environment, at).await?;
                let type_ = self.evaluate(source, instance, environment, type_).await?;
                self.field_address(at, type_, field).await?
            }
            Form::Array { .. } => self.array_value(closure).await?,
            // A list of cells seen as an array is the list.
            Form::Sized { cells, .. } => {
                self.evaluate(source, instance, environment, cells).await?
            }
            // A move gives new tokens, which nothing opens.
            Form::Cut { .. } | Form::Mend { .. } => self.store().value(Node::Waits {
                head: Head::Moved(closure).into(),
                spine: Spine::NONE,
            }),
            Form::Unknown { unknown, renaming } => self.hole(unknown, renaming, environment)?,
        })
    }

    /// The proof the `decided` term `closure` is: of its goal, which is
    /// closed.
    #[waits]
    pub(crate) fn decided_opened(self, closure: Closure) -> Result<Value, Wrong> {
        let proposition = self.decided_goal(closure).await?;
        Ok(self.store().value(Node::Proof { proposition }))
    }

    /// The goal of the `decided` term `closure`, read where no local is
    /// visible.
    #[waits]
    pub fn decided_goal(self, closure: Closure) -> Result<Value, Wrong> {
        let Form::Decided { goal, .. } = self.world.source(closure.source).form(closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        self.evaluate(closure.source, closure.instance, Environment::EMPTY, goal)
            .await
    }

    /// The value a mention of `global` stands for: a `type` or a
    /// constructor is a value of its own; anything else waits on it.
    #[waits]
    pub fn mention(self, global: Global, instance: Instance) -> Result<Value, Wrong> {
        let (declaration, natural) = loop {
            let read = self.declaration_now(global).and_then(|declared| {
                Ok(match declared {
                    Ok(Some((declaration @ Declaration::Constructor { .. }, _))) => self
                        .natural_now(global)?
                        .map(|natural| (declaration, natural)),
                    Ok(Some((declaration, _))) => Ok((declaration, None)),
                    Ok(None) => Err(Wrong::Undeclared),
                    Err(wrong) => Err(wrong),
                })
            });
            match read {
                Ok(read) => break read?,
                Err(fact) => self.wait_for(fact).await?,
            }
        };
        let store = self.store();
        Ok(match declaration {
            Declaration::Former { .. } | Declaration::Constructor { .. } => {
                self.built(global, instance, &[], natural)
            }
            _ => store.value(Node::Waits {
                head: Head::Global(global, instance).into(),
                spine: Spine::NONE,
            }),
        })
    }

    /// `function` given `arguments`. A function whose kind waits on a hole
    /// is applied as any other: its kind is no part of what it computes.
    #[waits]
    pub fn apply<'a>(self, function: Value, arguments: &'a [Value]) -> Result<Value, Wrong> {
        let store = self.store();
        Ok(match store.node_as_it_stands(function) {
            Node::Function { closure, .. }
            | Node::Waits {
                head: Waiting::KindHole { closure, .. },
                spine: Spine::NONE,
            } => {
                let block = self.world.source(closure.source);
                let Form::Function { binders, body, .. } = block.form(closure.term) else {
                    return Err(Wrong::Malformed);
                };
                if binders.len() != arguments.len() {
                    return Err(Wrong::Malformed);
                }
                let environment = self.extended(closure.environment, arguments);
                self.evaluate(closure.source, closure.instance, environment, body)
                    .await?
            }
            Node::Rigid {
                global,
                instance,
                arguments: given,
            } => {
                let natural = loop {
                    match self.natural_now(global) {
                        Ok(natural) => break natural?,
                        Err(fact) => self.wait_for(fact).await?,
                    }
                };
                let mut all = store.list(given).to_vec();
                all.extend_from_slice(arguments);
                self.built(global, instance, &all, natural)
            }
            Node::Waits { head, spine } => store.value(Node::Waits {
                head,
                spine: store.extend(spine, Elimination::Apply(store.values(arguments))),
            }),
            // A proof of a function type given its binders is a proof of
            // its result there.
            Node::Proof { proposition } => {
                let proposition = self.weak_head(proposition).await?;
                let Node::FunctionType { closure, .. } = store.node(proposition) else {
                    return Err(Wrong::Malformed);
                };
                if self.binders(closure) != arguments.len() {
                    return Err(Wrong::Malformed);
                }
                let proposition = self.result(closure, arguments).await?;
                store.value(Node::Proof { proposition })
            }
            Node::Family(family) => {
                self.family_applied(store.family_of(family), arguments)
                    .await?
            }
            _ => return Err(Wrong::Malformed),
        })
    }

    /// The field `field` of `value`.
    #[waits]
    pub fn project(self, value: Value, field: u32) -> Result<Value, Wrong> {
        if let Some(kept) = self.as_it_stands(value, Elimination::Project(field)) {
            return Ok(kept);
        }
        let store = self.store();
        let value = self.weak_head(value).await?;
        Ok(match store.node(value) {
            Node::Tuple(fields) => *store
                .list(fields)
                .get(field as usize)
                .ok_or(Wrong::Malformed)?,
            // A record: its fields stand after the parameters of its type.
            Node::Rigid {
                global, arguments, ..
            } => {
                let parameters = loop {
                    match self.parameters_now(global) {
                        Ok(parameters) => break parameters?,
                        Err(fact) => self.wait_for(fact).await?,
                    }
                };
                *store
                    .list(arguments)
                    .get(parameters as usize + field as usize)
                    .ok_or(Wrong::Malformed)?
            }
            Node::Waits { head, spine } => store.value(Node::Waits {
                head: head.into(),
                spine: store.extend(spine, Elimination::Project(field)),
            }),
            _ => return Err(Wrong::Malformed),
        })
    }

    /// `value` taken further by `elimination` as it stands, where it waits
    /// and the reader reads it folded: nothing is opened.
    fn as_it_stands(self, value: Value, elimination: Elimination) -> Option<Value> {
        let store = self.store();
        match (self.reading, store.node_as_it_stands(value)) {
            (Reading::Folded, Node::Waits { head, spine }) => Some(store.value(Node::Waits {
                head,
                spine: store.extend(spine, elimination),
            })),
            _ => None,
        }
    }

    /// The address of the field `field` of the record in the cell at
    /// `at`, of the type `type_`: a step nothing opens, on an address
    /// that waits (`language/memory.md`, A record in a cell).
    #[waits]
    pub fn field_address(self, at: Value, type_: Value, field: u32) -> Result<Value, Wrong> {
        if let Some(kept) = self.as_it_stands(at, Elimination::Field { type_, field }) {
            return Ok(kept);
        }
        let store = self.store();
        let at = self.weak_head(at).await?;
        match store.node(at) {
            Node::Waits { head, spine } => Ok(store.value(Node::Waits {
                head: head.into(),
                spine: store.extend(spine, Elimination::Field { type_, field }),
            })),
            _ => Err(Wrong::Malformed),
        }
    }

    /// The address a field address is of, and the number of its field;
    /// none for any other value.
    #[waits]
    pub(crate) fn field_of(self, address: Value) -> Result<Option<(Value, u32)>, Wrong> {
        let store = self.store();
        let address = self.weak_head(address).await?;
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
        Ok(Some((
            store.value(Node::Waits {
                head: head.into(),
                spine,
            }),
            field,
        )))
    }

    /// How many parameters the `type` of a constructor has: the
    /// arguments of a value of it that are no fields.
    #[waits]
    pub fn parameters_of_constructor(self, constructor: Global) -> Result<u32, Wrong> {
        loop {
            match self.parameters_now(constructor) {
                Ok(parameters) => return parameters,
                Err(fact) => self.wait_for(fact).await?,
            }
        }
    }

    /// `parameters_of_constructor`, read at once (`Now`).
    pub(crate) fn parameters_now(self, constructor: Global) -> Now<u32> {
        let Ok(Some((Declaration::Constructor { former, .. }, _))) = self.whole_now(constructor)?
        else {
            return Ok(Err(Wrong::Malformed));
        };
        let former = Global {
            source: constructor.source,
            member: former,
        };
        Ok(match self.whole_now(former)? {
            Ok(Some((Declaration::Former { parameters, .. }, _))) => Ok(parameters),
            _ => Err(Wrong::Malformed),
        })
    }

    /// The `match` of `closure` on `scrutinee`: the branch of its
    /// constructor where it is a constructor applied, and a value that
    /// waits where it waits.
    #[waits]
    pub fn match_value(self, scrutinee: Value, closure: Closure) -> Result<Value, Wrong> {
        if let Some(kept) = self.as_it_stands(scrutinee, Elimination::Match(closure)) {
            return Ok(kept);
        }
        let store = self.store();
        let scrutinee = self.weak_head(scrutinee).await?;
        let parts = self
            .rigid_parts(scrutinee)
            .map(|(global, _, arguments)| (global, self.freeze(&arguments)));
        if let Some((global, arguments)) = parts {
            let declared = loop {
                match self.whole_now(global) {
                    Ok(declared) => break declared?,
                    Err(fact) => self.wait_for(fact).await?,
                }
            };
            let Some((Declaration::Constructor { number, .. }, _)) = declared else {
                return Err(Wrong::Malformed);
            };
            return self.branch_value(closure, number, arguments).await;
        }
        // A proof the checker is not shown takes the branch its type
        // takes; a value that waits is read so where its head is.
        if let Node::Proof { .. } = store.node(scrutinee)
            && let Some(arguments) = self.taken_by_type(scrutinee).await?
        {
            return self.branch_value(closure, 0, arguments).await;
        }
        match store.node(scrutinee) {
            Node::Waits { head, spine } => Ok(store.value(Node::Waits {
                head: head.into(),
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
                let environment = store.push(closure.environment, scrutinee.value());
                let proposition = self
                    .evaluate(closure.source, closure.instance, environment, motive)
                    .await?;
                Ok(store.value(Node::Proof { proposition }))
            }
            _ => Err(Wrong::Malformed),
        }
    }

    /// The arguments of the one constructor the type of `scrutinee` takes
    /// (`equality.rs`, `taken_by_its_type`); none where it takes none, or
    /// its type is not found.
    #[waits]
    fn taken_by_type<Read>(self, scrutinee: AtItsHead<Read>) -> Result<Option<&'w [Value]>, Wrong> {
        let taken = self.taken_by_its_type(scrutinee).await;
        Ok(match caught(taken)? {
            Ok(Some(taken)) => Some(self.freeze(&taken)),
            Ok(None) | Err(_) => None,
        })
    }

    /// The branch a `match` takes for the constructor `number` applied to
    /// `arguments`, its own or the default.
    #[waits]
    fn branch_value(
        self,
        closure: Closure,
        number: u32,
        arguments: &'w [Value],
    ) -> Result<Value, Wrong> {
        let block = self.world.source(closure.source);
        let Form::Match {
            branches, default, ..
        } = block.form(closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        let branch = branches.get(number).or(default).ok_or(Wrong::Malformed)?;
        self.branch_under(closure, branch, arguments).await
    }

    /// A branch read under `closure`'s environment, given a constructor
    /// applied to `arguments`: its fields are the last of the arguments,
    /// and each hypothesis a proof of what it states.
    #[waits]
    fn branch_under(
        self,
        closure: Closure,
        branch: luminus_terms::Branch,
        arguments: &'w [Value],
    ) -> Result<Value, Wrong> {
        let block = self.world.source(closure.source);
        let form = block.branch_form(branch);
        let environment = self.with_fields(closure, arguments, form.fields())?;
        let environment = self.proofs(closure, environment, form.hypotheses).await?;
        self.evaluate(closure.source, closure.instance, environment, form.body)
            .await
    }

    /// `closure`'s environment with the last `fields` of `arguments`.
    pub(crate) fn with_fields(
        self,
        closure: Closure,
        arguments: &[Value],
        fields: usize,
    ) -> Result<Environment, Wrong> {
        let skipped = arguments
            .len()
            .checked_sub(fields)
            .ok_or(Wrong::Malformed)?;
        Ok(self.extended(closure.environment, &arguments[skipped..]))
    }

    /// `environment` with a proof of what each of `hypotheses` states,
    /// read in `closure` under the names before it.
    #[waits]
    pub(crate) fn proofs(
        self,
        closure: Closure,
        environment: Environment,
        hypotheses: luminus_terms::Terms<'w>,
    ) -> Result<Environment, Wrong> {
        let store = self.store();
        let mut environment = environment;
        for index in 0..hypotheses.len() {
            let hypothesis = hypotheses.get(index);
            let proposition = self
                .evaluate(closure.source, closure.instance, environment, hypothesis)
                .await?;
            environment = store.push(environment, store.value(Node::Proof { proposition }));
        }
        Ok(environment)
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
    #[waits]
    pub fn sequence_from(
        self,
        closure: Closure,
        (cursor, before): (u32, u32),
        taken: Option<Value>,
    ) -> Result<Value, Wrong> {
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
                    let value = self.evaluate(source, instance, environment, value).await?;
                    environment = store.push(environment, value);
                }
                SequenceStatement::Open { value, names } => {
                    let value = self.evaluate(source, instance, environment, value).await?;
                    for field in 0..names.len() as u32 {
                        environment = store.push(environment, self.project(value, field).await?);
                    }
                }
                // A join point is its head; a label's entry is the value
                // of the sequence from here.
                SequenceStatement::Join { value, ends, .. } => {
                    let head = store.value(Node::Waits {
                        head: Head::Join(at(before)).into(),
                        spine: Spine::NONE,
                    });
                    environment = store.push(environment, head);
                    if let Ends::Rest(_) = ends {
                        return self.evaluate(source, instance, environment, value).await;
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
                        None => self.evaluate(source, instance, environment, value).await?,
                    };
                    let scrutinee = self.weak_head(scrutinee).await?;
                    // A proof the checker is not shown is taken apart as
                    // a `match` takes it: by its type where that takes one
                    // constructor, and otherwise to a proof of the motive.
                    let by_type = match store.node(scrutinee) {
                        Node::Proof { .. } => self
                            .taken_by_type(scrutinee)
                            .await?
                            .map(|arguments| (0, arguments)),
                        _ => None,
                    };
                    let parts = match by_type {
                        Some((number, arguments)) => Some((number, arguments)),
                        None => match self
                            .rigid_parts(scrutinee)
                            .map(|(global, _, arguments)| (global, self.freeze(&arguments)))
                        {
                            Some((global, arguments)) => {
                                let declared = loop {
                                    match self.whole_now(global) {
                                        Ok(declared) => break declared?,
                                        Err(fact) => self.wait_for(fact).await?,
                                    }
                                };
                                let Some((Declaration::Constructor { number, .. }, _)) = declared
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
                                return self.branch_under(here, branch, arguments).await;
                            }
                            let fields = names
                                .len()
                                .checked_sub(hypotheses.len())
                                .ok_or(Wrong::Malformed)?;
                            environment = self.with_fields(here, arguments, fields)?;
                            environment = self.proofs(here, environment, hypotheses).await?;
                        }
                        (None, Node::Waits { head, spine }) => {
                            return Ok(store.value(Node::Waits {
                                head: head.into(),
                                spine: store.extend(spine, Elimination::Take(at(before))),
                            }));
                        }
                        (None, Node::Proof { .. } | Node::Ap { .. }) => {
                            let proposition =
                                self.evaluate(source, instance, environment, type_).await?;
                            return Ok(store.value(Node::Proof { proposition }));
                        }
                        _ => return Err(Wrong::Malformed),
                    }
                }
            }
            before += statement.slots();
            cursor = next;
        }
        self.evaluate(source, instance, environment, result).await
    }

    /// A join point given the eliminations of `spine`, where it opens: one
    /// that states how its calls go down opens to its function under its
    /// own name; a label, called, to the rest of its sequence under its
    /// name and the arguments. A name not called, and an `unbounded` join
    /// point, stay as they are.
    #[waits]
    fn join_opened(self, join: Statement, spine: Spine) -> Result<Option<Value>, Wrong> {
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
        let eliminations = self.freeze(&store.eliminations(spine));
        let Some(&Elimination::Apply(arguments)) = eliminations.first() else {
            return Ok(None);
        };
        let name = store.value(Node::Waits {
            head: Head::Join(join).into(),
            spine: Spine::NONE,
        });
        let environment = store.push(closure.environment, name);
        let called = match ends {
            Ends::Unbounded => return Ok(None),
            Ends::Order(_) => {
                let function = self
                    .evaluate(closure.source, closure.instance, environment, value)
                    .await?;
                self.apply(function, store.list(arguments)).await?
            }
            Ends::Rest(parameters) => {
                if parameters.len() != store.list(arguments).len() {
                    return Err(Wrong::Malformed);
                }
                self.sequence_from(
                    Closure {
                        environment: self.extended(environment, store.list(arguments)),
                        ..closure
                    },
                    (next.word(), statement.before + 1 + parameters.len() as u32),
                    None,
                )
                .await?
            }
        };
        let mut rest = Spine::NONE;
        for &elimination in &eliminations[1..] {
            rest = store.extend(rest, elimination);
        }
        self.eliminated(called, rest).await.map(Some)
    }

    /// `value` with what waits at its head opened: each definition
    /// unfolded, as far as the clock lets it, and each variable a branch
    /// solved read as its solution. The head is kept, for the value and
    /// for each it opened to, each with the answers its own opening read.
    #[waits]
    pub fn weak_head(self, value: Value) -> Result<WeakHead, Wrong> {
        Ok(WeakHead::read(
            self.weak_head_where(value, Holes::Wait).await?,
        ))
    }

    /// Whether `value` is the variable at `level`: its weak head, every
    /// hole at its head read through, is that variable with nothing
    /// applied. A hole told later does not change it, as it changes what a
    /// value that waits on the hole is as it stands.
    #[waits]
    pub fn is_variable(self, value: Value, level: u32) -> Result<bool, Wrong> {
        let head = self.weak_head(value).await?;
        Ok(self.store().variable_level(head) == Some(level))
    }

    /// `value` opened as `weak_head` opens it, a hole at its head read
    /// as `holes` says: through, or not at all (`holes.rs`). Its head is
    /// kept for each way of reading a hole at the head, a reader that
    /// reads none stopping at one where the other goes through.
    #[waits]
    pub fn weak_head_where(self, value: Value, holes: Holes) -> Result<Value, Wrong> {
        if self.reading == Reading::Folded {
            let opening = Reader {
                reading: Reading::Opened,
                ..self
            };
            return opening.weak_head_where(value, holes).await;
        }
        let store = self.store();
        if !matches!(store.node_as_it_stands(value), Node::Waits { .. }) {
            return Ok(value);
        }
        let kept = store.heads.get(&(self.under(value), holes));
        if let Some(kept) = kept
            && self.reread(kept.reads).await?
        {
            return Ok(kept.value);
        }
        let mark = self.read_mark();
        // The values opened past `value`, each with where its reads began.
        let mut opened = Chain::EMPTY;
        let mut at = value;
        while let Some(next) = self.open_where(at, holes).await? {
            at = next;
            opened = opened.with(self, (at, self.read_mark()));
        }
        // A key kept for another attempt's answers keeps them.
        for (each, from) in opened.last_first() {
            let key = (self.under(each), holes);
            if store.heads.get(&key).is_none() {
                let reads = self.read_since(from);
                store.heads.fill(key, Kept { value: at, reads });
            }
        }
        if store.heads.get(&(self.under(value), holes)).is_none() {
            let reads = self.read_since(mark);
            store
                .heads
                .fill((self.under(value), holes), Kept { value: at, reads });
        }
        Ok(at)
    }

    /// `value` with what waits at its head opened one step: a variable a
    /// branch solved read as its solution, a call the rules compute
    /// computed (`number_values.rs`, `declared.rs`), a definition
    /// unfolded as far as the clock lets it. None where its head opens no
    /// further.
    #[waits]
    pub fn open(self, value: Value) -> Result<Option<Value>, Wrong> {
        self.open_where(value, Holes::Wait).await
    }

    /// `value` with the hole at its head read through once, once told:
    /// what a reader that tells one kind of hole from another reads past
    /// a hole of the other kind (`luminus_elaboration`, `tokens.rs`). None
    /// where no hole stands at its head. O(the hole's term opened).
    #[waits]
    pub fn hole_read_once(self, value: Value) -> Result<Option<Value>, Wrong> {
        let Node::Waits {
            head: Waiting::Hole { hole, scope },
            spine,
        } = self.store().node_as_it_stands(value)
        else {
            return Ok(None);
        };
        self.hole_opened(hole, scope, spine).await.map(Some)
    }

    /// `value` with each hole at its head read through, once told, and
    /// each variable there that a binding defines read as its definition
    /// (form C, `holes.rs`): what a name of the scope stands for, as a
    /// binding's hole was read before its name was a variable. Nothing
    /// else is opened: no member's definition is unfolded, and no
    /// refinement a branch taught is read.
    #[waits]
    pub fn holes_read(self, value: Value) -> Result<HolesThrough, Wrong> {
        let mut value = value;
        // The value whose variable was last opened to its definition: a
        // binding that gives a new value defines its name as the variable
        // itself (`sequences.rs`, `Gives`), which stands for itself.
        let mut defined_from: Option<Value> = None;
        loop {
            let store = self.store();
            let Node::Waits { head, spine } = store.node_as_it_stands(value) else {
                return Ok(HolesThrough::read(value));
            };
            value = match head {
                Waiting::Hole { hole, scope } => {
                    let read = self.hole_opened(hole, scope, spine).await?;
                    if defined_from
                        .is_some_and(|from| luminus_structures::Identity::identical(&from, &read))
                    {
                        return Ok(HolesThrough::read(read));
                    }
                    read
                }
                Waiting::KindHole { hole, closure } => {
                    self.kind_opened(hole, closure, spine).await?
                }
                Waiting::Head(Head::Variable(level)) => {
                    match store.defined(self.refinements, level) {
                        Some(definition) => {
                            defined_from = Some(value);
                            self.eliminated(definition, spine).await?
                        }
                        None => return Ok(HolesThrough::read(value)),
                    }
                }
                Waiting::Head(_) => return Ok(HolesThrough::read(value)),
            };
        }
    }

    /// `value` opened one step, as `open` opens it, a hole at its head
    /// read as `holes` says.
    #[waits]
    fn open_where(self, value: Value, holes: Holes) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let Node::Waits { head, spine } = store.node_as_it_stands(value) else {
            return Ok(None);
        };
        self.region.spend(1).map_err(|Spent| Wrong::Bound)?;
        let head = match head {
            Waiting::Head(head) => head,
            Waiting::Hole { hole, scope } => {
                return match holes {
                    Holes::Wait => self.hole_opened(hole, scope, spine).await.map(Some),
                    Holes::Require => Ok(None),
                };
            }
            Waiting::KindHole { hole, closure } => {
                return match holes {
                    Holes::Wait => self.kind_opened(hole, closure, spine).await.map(Some),
                    Holes::Require => Ok(None),
                };
            }
        };
        let opened = match head {
            Head::Variable(level) => match store.refined(self.refinements, level) {
                Some(solution) => {
                    return self.eliminated(solution, spine).await.map(Some);
                }
                None => None,
            },
            Head::Global(global, instance) => match self.computed(global, instance, spine).await? {
                Some(computed) => Some(computed),
                None => self.call_opened(global, instance, spine, false).await?,
            },
            Head::Cast(cast) => self.cast_opened(cast, spine).await?,
            Head::Join(statement) => self.join_opened(statement, spine).await?,
            Head::Decided(closure) => {
                let proof = self.decided_opened(closure).await?;
                Some(self.eliminated(proof, spine).await?)
            }
            Head::Repeated(_) | Head::Moved(_) => None,
        };
        match opened {
            Some(opened) => Ok(Some(opened)),
            None => self.match_by_type(head, spine).await,
        }
    }

    /// `value` with the variable at its head opened to the definition a
    /// binding gives it (`Learned::Defined`), where `other` is not that
    /// variable: conversion needs what it stands for. None where its head
    /// is no defined variable, or `other` is the same variable, whose
    /// spines are compared as they stand.
    #[waits]
    pub(crate) fn definition_opened(
        self,
        value: WeakHead,
        other: WeakHead,
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        if let (
            Node::Waits {
                head: Head::Variable(level),
                ..
            },
            Node::Waits {
                head: Head::Variable(other),
                ..
            },
        ) = (store.node(value), store.node(other))
            && level == other
        {
            return Ok(None);
        }
        self.definition_through(value.value()).await
    }

    /// `value`, whose head as it stands is a variable a binding defines,
    /// opened to that definition with its eliminations; none where its
    /// head is no such variable. What a writer that needs the value a name
    /// stands for reads, as Lean's `checkAssignment` expands a let-variable.
    #[waits]
    pub fn definition_through(self, value: Value) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let Node::Waits {
            head: Waiting::Head(Head::Variable(level)),
            spine,
        } = store.node_as_it_stands(value)
        else {
            return Ok(None);
        };
        let Some(definition) = store.defined(self.refinements, level) else {
            return Ok(None);
        };
        self.eliminated(definition, spine).await.map(Some)
    }

    /// The weak head of `value`, a name a binding defines read as the
    /// value it is (`language/syntax.md`, Blocks: a name bound to a value
    /// is that value). This is how unification and the opening of a value
    /// read a scrutinee, so that a local with a definition is no variable
    /// they solve or refine, whether the context holds the binding's value
    /// (the checker's sequence) or the name with its definition beside it
    /// (a hole's scope, `World::scope_given`). A binding that gives a new
    /// value defines its name as the variable itself, which stands for
    /// itself. O(the definitions opened), each one weak head.
    #[waits]
    pub fn weak_head_through_names(self, value: Value) -> Result<WeakHead, Wrong> {
        let variable = move |head: WeakHead| match self.store().node(head) {
            Node::Waits {
                head: Head::Variable(level),
                ..
            } => Some(level),
            _ => None,
        };
        let mut head = self.weak_head(value).await?;
        while let Some(level) = variable(head) {
            let Some(definition) = self.definition_through(head.value()).await? else {
                break;
            };
            let opened = self.weak_head(definition).await?;
            if variable(opened) == Some(level) {
                break;
            }
            head = opened;
        }
        Ok(head)
    }

    /// A value that waits, at the first `match` in its spine read as the
    /// branch its scrutinee's type takes (`equality.rs`,
    /// `taken_by_its_type`): none where there is none, or the type takes
    /// none.
    #[waits]
    fn match_by_type(self, head: Head, spine: Spine) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let eliminations = self.freeze(&store.eliminations(spine));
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
        for &elimination in &eliminations[..at] {
            before = store.extend(before, elimination);
        }
        // Its head is no hole: the reader has read one through.
        let scrutinee = HolesThrough::read(store.value(Node::Waits {
            head: head.into(),
            spine: before,
        }));
        // A type not found takes no branch by its type.
        let Some(arguments) = self.taken_by_type(scrutinee).await? else {
            return Ok(None);
        };
        let taken = self.branch_value(closure, 0, arguments).await?;
        self.eliminate(taken, &eliminations[at + 1..])
            .await
            .map(Some)
    }

    /// `value` given the eliminations of `spine`, outermost first.
    #[waits]
    pub fn eliminated(self, value: Value, spine: Spine) -> Result<Value, Wrong> {
        let eliminations = self.freeze(&self.store().eliminations(spine));
        self.eliminate(value, eliminations).await
    }

    /// `value` given `eliminations`, in order.
    #[waits]
    pub fn eliminate(self, value: Value, eliminations: &'w [Elimination]) -> Result<Value, Wrong> {
        let mut value = value;
        for &elimination in eliminations {
            value = match elimination {
                Elimination::Apply(arguments) => {
                    self.apply(value, self.store().list(arguments)).await?
                }
                Elimination::Project(field) => self.project(value, field).await?,
                Elimination::Field { type_, field } => {
                    self.field_address(value, type_, field).await?
                }
                Elimination::Match(closure) => self.match_value(value, closure).await?,
                Elimination::Take(statement) => {
                    let statement = self.store().statement_closure(statement);
                    self.sequence_from(
                        statement.closure,
                        (statement.cursor, statement.before),
                        Some(value),
                    )
                    .await?
                }
            };
        }
        Ok(value)
    }

    /// The type of binder `index` of a function type or a tuple type, with
    /// `before` the values of the binders before it.
    #[waits]
    pub fn binder_type<'a>(self, closure: Closure, before: &'a [Value]) -> Result<Value, Wrong> {
        let block = self.world.source(closure.source);
        let binders = match block.form(closure.term) {
            Form::FunctionType { binders, .. }
            | Form::Function { binders, .. }
            | Form::TupleType { binders } => binders,
            _ => return Err(Wrong::Malformed),
        };
        let binder = binders.get(before.len());
        let environment = self.extended(closure.environment, before);
        self.evaluate(closure.source, closure.instance, environment, binder.type_)
            .await
    }

    /// The default `= e` of binder `index` of a list of binders, with
    /// `before` the values of the binders before it; none where the
    /// binder writes no term for its default.
    #[waits]
    pub fn binder_default<'a>(
        self,
        closure: Closure,
        before: &'a [Value],
    ) -> Result<Option<Value>, Wrong> {
        let block = self.world.source(closure.source);
        let binders = match block.form(closure.term) {
            Form::FunctionType { binders, .. }
            | Form::Function { binders, .. }
            | Form::TupleType { binders } => binders,
            _ => return Err(Wrong::Malformed),
        };
        let luminus_terms::Default::Given(default) = binders.get(before.len()).default else {
            return Ok(None);
        };
        let environment = self.extended(closure.environment, before);
        let value = self
            .evaluate(closure.source, closure.instance, environment, default)
            .await?;
        Ok(Some(value))
    }

    /// The result of a function type, given the value of every binder.
    #[waits]
    pub fn result<'a>(self, closure: Closure, binders: &'a [Value]) -> Result<Value, Wrong> {
        let block = self.world.source(closure.source);
        let Form::FunctionType { result, .. } = block.form(closure.term) else {
            return Err(Wrong::Malformed);
        };
        let environment = self.extended(closure.environment, binders);
        self.evaluate(closure.source, closure.instance, environment, result)
            .await
    }
}

impl<'w, 'b> Reader<'w, 'b> {
    /// How many binders the declared type of a member has: none where it
    /// is no function type.
    #[waits]
    pub fn declared_binders(self, global: Global) -> Result<Option<usize>, Wrong> {
        let Some((declaration, source)) = self.declaration_whole(global).await? else {
            return Ok(None);
        };
        Ok(Some(
            match self.world.source(source).form(declaration.type_()) {
                Form::FunctionType { binders, .. } => binders.len(),
                _ => 0,
            },
        ))
    }

    /// How many fields a constructor has, where its `type` is a record:
    /// of one constructor and no index, and no quotient. Such a value
    /// converts with its constructor applied to its projections
    /// (`language/theory.md`, Eta).
    #[waits]
    pub fn record_fields(self, constructor: Global) -> Result<Option<usize>, Wrong> {
        Ok(self.record(constructor).await?.map(|record| record.fields))
    }

    /// How many fields a constructor has, where a value of its `type`
    /// converts with it applied to its projections: a record
    /// (`record_fields`) that holds no value of itself in a field,
    /// directly or through tuple types (`language/theory.md`, Eta).
    #[waits]
    pub fn eta_fields(self, constructor: Global) -> Result<Option<usize>, Wrong> {
        Ok(self
            .record(constructor)
            .await?
            .filter(|record| !record.holds_itself)
            .map(|record| record.fields))
    }

    /// The record a constructor builds, read off its declaration and its
    /// former's (`World::record`).
    #[waits]
    fn record(self, constructor: Global) -> Result<Option<Record>, Wrong> {
        let Some(declared) = self.declaration_whole(constructor).await? else {
            return Ok(None);
        };
        let Declaration::Constructor { former, .. } = declared.0 else {
            return Ok(None);
        };
        let former = Global {
            source: constructor.source,
            member: former,
        };
        let Some(former_declared) = self.declaration_whole(former).await? else {
            return Ok(None);
        };
        Ok(self.world.record(former, former_declared, declared))
    }
}

/// A `type` of one constructor and no index that is no quotient, as
/// conversion reads it (`language/theory.md`, Eta): how many fields its
/// constructor has, and whether one of them holds a value of the `type`,
/// directly or through tuple types, which leaves it no eta.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Record {
    pub(crate) fields: usize,
    pub(crate) holds_itself: bool,
}

impl World<'_> {
    /// The record `former` is, from its declaration and its
    /// constructor's, each with the store its terms are of; none where it
    /// is no record. O(the field types, and the types of the fields of
    /// the tuple types in them).
    pub(crate) fn record(
        &self,
        former: Global,
        (former_declared, former_source): (Declaration, Source),
        (constructor, source): (Declaration, Source),
    ) -> Option<Record> {
        let Declaration::Former { parameters, .. } = former_declared else {
            return None;
        };
        let block = self.source(former.source);
        let binders = |declared: Declaration, source: Source| match self
            .source(source)
            .form(declared.type_())
        {
            Form::FunctionType { binders, .. } => binders.len(),
            _ => 0,
        };
        let indexed = binders(former_declared, former_source) != parameters as usize;
        let quotient = matches!(block.known(former.member), Some(Known::Quotient { .. }));
        if indexed || quotient || block.constructors(former.member).len() != 1 {
            return None;
        }
        let fields = binders(constructor, source).checked_sub(parameters as usize)?;
        let terms = self.source(source);
        let holds_itself = constructor.holds_its_former(parameters, |term| terms.form(term));
        Some(Record {
            fields,
            holds_itself,
        })
    }
}

impl<'w, 'b, R: Copy> Reader<'w, 'b, R> {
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
            Target::Own(member) => (
                Global {
                    source: source.members(),
                    member,
                },
                instance,
            ),
            Target::Imported(import) => {
                let source_of_site = source;
                let (block, member) = self.world.source(source).imported(import);
                let source = self.store().source(block);
                let instance = match site {
                    Some(site) => self.under_mention(source_of_site, instance, site),
                    None => self
                        .store()
                        .instance(instance, source_of_site.members(), None),
                };
                (Global { source, member }, instance)
            }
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
