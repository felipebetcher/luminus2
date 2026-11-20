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
//! What evaluating a closure gives, and what opening a value to its weak
//! head gives, is kept in the store by all it read (`values.rs`,
//! `ReadUnder`), for every rule: a rule that reads again what any rule
//! read reads it in one lookup. A value kept saves the steps that made it,
//! and never changes what a computation gives: only one that ends keeps
//! its value, the one every rule computes.
//!
//! A step that reads the answer of a question no rule has given yet (a
//! layout, a property of a type: `waiting.rs`) stops there and notes the
//! question (`Work::want`): its value waits on the question
//! (`Head::Unanswered`), standing for the value whose step stopped, or
//! for the closure whose form decides by what it read. So every value
//! made is the one every rule computes, and is kept. Read once the
//! answer is given, a value that waits opens to what it stands for, and
//! the reading goes on from there; a weak head kept that waits is read
//! on from where it stopped.
//!
//! Time: O(the steps of the computation), each bounded by the budget the
//! rule gives, and expected O(1) for each closure or value kept. Space:
//! the values made, in the store, and one entry for each kept.

use luminus_structures::{GrowingStack, Stacks, deeper};
use luminus_terms::{Declaration, Ends, Form, Known, Read, SequenceStatement, Target, Term};

use crate::World;
use crate::values::{
    Closure, Elimination, Environment, Global, Head, Instance, Node, ReadUnder, Refinements,
    Resume, Source, Spine, Statement, StatementClosure, Store, Value,
};
use crate::waiting::Wanted;
use crate::world::{Clock, Context, Wrong};

/// The steps the computations of one rule may take before it refuses.
#[derive(Clone, Debug)]
pub struct Budget {
    pub(crate) steps: u64,
}

/// The steps a rule may take: a bound, past which it refuses.
const STEPS: u64 = 1 << 22;

/// The bytes the stacks of one computation may grow to: a bound, past
/// which it refuses.
const STACK: usize = 1 << 30;

impl Budget {
    pub fn new() -> Budget {
        Budget { steps: STEPS }
    }

    /// A computation that spends this budget, on a stack that grows.
    pub fn work(&mut self) -> Work<'_> {
        Work {
            budget: self,
            stack: GrowingStack::new(STACK, Stacks::default()),
            wanted: Vec::new(),
            waited: 0,
            last: None,
        }
    }
}

/// One computation in work: the budget it spends, its stack, and the
/// questions it read whose answers no rule had given yet (`waiting.rs`).
pub struct Work<'a> {
    budget: &'a mut Budget,
    stack: GrowingStack,
    wanted: Vec<Wanted>,
    /// How many times it read such a question: a step that read one
    /// since a count was taken stopped there.
    waited: u64,
    /// The question it read last with no answer given.
    last: Option<Wanted>,
}

impl Work<'_> {
    pub(crate) fn step(&mut self) -> Result<(), Wrong> {
        self.budget.steps = self.budget.steps.checked_sub(1).ok_or(Wrong::Bound)?;
        Ok(())
    }

    /// One level of a computation that nests, on a stack that grows:
    /// refused where the stack may grow no more.
    pub fn nested<T>(
        &mut self,
        level: impl FnOnce(&mut Self) -> Result<T, Wrong>,
    ) -> Result<T, Wrong> {
        deeper(self, |work| &mut work.stack, level).unwrap_or(Err(Wrong::Bound))
    }

    /// Notes that the computation read `wanted`, a question not answered
    /// yet: it went on as if what it read waits.
    pub(crate) fn want(&mut self, wanted: Wanted) {
        self.waited += 1;
        self.last = Some(wanted);
        if !self.wanted.contains(&wanted) {
            self.wanted.push(wanted);
        }
    }

    /// The questions the computation read with no answer given, each
    /// once, in the order it read them.
    pub(crate) fn wanted(&self) -> &[Wanted] {
        &self.wanted
    }

    /// How many times the computation read a question with no answer.
    pub(crate) fn waited(&self) -> u64 {
        self.waited
    }

    /// The question the computation read last with no answer given.
    pub(crate) fn last_wanted(&self) -> Option<Wanted> {
        self.last
    }

    /// The question the computation read last with no answer given,
    /// where it read one since `waited` counted `since`.
    fn stopped_since(&self, since: u64) -> Option<Wanted> {
        if self.waited == since {
            return None;
        }
        self.last
    }
}

impl Default for Budget {
    fn default() -> Self {
        Budget::new()
    }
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
        let Some(key) = self.kept(closure) else {
            return work.nested(|work| self.evaluate_form(work, closure));
        };
        let evaluations = &self.store().evaluations;
        if let Some(value) = evaluations.get(&key) {
            return Ok(value);
        }
        let value = work.nested(|work| self.evaluate_form(work, closure))?;
        evaluations.fill(key, value);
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

    fn evaluate_form(self, work: &mut Work<'_>, closure: Closure) -> Result<Value, Wrong> {
        let Closure {
            source,
            instance,
            term,
            environment,
        } = closure;
        work.step()?;
        let block = self.world.source(source);
        let store = self.store();
        Ok(match block.form(term) {
            Form::Variable(index) => store.lookup(environment, index).ok_or(Wrong::Malformed)?,
            Form::Mention(target, site) => {
                let (global, instance) = self.global(source, instance, target, site);
                self.mention(global, instance)?
            }
            Form::Sort(class, site) => {
                let level = match site {
                    None => store.lowest(),
                    Some(site) => self.sort_level(work, source, instance, site)?,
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
                let function = self.evaluate(work, source, instance, environment, function)?;
                let mut values = Vec::with_capacity(arguments.len());
                for argument in arguments.iter() {
                    values.push(self.evaluate(work, source, instance, environment, argument)?);
                }
                self.apply(work, function, &values)?
            }
            Form::TupleType { .. } => store.value(Node::TupleType(closure)),
            Form::Tuple { fields } => {
                let mut values = Vec::with_capacity(fields.len());
                for field in fields.iter() {
                    values.push(self.evaluate(work, source, instance, environment, field)?);
                }
                store.value(Node::Tuple(store.values(&values)))
            }
            Form::Projection { value, field } => {
                let value = self.evaluate(work, source, instance, environment, value)?;
                self.project(work, value, field)?
            }
            Form::Match { scrutinee, .. } => {
                let scrutinee = self.evaluate(work, source, instance, environment, scrutinee)?;
                self.match_value(work, scrutinee, closure)?
            }
            Form::Sequence { statements, .. } => {
                self.sequence_from(work, closure, (statements.start().word(), 0), None)?
            }
            Form::Number { .. } | Form::Offset { .. } | Form::List { .. } => {
                self.deciding(work, closure, |work| self.literal(work, closure))?
            }
            // A proof nothing opens, of its goal, which is closed
            // (`features/decided.rs`).
            Form::Decided { goal, .. } => {
                let proposition =
                    self.evaluate(work, source, instance, Environment::EMPTY, goal)?;
                store.value(Node::Proof { proposition })
            }
            Form::Cast {
                from, to, value, ..
            } => {
                let from = self.evaluate(work, source, instance, environment, from)?;
                let to = self.evaluate(work, source, instance, environment, to)?;
                let value = self.evaluate(work, source, instance, environment, value)?;
                self.cast(from, to, value)
            }
            Form::Ap {
                family,
                left,
                right,
                ..
            } => store.value(Node::Ap {
                family: self.evaluate(work, source, instance, environment, family)?,
                left: self.evaluate(work, source, instance, environment, left)?,
                right: self.evaluate(work, source, instance, environment, right)?,
            }),
            Form::Field { at, type_, field } => {
                let at = self.evaluate(work, source, instance, environment, at)?;
                let type_ = self.evaluate(work, source, instance, environment, type_)?;
                self.field_address(work, at, type_, field)?
            }
            Form::Array { .. } => {
                self.deciding(work, closure, |work| self.array_value(work, closure))?
            }
            // A list of cells seen as an array is the list.
            Form::Sized { cells, .. } => {
                self.evaluate(work, source, instance, environment, cells)?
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

    /// The value of `closure` as `evaluate` reads it, where the form
    /// decides by what it reads: one that read an answer not given yet
    /// waits on it, and is read again once it is given.
    fn deciding(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        evaluate: impl FnOnce(&mut Work<'_>) -> Result<Value, Wrong>,
    ) -> Result<Value, Wrong> {
        let waited = work.waited();
        let value = evaluate(work);
        match (value, work.stopped_since(waited)) {
            (Err(Wrong::Bound), _) | (_, None) => value,
            (_, Some(question)) => {
                Ok(self
                    .store()
                    .waiting(question, Resume::Closure(closure), Spine::NONE))
            }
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
        work.step()?;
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
                self.evaluate(work, closure.source, closure.instance, environment, body)?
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
                let proposition = work.nested(|work| self.weak_head(work, proposition))?;
                if let Some(question) = store.unanswered(proposition) {
                    return Ok(store.waiting(
                        question,
                        Resume::Value(function),
                        store.extend(Spine::NONE, Elimination::Apply(store.values(arguments))),
                    ));
                }
                let Node::FunctionType { closure, .. } = store.node(proposition) else {
                    return Err(Wrong::Malformed);
                };
                if self.binders(closure) != arguments.len() {
                    return Err(Wrong::Malformed);
                }
                let proposition = self.result(work, closure, arguments)?;
                store.value(Node::Proof { proposition })
            }
            Node::Family(family) => {
                work.nested(|work| self.family_applied(work, store.family_of(family), arguments))?
            }
            _ => return Err(Wrong::Malformed),
        })
    }

    /// The field `field` of `value`.
    pub fn project(self, work: &mut Work<'_>, value: Value, field: u32) -> Result<Value, Wrong> {
        work.step()?;
        let store = self.store();
        let value = self.weak_head(work, value)?;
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

    /// The address of the field `field` of the record in the cell at
    /// `at`, of the type `type_`: a step nothing opens, on an address
    /// that waits (`language/memory.md`, A record in a cell).
    pub fn field_address(
        self,
        work: &mut Work<'_>,
        at: Value,
        type_: Value,
        field: u32,
    ) -> Result<Value, Wrong> {
        work.step()?;
        let store = self.store();
        let at = self.weak_head(work, at)?;
        match store.node(at) {
            Node::Waits { head, spine } => Ok(store.value(Node::Waits {
                head,
                spine: store.extend(spine, Elimination::Field { type_, field }),
            })),
            _ => Err(Wrong::Malformed),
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
    pub fn match_value(
        self,
        work: &mut Work<'_>,
        scrutinee: Value,
        closure: Closure,
    ) -> Result<Value, Wrong> {
        work.step()?;
        let store = self.store();
        let scrutinee = self.weak_head(work, scrutinee)?;
        if let Some((global, _, arguments)) = self.rigid_parts(scrutinee) {
            let block = self.world.source(global.source);
            let Some(Declaration::Constructor { number, .. }) = block.declaration(global.member)
            else {
                return Err(Wrong::Malformed);
            };
            return self.branch_value(work, closure, number, &arguments);
        }
        // A proof the checker is not shown takes the branch its type
        // takes; a value that waits is read so where its head is.
        if let Node::Proof { .. } = store.node(scrutinee) {
            let waited = work.waited();
            match work.nested(|work| self.taken_by_its_type(work, scrutinee)) {
                Ok(Some(arguments)) => return self.branch_value(work, closure, 0, &arguments),
                Err(Wrong::Bound) => return Err(Wrong::Bound),
                Ok(None) | Err(_) => {
                    if let Some(question) = work.stopped_since(waited) {
                        return Ok(store.waiting(
                            question,
                            Resume::Value(scrutinee),
                            store.extend(Spine::NONE, Elimination::Match(closure)),
                        ));
                    }
                }
            }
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
                let proposition =
                    self.evaluate(work, closure.source, closure.instance, environment, motive)?;
                Ok(store.value(Node::Proof { proposition }))
            }
            _ => Err(Wrong::Malformed),
        }
    }

    /// The branch a `match` takes for the constructor `number` applied to
    /// `arguments`, its own or the default.
    fn branch_value(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        number: u32,
        arguments: &[Value],
    ) -> Result<Value, Wrong> {
        let block = self.world.source(closure.source);
        let Form::Match {
            branches, default, ..
        } = block.form(closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        let branch = branches.get(number).or(default).ok_or(Wrong::Malformed)?;
        self.branch_under(work, closure, branch, arguments)
    }

    /// A branch read under `closure`'s environment, given a constructor
    /// applied to `arguments`: its fields are the last of the arguments,
    /// and each hypothesis a proof of what it states.
    fn branch_under(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        branch: luminus_terms::Branch,
        arguments: &[Value],
    ) -> Result<Value, Wrong> {
        let block = self.world.source(closure.source);
        let form = block.branch_form(branch);
        let environment =
            self.fields_and_proofs(work, closure, arguments, form.fields(), form.hypotheses)?;
        self.evaluate(
            work,
            closure.source,
            closure.instance,
            environment,
            form.body,
        )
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
        let skipped = arguments
            .len()
            .checked_sub(fields)
            .ok_or(Wrong::Malformed)?;
        let store = self.store();
        let mut environment = self.extended(closure.environment, &arguments[skipped..]);
        for hypothesis in hypotheses.iter() {
            let proposition = self.evaluate(
                work,
                closure.source,
                closure.instance,
                environment,
                hypothesis,
            )?;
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
    pub fn sequence_from(
        self,
        work: &mut Work<'_>,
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
            work.step()?;
            let here = Closure {
                environment,
                ..closure
            };
            let at = |before| {
                store.statement(StatementClosure {
                    closure: here,
                    cursor: cursor.word(),
                    before,
                })
            };
            match statement {
                SequenceStatement::Bind { value, .. } => {
                    let value = self.evaluate(work, source, instance, environment, value)?;
                    environment = store.push(environment, value);
                }
                SequenceStatement::Open { value, names } => {
                    let value = self.evaluate(work, source, instance, environment, value)?;
                    for field in 0..names.len() as u32 {
                        environment = store.push(environment, self.project(work, value, field)?);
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
                        return self.evaluate(work, source, instance, environment, value);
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
                        None => self.evaluate(work, source, instance, environment, value)?,
                    };
                    let scrutinee = self.weak_head(work, scrutinee)?;
                    // A proof the checker is not shown is taken apart as
                    // a `match` takes it: by its type where that takes one
                    // constructor, and otherwise to a proof of the motive.
                    let by_type = match store.node(scrutinee) {
                        Node::Proof { .. } => {
                            let waited = work.waited();
                            match work.nested(|work| self.taken_by_its_type(work, scrutinee)) {
                                Ok(Some(arguments)) => Some((0, arguments)),
                                Err(Wrong::Bound) => return Err(Wrong::Bound),
                                Ok(None) | Err(_) => {
                                    if let Some(question) = work.stopped_since(waited) {
                                        return Ok(store.waiting(
                                            question,
                                            Resume::Value(scrutinee),
                                            store
                                                .extend(Spine::NONE, Elimination::Take(at(before))),
                                        ));
                                    }
                                    None
                                }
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
                                return self.branch_under(work, here, branch, &arguments);
                            }
                            let fields = names
                                .len()
                                .checked_sub(hypotheses.len())
                                .ok_or(Wrong::Malformed)?;
                            environment =
                                self.fields_and_proofs(work, here, &arguments, fields, hypotheses)?;
                        }
                        (None, Node::Waits { head, spine }) => {
                            return Ok(store.value(Node::Waits {
                                head,
                                spine: store.extend(spine, Elimination::Take(at(before))),
                            }));
                        }
                        (None, Node::Proof { .. } | Node::Ap { .. }) => {
                            let proposition =
                                self.evaluate(work, source, instance, environment, type_)?;
                            return Ok(store.value(Node::Proof { proposition }));
                        }
                        _ => return Err(Wrong::Malformed),
                    }
                }
            }
            before += statement.slots();
            cursor = next;
        }
        self.evaluate(work, source, instance, environment, result)
    }

    /// A join point given the eliminations of `spine`, where it opens: one
    /// that states how its calls go down opens to its function under its
    /// own name; a label, called, to the rest of its sequence under its
    /// name and the arguments. A name not called, and an `unbounded` join
    /// point, stay as they are.
    fn join_opened(
        self,
        work: &mut Work<'_>,
        join: Statement,
        spine: Spine,
    ) -> Result<Option<Value>, Wrong> {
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
                let function =
                    self.evaluate(work, closure.source, closure.instance, environment, value)?;
                self.apply(work, function, store.list(arguments))?
            }
            Ends::Rest(parameters) => {
                if parameters.len() != store.list(arguments).len() {
                    return Err(Wrong::Malformed);
                }
                self.sequence_from(
                    work,
                    Closure {
                        environment: self.extended(environment, store.list(arguments)),
                        ..closure
                    },
                    (next.word(), statement.before + 1 + parameters.len() as u32),
                    None,
                )?
            }
        };
        let mut rest = Spine::NONE;
        for elimination in &eliminations[1..] {
            rest = store.extend(rest, *elimination);
        }
        self.eliminated(work, called, rest).map(Some)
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
        let store = self.store();
        let heads = &store.heads;
        let reading = |value| self.under(value);
        // Each value read whose head was not kept: it is kept as where the
        // reading ends, a head or a value that waits on an answer, from
        // which a reading once the answer is given goes on.
        let mut read = Vec::new();
        let mut at = value;
        loop {
            if let Some(kept) = heads.get(&reading(at)) {
                if kept != at && store.unanswered(kept).is_some() {
                    at = kept;
                    continue;
                }
                at = kept;
                break;
            }
            match self.open(work, at)? {
                // A step that stopped for an answer keeps nothing of the
                // value it stopped at: read once the answer is given, the
                // value takes the step again.
                Some(opened) if store.waits_for(opened, at) => at = opened,
                Some(opened) => {
                    read.push(at);
                    at = opened;
                }
                None => {
                    if store.unanswered(at).is_none() {
                        read.push(at);
                    }
                    break;
                }
            }
        }
        for value in read {
            heads.fill(reading(value), at);
        }
        Ok(at)
    }

    /// `value` with what waits at its head opened one step: a variable a
    /// branch solved read as its solution, a call the rules compute
    /// computed (`number_values.rs`, `declared.rs`), a definition
    /// unfolded as far as the clock lets it. None where its head opens no
    /// further.
    pub fn open(self, work: &mut Work<'_>, value: Value) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let Node::Waits { head, spine } = store.node(value) else {
            return Ok(None);
        };
        // A value that waits opens to what it stands for once its
        // question is answered.
        if let Head::Unanswered(id) = head {
            let waiting = store.waiting_of(id);
            if self.answered(work, waiting.question).is_none() {
                return Ok(None);
            }
            work.step()?;
            let stands = match waiting.resume {
                Resume::Value(stands) => stands,
                Resume::Closure(closure) => {
                    work.nested(|work| self.evaluate_form(work, closure))?
                }
            };
            return self.eliminated(work, stands, spine).map(Some);
        }
        // A step that reads an answer not given yet stops there: the
        // value waits on it.
        let waited = work.waited();
        let stopped = |work: &mut Work<'_>| {
            work.stopped_since(waited)
                .map(|question| store.waiting(question, Resume::Value(value), Spine::NONE))
        };
        let opened = match head {
            Head::Variable(level) => match self.store().refined(self.refinements, level) {
                Some(solution) => {
                    work.step()?;
                    return self.eliminated(work, solution, spine).map(Some);
                }
                None => None,
            },
            Head::Global(global, instance) => {
                match work.nested(|work| self.computed(work, global, instance, spine))? {
                    Some(computed) => Some(computed),
                    None if work.waited() != waited => stopped(work),
                    None => work.nested(|work| self.call_opened(work, global, instance, spine))?,
                }
            }
            Head::Cast(cast) => work.nested(|work| self.cast_opened(work, cast, spine))?,
            Head::Join(statement) => {
                work.nested(|work| self.join_opened(work, statement, spine))?
            }
            Head::Repeated(_) | Head::Moved(_) | Head::Unanswered(_) => None,
        };
        let opened = match opened {
            Some(opened) => Some(opened),
            None => match work.nested(|work| self.match_by_type(work, head, spine))? {
                Some(opened) => Some(opened),
                None => stopped(work),
            },
        };
        if opened.is_some() {
            work.step()?;
        }
        Ok(opened)
    }

    /// A value that waits, at the first `match` in its spine read as the
    /// branch its scrutinee's type takes (`equality.rs`,
    /// `taken_by_its_type`): none where there is none, or the type takes
    /// none.
    fn match_by_type(
        self,
        work: &mut Work<'_>,
        head: Head,
        spine: Spine,
    ) -> Result<Option<Value>, Wrong> {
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
        let arguments = match self.taken_by_its_type(work, scrutinee) {
            Ok(Some(arguments)) => arguments,
            Err(Wrong::Bound) => return Err(Wrong::Bound),
            Ok(None) | Err(_) => return Ok(None),
        };
        let taken = self.branch_value(work, closure, 0, &arguments)?;
        self.eliminate(work, taken, &eliminations[at + 1..])
            .map(Some)
    }

    /// `value` given the eliminations of `spine`, outermost first.
    pub fn eliminated(
        self,
        work: &mut Work<'_>,
        value: Value,
        spine: Spine,
    ) -> Result<Value, Wrong> {
        self.eliminate(work, value, &self.store().eliminations(spine))
    }

    /// `value` given `eliminations`, in order.
    pub fn eliminate(
        self,
        work: &mut Work<'_>,
        value: Value,
        eliminations: &[Elimination],
    ) -> Result<Value, Wrong> {
        let mut value = value;
        for &elimination in eliminations {
            value = match elimination {
                Elimination::Apply(arguments) => {
                    let arguments = self.store().list(arguments).to_vec();
                    self.apply(work, value, &arguments)?
                }
                Elimination::Project(field) => {
                    work.nested(|work| self.project(work, value, field))?
                }
                Elimination::Field { type_, field } => {
                    work.nested(|work| self.field_address(work, value, type_, field))?
                }
                Elimination::Match(closure) => {
                    work.nested(|work| self.match_value(work, value, closure))?
                }
                Elimination::Take(statement) => {
                    let statement = self.store().statement_closure(statement);
                    work.nested(|work| {
                        self.sequence_from(
                            work,
                            statement.closure,
                            (statement.cursor, statement.before),
                            Some(value),
                        )
                    })?
                }
            };
        }
        Ok(value)
    }

    /// The type of binder `index` of a function type or a tuple type, with
    /// `before` the values of the binders before it.
    pub fn binder_type(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        before: &[Value],
    ) -> Result<Value, Wrong> {
        let block = self.world.source(closure.source);
        let binders = match block.form(closure.term) {
            Form::FunctionType { binders, .. }
            | Form::Function { binders, .. }
            | Form::TupleType { binders } => binders,
            _ => return Err(Wrong::Malformed),
        };
        let binder = binders.get(before.len());
        let environment = self.extended(closure.environment, before);
        self.evaluate(
            work,
            closure.source,
            closure.instance,
            environment,
            binder.type_,
        )
    }

    /// The result of a function type, given the value of every binder.
    pub fn result(
        self,
        work: &mut Work<'_>,
        closure: Closure,
        binders: &[Value],
    ) -> Result<Value, Wrong> {
        let block = self.world.source(closure.source);
        let Form::FunctionType { result, .. } = block.form(closure.term) else {
            return Err(Wrong::Malformed);
        };
        let environment = self.extended(closure.environment, binders);
        self.evaluate(work, closure.source, closure.instance, environment, result)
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
