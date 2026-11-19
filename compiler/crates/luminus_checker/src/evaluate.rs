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
//! Time: O(the steps of the computation), each bounded by the budget the
//! rule gives. Space: the values made, in the store.

use luminus_structures::{GrowingStack, Stacks, deeper};
use luminus_terms::{Declaration, Form, Read, Target, Term};

use crate::World;
use crate::values::{
    Closure, Elimination, Environment, Global, Head, Instance, LevelAtom, Node, Source, Spine,
    Store, Value,
};
use crate::world::{Clock, Wrong};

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
        }
    }
}

/// One computation in work: the budget it spends and its stack.
pub struct Work<'a> {
    budget: &'a mut Budget,
    stack: GrowingStack,
}

impl Work<'_> {
    fn step(&mut self) -> Result<(), Wrong> {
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
}

impl Default for Budget {
    fn default() -> Self {
        Budget::new()
    }
}

/// Where a computation reads: the world, and the clock of the block in
/// work.
#[derive(Clone, Copy)]
pub struct Reader<'w, 'b> {
    pub world: &'w World<'b>,
    pub clock: Clock,
}

impl<'w, 'b> Reader<'w, 'b> {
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
        work.nested(|work| self.evaluate_form(work, source, instance, environment, term))
    }

    fn evaluate_form(
        self,
        work: &mut Work<'_>,
        source: Source,
        instance: Instance,
        environment: Environment,
        term: Term,
    ) -> Result<Value, Wrong> {
        work.step()?;
        let block = self.world.source(source);
        let store = self.store();
        let closure = Closure {
            source,
            instance,
            term,
            environment,
        };
        Ok(match block.form(term) {
            Form::Variable(index) => store.lookup(environment, index).ok_or(Wrong::Malformed)?,
            Form::Mention(target, site) => {
                let (global, instance) = self.global(source, instance, target, site);
                self.mention(global, instance)?
            }
            Form::Sort(class, site) => {
                let level = match site {
                    None => store.lowest(),
                    Some(site) => {
                        let key = Store::instance_key(instance);
                        match block.defined(site) {
                            Some(atoms) => store.level(
                                atoms
                                    .iter()
                                    .map(|atom| LevelAtom {
                                        at: atom.level.map(|site| (source, key, site)),
                                        steps: atom.steps,
                                    })
                                    .collect(),
                            ),
                            None => store.level(vec![LevelAtom {
                                at: Some((source, key, site)),
                                steps: 0,
                            }]),
                        }
                    }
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
            Form::Sequence { .. }
            | Form::Match { .. }
            | Form::Field { .. }
            | Form::Cut { .. }
            | Form::Mend { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Array { .. }
            | Form::Sized { .. }
            | Form::Unknown { .. } => return Err(Wrong::Unread(block.tag(term))),
        })
    }

    /// The member a mention names, and the instance it is read under: a
    /// mention of a member of another block is an instance of its own
    /// (`language/theory.md`, Universes).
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
                let (block, member) = self.world.source(source).imported(import);
                let source = self.store().source(block);
                (
                    Global { source, member },
                    self.store().instance(instance, site),
                )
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
                store.value(Node::Rigid {
                    global,
                    instance,
                    arguments: crate::values::Values::NONE,
                })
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
    /// its cycle is whole on the clock.
    fn unfolds(self, global: Global) -> bool {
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
                store.value(Node::Rigid {
                    global,
                    instance,
                    arguments: store.values(&all),
                })
            }
            Node::Waits { head, spine } => store.value(Node::Waits {
                head,
                spine: store.extend(spine, Elimination::Apply(store.values(arguments))),
            }),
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
            Node::Waits { head, spine } => store.value(Node::Waits {
                head,
                spine: store.extend(spine, Elimination::Project(field)),
            }),
            _ => return Err(Wrong::Malformed),
        })
    }

    /// `value` with each definition at its head unfolded, as far as the
    /// clock lets it.
    pub fn weak_head(self, work: &mut Work<'_>, value: Value) -> Result<Value, Wrong> {
        let mut value = value;
        loop {
            let Node::Waits {
                head: Head::Global(global, instance),
                spine,
            } = self.store().node(value)
            else {
                return Ok(value);
            };
            let Some(Declaration::Definition { body, .. }) = self.declaration(global) else {
                return Ok(value);
            };
            if !self.unfolds(global) {
                return Ok(value);
            }
            work.step()?;
            let mut unfolded =
                self.evaluate(work, global.source, instance, Environment::EMPTY, body)?;
            for elimination in self.store().eliminations(spine) {
                unfolded = match elimination {
                    Elimination::Apply(arguments) => {
                        let arguments = self.store().list(arguments).to_vec();
                        self.apply(work, unfolded, &arguments)?
                    }
                    Elimination::Project(field) => {
                        work.nested(|work| self.project(work, unfolded, field))?
                    }
                };
            }
            value = unfolded;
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
