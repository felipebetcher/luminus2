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
use luminus_terms::{Declaration, Form, Known, Read, Target, Term};

use crate::World;
use crate::values::{
    Closure, Elimination, Environment, Global, Head, Instance, LevelAtom, Node, Refinements,
    Source, Spine, Store, Value,
};
use crate::world::{Clock, Missing, Wrong};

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
}

impl Default for Budget {
    fn default() -> Self {
        Budget::new()
    }
}

/// Where a computation reads: the world, the clock of the block in
/// work, and what the branches around it learned of its variables.
#[derive(Clone, Copy)]
pub struct Reader<'w, 'b> {
    pub world: &'w World<'b>,
    pub clock: Clock,
    pub refinements: Refinements,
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
            Form::Match { scrutinee, .. } => {
                let scrutinee = self.evaluate(work, source, instance, environment, scrutinee)?;
                self.match_value(work, scrutinee, closure)?
            }
            Form::Number { .. } | Form::Offset { .. } | Form::List { .. } => {
                self.literal(work, closure)?
            }
            Form::Sequence { .. }
            | Form::Field { .. }
            | Form::Cut { .. }
            | Form::Mend { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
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
    /// its cycle is whole on the clock.
    pub(crate) fn unfolds(self, global: Global) -> bool {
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

    /// Whether a value is the `Equal` the library names, applied.
    pub fn is_equality(self, value: Value) -> bool {
        let Node::Rigid { global, .. } = self.store().node(value) else {
            return false;
        };
        matches!(
            self.world.source(global.source).known(global.member),
            Some(Known::Equal { .. })
        )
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
        match store.node(scrutinee) {
            Node::Waits { head, spine } => Ok(store.value(Node::Waits {
                head,
                spine: store.extend(spine, Elimination::Match(closure)),
            })),
            Node::Proof { .. } => Err(Wrong::Missing(Missing::ProofMatched)),
            _ => Err(Wrong::Malformed),
        }
    }

    /// The branch a `match` takes for the constructor `number` applied to
    /// `arguments`, its own or the default: its fields are the last of
    /// the arguments, and each hypothesis a proof of what it states.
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
        let form = block.branch_form(branch);
        let skipped = arguments
            .len()
            .checked_sub(form.fields())
            .ok_or(Wrong::Malformed)?;
        let store = self.store();
        let mut environment = self.extended(closure.environment, &arguments[skipped..]);
        for hypothesis in form.hypotheses.iter() {
            let proposition = self.evaluate(
                work,
                closure.source,
                closure.instance,
                environment,
                hypothesis,
            )?;
            environment = store.push(environment, store.value(Node::Proof { proposition }));
        }
        self.evaluate(
            work,
            closure.source,
            closure.instance,
            environment,
            form.body,
        )
    }

    /// `value` with what waits at its head opened: each definition
    /// unfolded, as far as the clock lets it, and each variable a branch
    /// solved read as its solution.
    pub fn weak_head(self, work: &mut Work<'_>, value: Value) -> Result<Value, Wrong> {
        let mut value = value;
        while let Some(opened) = self.open(work, value)? {
            value = opened;
        }
        Ok(value)
    }

    /// `value` with what waits at its head opened one step: a variable a
    /// branch solved read as its solution, a call the rules compute
    /// computed (`number_values.rs`, `declared.rs`), a definition
    /// unfolded as far as the clock lets it. None where its head opens no
    /// further.
    pub fn open(self, work: &mut Work<'_>, value: Value) -> Result<Option<Value>, Wrong> {
        let Node::Waits { head, spine } = self.store().node(value) else {
            return Ok(None);
        };
        let opened = match head {
            Head::Variable(level) => match self.store().refined(self.refinements, level) {
                Some(solution) => solution,
                None => return Ok(None),
            },
            Head::Global(global, instance) => {
                if let Some(computed) =
                    work.nested(|work| self.computed(work, global, instance, spine))?
                {
                    work.step()?;
                    return Ok(Some(computed));
                }
                let Some(Declaration::Definition { body, .. }) = self.declaration(global) else {
                    return Ok(None);
                };
                if !self.unfolds(global) {
                    return Ok(None);
                }
                self.evaluate(work, global.source, instance, Environment::EMPTY, body)?
            }
        };
        work.step()?;
        self.eliminated(work, opened, spine).map(Some)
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
                Elimination::Match(closure) => {
                    work.nested(|work| self.match_value(work, value, closure))?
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
