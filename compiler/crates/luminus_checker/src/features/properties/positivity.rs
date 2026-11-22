//! Where the `type`s being declared may stand in a field
//! (`language/syntax.md`, Inductive types, Positivity), as the walk of
//! the field's type reads it (`mod.rs`), and what the block asks of each
//! constructor it declares (`Constructed`).
//!
//! The types being declared are the `type`s of the block in work, the
//! cycle the constructor is in, read where the block is whole: so a
//! definition of the block is read through its body. One stands in a
//! field only in a strictly
//! positive position: as the type of the field, a field of a tuple type,
//! the result of a function type, a `contained` argument of a declared
//! former, an argument of a `type` that its fields hold only so, and a
//! branch of a `match` that waits on a variable. Anywhere else, a binder
//! of a function type, an argument of a declared former that its
//! `#[polarity(...)]` does not state `contained` or `unused`, an index,
//! an argument of a type being declared, or a value that waits, a part
//! may not name one (LUS5004). A type given to another `type` stands for
//! the parts of that type where the walk meets it (`canonical.rs`): so
//! `List(Self)` is accepted and `Wrap(Self)`, whose field takes a `T`, is
//! not.
//!
//! A `type` that states `free` has no field used once (LUS2018,
//! `language/syntax.md`, Inductive types).
//!
//! Time: the walk of each field's type, and one visit of each part a
//! position reads that must not name a type being declared.

use luminus_rules::Root;
use luminus_rules::{Array, Owned, Question, Refusal, ValueId, Values, ask, indices, rule, waits};
use luminus_terms::{Class, Declaration, Form, Judgment, Member, Polarity, Read};

use super::class::{Answer, TypeClass};
use super::{Next, Parts, Properties, Property, Shape, Walk};
use crate::World;
use crate::evaluate::Reader;
use crate::values::{Environment, Instance, Node, Refinements, Source, Value};
use crate::waiting::{Budget, driven};
use crate::world::{Asked, Clock, Context, Wrong};

impl Walk<'_, '_> {
    /// Positivity at a type the walk reads without its parts.
    #[waits]
    pub(super) fn positive_leaf(self, type_: Value, shape: Shape) -> Result<Next, Wrong> {
        match shape {
            Shape::Sort => Ok(Next::Answer(1)),
            Shape::Function { closure, .. } => {
                let values = Values::new(run);
                let mut context = self.asked.context;
                for _ in 0..self.reader.binders(closure) {
                    let binder = self.reader.binder_type_values(closure, values).await?;
                    if self.mentions_declared(binder).await? {
                        return Ok(Next::Answer(0));
                    }
                    values.push(run, self.store().variable(self.world.depth(context)));
                    context = self.world.bind(context, binder, None);
                }
                let result = self.reader.result_values(closure, values).await?;
                let mut next = Parts::new(vec![1]);
                next.ask(self.part(Property::Positive, result, context), 0, None);
                Ok(next.then(false, super::Ending::Nothing))
            }
            Shape::Declared {
                global,
                instance,
                arguments,
            } => {
                let polarities =
                    Values::of(run, &self.polarities(global, instance, arguments).await?);
                let next = Owned::new(run, Parts::new(vec![1]));
                for (argument, polarity) in polarities {
                    match polarity {
                        Polarity::Contained => next.with(run, |next| {
                            next.ask(
                                self.part(Property::Positive, argument, self.asked.context),
                                0,
                                None,
                            )
                        }),
                        Polarity::Unused => {}
                        Polarity::Positive | Polarity::Negative | Polarity::Mixed => {
                            if self.mentions_declared(argument).await? {
                                return Ok(Next::Answer(0));
                            }
                        }
                    }
                }
                Ok(next
                    .with(run, std::mem::take)
                    .then(false, super::Ending::Nothing))
            }
            // A type being declared, at arguments that name none; any
            // other value that waits, where it names none.
            Shape::Ahead { arguments, .. } => {
                let arguments = self.store().list(arguments);
                for at in 0..arguments.len() {
                    if self.mentions_declared(arguments[at]).await? {
                        return Ok(Next::Answer(0));
                    }
                }
                Ok(Next::Answer(1))
            }
            Shape::Waiting | Shape::Branches { .. } => Ok(Next::Answer(u64::from(
                !self.mentions_declared(type_).await?,
            ))),
            Shape::Tuple(_) | Shape::Former { .. } | Shape::Standing(_) => Err(Wrong::Malformed),
        }
    }
}

/// What the block asks of a constructor it declares: that the `type`s
/// being declared stand in its fields only positively and in none of the
/// indices of its result, and that its fields fit the class its `type`
/// states.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Constructed(pub Member);

impl luminus_rules::Value for Constructed {
    fn id(self) -> ValueId {
        (self.0.index() as u64).id()
    }
    fn of(id: ValueId) -> Constructed {
        Constructed(Member::of_index(u64::of(id) as usize))
    }
}

impl Question for Constructed {
    type Answer = ();
    type Owner = Properties;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

/// A field of a constructor: the term of its type, its value read in
/// the context of the binders before it, and its mark.
#[derive(Clone, Copy, Debug)]
struct Field {
    term: luminus_terms::Term,
    type_: Value,
    /// The variable the field is read as in the binders after it.
    variable: Value,
    context: Context,
    mark: Option<Class>,
}

#[rule]
pub(crate) fn constructed<'w, 'b>(
    question: Constructed,
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    let member = question.0;
    let block = world.block;
    let malformed = move || world.member_fault(member, Wrong::Malformed);
    let (Some(Declaration::Constructor { type_, former, .. }), Some(written)) =
        (block.declaration(member), block.written(member))
    else {
        return Err(malformed());
    };
    let Some(Declaration::Former {
        type_: former_type,
        parameters,
        ..
    }) = block.declaration(former)
    else {
        return Err(malformed());
    };
    let clock = Clock {
        declared: member.index() as u32,
        position: written.declared,
    };
    let at = move |term| Asked {
        term,
        context: Context::EMPTY,
        expected: None,
        member,
        clock,
        standing: crate::world::Standing::Erased,
    };
    let reader = Reader {
        world,
        region: (),
        clock,
        refinements: Refinements::NONE,
        context: Context::EMPTY,
        depth: 0,
    };
    let refuse = move |term, wrong| world.fault(at(term), wrong);
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(fields_of(reader.in_run(region), type_))
    };
    let (budget, fields, parameters_bound, result) = {
        let (budget, read) = driven(Some(at(type_)), Budget::new(), step, world).await?;
        let (fields, result) = read.map_err(|wrong| refuse(type_, wrong))?;
        let bound = (parameters as usize).min(fields.len());
        let parameters_bound = Array::of(fields[..bound].iter().copied(), world);
        let fields = Array::of(fields[bound..].iter().copied(), world);
        (budget, fields, parameters_bound, result)
    };
    for at_field in indices(0..fields.len()) {
        let field = fields.read(world)[at_field];
        let positive = ask(world.property(
            Property::Positive,
            field.type_,
            field.context,
            world.whole_clock(),
        ))
        .await
        .map_err(|refusal| world.placed(at(field.term), refusal))?;
        if positive.0 == 0 {
            return Err(refuse(field.term, Wrong::NotPositive));
        }
    }
    // An index is compared and never held.
    let walk = Walk::new(
        world,
        super::PropertyAsked {
            property: Property::Positive,
            type_: result,
            context: fields
                .read(world)
                .last()
                .map_or(Context::EMPTY, |field| field.context),
            clock: world.whole_clock(),
            facts: crate::values::Values::NONE,
            standing: super::Standing::NONE,
            inside: None,
            matching: super::Matching::NONE,
        },
    );
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(indices_then_sort(
            walk.in_run(region),
            reader.in_run(region),
            (result, parameters),
            former_type,
        ))
    };
    let (budget, stated) = driven(Some(at(type_)), budget, step, world).await?;
    let stated = stated
        .map_err(|wrong| refuse(type_, wrong))?
        .map_err(|wrong| refuse(type_, wrong))?;
    // A proposition holds a proposition, a value its indices fix, or a
    // value of a parameter whose `Objective` another parameter is.
    if stated == Some(Class::Proposition) {
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin({
                fields_fixed(
                    walk.in_run(region),
                    (result, parameters),
                    (type_, fields, parameters_bound),
                )
            })
        };
        let held = {
            let (_, held) = driven(Some(at(type_)), budget, step, world).await?;
            Array::of(held.map_err(|(term, wrong)| refuse(term, wrong))?, world)
        };
        for at_field in indices(0..fields.len().min(held.len())) {
            let field = fields.read(world)[at_field];
            if held.read(world)[at_field] {
                continue;
            }
            let class = ask(world.property(
                Property::Class,
                field.type_,
                field.context,
                world.whole_clock(),
            ))
            .await
            .map_err(|refusal| world.placed(at(field.term), refusal))?;
            if !TypeClass::of_word(class.0).proposition {
                return Err(refuse(field.term, Wrong::NotHeldByProof));
            }
        }
    }
    // A `type` that states `free` holds nothing used once.
    if stated == Some(Class::Free) {
        for at_field in indices(0..fields.len()) {
            let field = fields.read(world)[at_field];
            let class = ask(world.property(
                Property::Class.of_part(field.mark),
                field.type_,
                field.context,
                world.whole_clock(),
            ))
            .await
            .map_err(|refusal| world.placed(at(field.term), refusal))?;
            let class = TypeClass::of_word(class.0).marked(field.mark);
            if class.used_once != Answer::No {
                return Err(refuse(field.term, Wrong::MarkDoesNotFit));
            }
        }
    }
    Ok(())
}

/// `Err(NotPositive)` where a `type` being declared stands in an index of
/// `result`, the result of a constructor of `parameters` parameters; else
/// the class the sort that ends `former_type`, the declared type of its
/// `type`, writes.
#[waits]
fn indices_then_sort<'w, 'b>(
    walk: Walk<'w, 'b>,
    reader: Reader<'w, 'b>,
    (result, parameters): (Value, u32),
    former_type: luminus_terms::Term,
) -> Result<Result<Option<Class>, Wrong>, Wrong> {
    let arguments = walk
        .indices(result, parameters)
        .await?
        .map(|arguments| Values::of(run, &arguments));
    if let Some(arguments) = arguments {
        for index in arguments {
            if walk.mentions_declared(index).await? {
                return Ok(Err(Wrong::NotPositive));
            }
        }
    }
    Ok(Ok(stated_sort(reader, former_type).await?))
}

/// Whether each of `fields`, of a constructor of a proof, is a value an
/// index of its result fixes, or of a parameter whose `Objective` another
/// of `parameters` is; a fault at the term of the field, or at `type_`.
#[waits]
fn fields_fixed<'w, 'b>(
    walk: Walk<'w, 'b>,
    (result, parameters): (Value, u32),
    (type_, fields, bound): (luminus_terms::Term, Array<Field>, Array<Field>),
) -> Result<Vec<bool>, (luminus_terms::Term, Wrong)> {
    let world = walk.world;
    let indices = match walk.indices(result, parameters).await {
        Ok(indices) => Values::of(run, &indices.unwrap_or_default()),
        Err(wrong) => return Err((type_, wrong)),
    };
    let bound = bound.read(world);
    let fields = fields.read(world);
    let held = Values::new(run);
    for at in 0..fields.len() {
        let field = fields[at];
        let fixed = walk
            .fixed_or_objective((field.variable, field.type_), indices, bound)
            .await
            .map_err(|wrong| (field.term, wrong))?;
        held.push(run, fixed);
    }
    Ok(held.read(&run).to_vec())
}

/// The binders of a constructor of the declared type `type_`, its
/// parameters and then its fields, each read under the binders before
/// it; and its result.
#[waits]
fn fields_of<'w, 'b>(
    reader: Reader<'w, 'b>,
    type_: luminus_terms::Term,
) -> Result<(Vec<Field>, Value), Wrong> {
    let world = reader.world;
    let value = reader
        .evaluate(Source::Work, Instance::OWN, Environment::EMPTY, type_)
        .await?;
    let Node::FunctionType { closure, .. } = world.store.node(value) else {
        return Ok((Vec::new(), value));
    };
    let Form::FunctionType { binders, .. } = world.block.form(type_) else {
        return Err(Wrong::Malformed);
    };
    let mut context = Context::EMPTY;
    let values = Values::new(run);
    let fields = Values::new(run);
    for index in 0..binders.len() {
        let binder = binders.get(index);
        let field_type = reader.binder_type_values(closure, values).await?;
        let variable = world.store.variable(world.depth(context));
        fields.push(
            run,
            Field {
                term: binder.type_,
                type_: field_type,
                variable,
                context,
                mark: binder.mark,
            },
        );
        values.push(run, variable);
        context = world.bind(context, field_type, None);
    }
    let result = reader.result_values(closure, values).await?;
    Ok((fields.read(&run).to_vec(), result))
}

/// The class the sort that ends the declared type of a `type` writes.
#[waits]
fn stated_sort<'w, 'b>(
    reader: Reader<'w, 'b>,
    type_: luminus_terms::Term,
) -> Result<Option<Class>, Wrong> {
    let world = reader.world;
    let mut sort = reader
        .evaluate(Source::Work, Instance::OWN, Environment::EMPTY, type_)
        .await?;
    let mut depth = 0;
    loop {
        sort = reader.weak_head(sort).await?;
        match world.store.node(sort) {
            Node::FunctionType { closure, .. } => {
                let count = reader.binders(closure) as u32;
                let variables = Values::new(run);
                for level in depth..depth + count {
                    variables.push(run, world.store.variable(level));
                }
                sort = reader.result_values(closure, variables).await?;
                depth += count;
            }
            Node::Sort { class, .. } => return Ok(class),
            _ => return Err(Wrong::Malformed),
        }
    }
}

impl Walk<'_, '_> {
    /// Whether a field of a proof is a value an index of the result fixes,
    /// as a variable or under constructors only, or a value of a parameter
    /// whose `Objective` another parameter is.
    #[waits]
    fn fixed_or_objective<'a>(
        self,
        (variable, type_): (Value, Value),
        indices: Values<Value>,
        parameters: &'a [Field],
    ) -> Result<bool, Wrong> {
        for at in 0..indices.len(run) {
            if self
                .under_constructors(indices.get(run, at), variable)
                .await?
            {
                return Ok(true);
            }
        }
        let type_ = self.reader.weak_head(type_).await?;
        if !parameters
            .iter()
            .any(|parameter| parameter.variable == type_)
        {
            return Ok(false);
        }
        for at in 0..parameters.len() {
            if let Some((Judgment::Objective, of)) =
                crate::propositions::judgment_goal(self.reader, parameters[at].type_).await?
                && self.reader.weak_head(of).await? == type_
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The indices of the result of a constructor: its arguments past
    /// the parameters.
    #[waits]
    fn indices(self, result: Value, parameters: u32) -> Result<Option<Vec<Value>>, Wrong> {
        let result = self.reader.weak_head(result).await?;
        Ok(match self.store().node(result) {
            Node::Rigid { arguments, .. } => Some(
                self.store()
                    .list(arguments)
                    .iter()
                    .skip(parameters as usize)
                    .copied()
                    .collect(),
            ),
            _ => None,
        })
    }
}
