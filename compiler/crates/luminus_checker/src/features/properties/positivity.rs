//! Where the `type`s being declared may stand in a field
//! (`language/syntax.md`, Inductive types, Positivity), as the walk of
//! the field's type reads it (`mod.rs`); what the block asks at its end of
//! each constructor that stood (`Positive`), and what it asks of each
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
use luminus_rules::{
    Array, FrozenArray, InRun, Question, Refusal, ValueId, ask, indices, rule, waits,
};
use luminus_structures::Handle;
use luminus_terms::{Class, Declaration, Form, Judgment, Member, Polarity};

use super::class::{Answer, TypeClass};
use super::{Next, Parts, Properties, Property, Shape, Walk};
use crate::World;
use crate::evaluate::Reader;
use crate::features::block::Declaring;
use crate::values::{Environment, Instance, Node, Refinements, Source, Value};
use crate::waiting::{Budget, driven};
use crate::world::{Asked, Clock, Context, Wrong};

impl<'w> Walk<'w, '_> {
    /// Positivity at a type the walk reads without its parts.
    #[waits]
    pub(super) fn positive_leaf(self, type_: Value, shape: Shape) -> Result<Next, Wrong> {
        match shape {
            Shape::Sort => Ok(Next::Answer(1)),
            Shape::Function { closure, .. } => {
                let mut values = FrozenArray::new();
                let mut context = self.asked.context;
                for _ in 0..self.reader.binders(closure) {
                    let binder = self.reader.binder_type(closure, values.read()).await?;
                    if self.mentions_declared(binder).await? {
                        return Ok(Next::Answer(0));
                    }
                    values = values.push(self, self.store().variable(self.world.depth(context)));
                    context = self.world.bind(context, binder, None);
                }
                let result = self.reader.result(closure, values.read()).await?;
                let next = Parts::new(self, &[1]).ask(
                    self,
                    self.part(Property::Positive, result, context),
                    0,
                    None,
                );
                Ok(next.then(false, super::Ending::Nothing))
            }
            Shape::Declared {
                global,
                instance,
                arguments,
            } => {
                let polarities = self.freeze(&self.polarities(global, instance, arguments).await?);
                let mut next = Parts::new(self, &[1]);
                for &(argument, polarity) in polarities {
                    match polarity {
                        Polarity::Contained => {
                            next = next.ask(
                                self,
                                self.part(Property::Positive, argument, self.asked.context),
                                0,
                                None,
                            )
                        }
                        Polarity::Unused => {}
                        Polarity::Positive | Polarity::Negative | Polarity::Mixed => {
                            if self.mentions_declared(argument).await? {
                                return Ok(Next::Answer(0));
                            }
                        }
                    }
                }
                Ok(next.then(false, super::Ending::Nothing))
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

/// What the block asks of a constructor it declares: that its fields fit
/// the class its `type` states: the declaration `Declare` checks.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Constructed(pub(crate) Handle<Declaring>);

impl luminus_rules::Value for Constructed {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Constructed {
        Constructed(Handle::of(id))
    }
}

impl Question for Constructed {
    type Answer = ();
    type Owner = Properties;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

/// What the block asks at its end of a member that stood, where it is a
/// constructor: that the
/// `type`s being declared stand in its fields only positively and in none
/// of the indices of its result. The types being declared are read where
/// the block is whole, a definition through its body, so it is asked once
/// every definition of the block is told: in a constructor's declaration
/// it would read a body of its own cycle before the body is written.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Positive(pub(crate) Member);

impl luminus_rules::Value for Positive {
    fn id(self) -> ValueId {
        (self.0.index() as u32).id()
    }
    fn of(id: ValueId) -> Positive {
        Positive(Member::of_index(u32::of(id) as usize))
    }
}

impl Question for Positive {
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

/// A constructor read: its declared type, where it is read, the declared
/// type of its `type` and the count of its parameters; its parameters,
/// its fields and its result, each read under the binders before it.
#[derive(Clone, Copy, Debug)]
struct ConstructorRead {
    type_: luminus_terms::Term,
    source: Source,
    clock: Clock,
    former: (Source, luminus_terms::Term),
    parameters: u32,
    bound: Array<Field>,
    fields: Array<Field>,
    result: Value,
    budget: Budget,
}

impl ConstructorRead {
    /// The question of `term`, a term of the constructor `member`.
    fn at(&self, member: Member, term: luminus_terms::Term) -> Asked {
        Asked {
            term,
            source: self.source,
            context: Context::EMPTY,
            expected: None,
            member,
            clock: self.clock,
            standing: crate::world::Standing::Erased,
            body: None,
        }
    }

    fn reader<'w, 'b>(&self, world: &'w World<'b>) -> Reader<'w, 'b, ()> {
        Reader {
            world,
            region: (),
            clock: self.clock,
            refinements: Refinements::NONE,
            context: Context::EMPTY,
            depth: 0,
        }
    }
}

/// The constructor `member`, of `declaration` in `source`, read.
#[rule]
fn constructor_read<'w, 'b>(
    member: Member,
    (declaration, source): (Declaration, Source),
    world: &'w World<'b>,
) -> Result<ConstructorRead, Refusal> {
    let block = world.block;
    let malformed = move || world.member_fault(member, Wrong::Malformed);
    let (Declaration::Constructor { type_, former, .. }, Some(written)) =
        (declaration, block.written(member))
    else {
        return Err(malformed());
    };
    let Some((
        Declaration::Former {
            type_: former_type,
            parameters,
            ..
        },
        former_source,
    )) = crate::member_facts::whole_declaration_of(
        crate::values::Global {
            source: crate::values::Source::Work,
            member: former,
        },
        crate::member_facts::MemberFact::Signature,
        world,
    )
    .await?
    .map_err(|wrong| world.member_fault(member, wrong))?
    else {
        return Err(malformed());
    };
    let clock = Clock {
        declared: member.index() as u32,
        position: written.declared,
    };
    let mut read = ConstructorRead {
        type_,
        source,
        clock,
        former: (former_source, former_type),
        parameters,
        bound: Array::new(),
        fields: Array::new(),
        result: world.store.variable(0),
        budget: Budget::new(),
    };
    let reader = read.reader(world);
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(fields_of(reader.in_run(region), (source, type_)))
    };
    let (budget, fields_read) =
        driven(Some(read.at(member, type_)), Budget::new(), step, world).await?;
    let (fields, result) =
        fields_read.map_err(|wrong| world.fault(read.at(member, type_), wrong))?;
    let bound = (parameters as usize).min(fields.len());
    read.bound = Array::of(fields[..bound].iter().copied(), world);
    read.fields = Array::of(fields[bound..].iter().copied(), world);
    read.result = result;
    read.budget = budget;
    Ok(read)
}

/// The walk of `property` from the result of the constructor `read`.
fn result_walk<'w, 'b>(read: &ConstructorRead, world: &'w World<'b>) -> Walk<'w, 'b, ()> {
    Walk::new(
        world,
        super::PropertyAsked {
            property: Property::Positive,
            type_: read.result,
            context: read
                .fields
                .read(world)
                .last()
                .map_or(Context::EMPTY, |field| field.context),
            clock: world.whole_clock(),
            facts: crate::values::Values::NONE,
            standing: super::Standing::NONE,
            inside: None,
            matching: super::Matching::NONE,
        },
    )
}

#[rule]
pub(crate) fn constructed<'w, 'b>(
    question: Constructed,
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    let (member, declaration, source) = *world.declarings.get(question.0);
    let read = constructor_read(member, (declaration, source), world).await?;
    let (type_, fields, parameters) = (read.type_, read.fields, read.parameters);
    let refuse = move |term, wrong| world.fault(read.at(member, term), wrong);
    let reader = read.reader(world);
    let former = read.former;
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(stated_sort(reader.in_run(region), former))
    };
    let (budget, stated) = driven(Some(read.at(member, type_)), read.budget, step, world).await?;
    let stated = stated.map_err(|wrong| refuse(type_, wrong))?;
    let walk = result_walk(&read, world);
    // A proposition holds a proposition, a value its indices fix, or a
    // value of a parameter whose `Objective` another parameter is.
    if stated == Some(Class::Proposition) {
        let (result, bound) = (read.result, read.bound);
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin({
                fields_fixed(
                    walk.in_run(region),
                    (result, parameters),
                    (type_, fields, bound),
                )
            })
        };
        let held = {
            let (_, held) = driven(Some(read.at(member, type_)), budget, step, world).await?;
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
            .map_err(|refusal| world.placed(read.at(member, field.term), refusal))?;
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
            .map_err(|refusal| world.placed(read.at(member, field.term), refusal))?;
            let class = TypeClass::of_word(class.0).marked(field.mark);
            if class.used_once != Answer::No {
                return Err(refuse(field.term, Wrong::MarkDoesNotFit));
            }
        }
    }
    Ok(())
}

#[rule]
pub(crate) fn positive<'w, 'b>(question: Positive, world: &'w World<'b>) -> Result<(), Refusal> {
    let member = question.0;
    let global = crate::values::Global {
        source: crate::values::Source::Work,
        member,
    };
    let Some((declaration, source)) = crate::member_facts::whole_declaration_of(
        global,
        crate::member_facts::MemberFact::Body,
        world,
    )
    .await?
    .map_err(|wrong| world.member_fault(member, wrong))?
    else {
        return Err(world.member_fault(member, Wrong::Malformed));
    };
    if !matches!(declaration, Declaration::Constructor { .. }) {
        return Ok(());
    }
    let read = constructor_read(member, (declaration, source), world).await?;
    let fields = read.fields;
    let refuse = move |term, wrong| world.fault(read.at(member, term), wrong);
    for at_field in indices(0..fields.len()) {
        let field = fields.read(world)[at_field];
        let positive = ask(world.property(
            Property::Positive,
            field.type_,
            field.context,
            world.whole_clock(),
        ))
        .await
        .map_err(|refusal| world.placed(read.at(member, field.term), refusal))?;
        if positive.0 == 0 {
            let field_index = Some(at_field as u32);
            return Err(refuse(
                field.term,
                Wrong::NotPositive { field: field_index },
            ));
        }
    }
    // An index is compared and never held.
    let walk = result_walk(&read, world);
    let (result, parameters, type_) = (read.result, read.parameters, read.type_);
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(names_an_index(walk.in_run(region), (result, parameters)))
    };
    let (_, named) = driven(Some(read.at(member, type_)), read.budget, step, world).await?;
    match named.map_err(|wrong| refuse(type_, wrong))? {
        true => Err(refuse(type_, Wrong::NotPositive { field: None })),
        false => Ok(()),
    }
}

/// Whether a `type` being declared stands in an index of `result`, the
/// result of a constructor of `parameters` parameters.
#[waits]
fn names_an_index<'w, 'b>(
    walk: Walk<'w, 'b>,
    (result, parameters): (Value, u32),
) -> Result<bool, Wrong> {
    if let Some(arguments) = walk.indices(result, parameters).await? {
        for &index in arguments {
            if walk.mentions_declared(index).await? {
                return Ok(true);
            }
        }
    }
    Ok(false)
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
        Ok(indices) => indices.unwrap_or_default(),
        Err(wrong) => return Err((type_, wrong)),
    };
    let bound = bound.read(world);
    let fields = fields.read(world);
    let mut held = FrozenArray::new();
    for at in 0..fields.len() {
        let field = fields[at];
        let fixed = walk
            .fixed_or_objective((field.variable, field.type_), indices, bound)
            .await
            .map_err(|wrong| (field.term, wrong))?;
        held = held.push(walk, fixed);
    }
    Ok(held.to_vec())
}

/// The binders of a constructor of the declared type `type_`, its
/// parameters and then its fields, each read under the binders before
/// it; and its result.
#[waits]
fn fields_of<'w, 'b>(
    reader: Reader<'w, 'b>,
    (source, type_): (Source, luminus_terms::Term),
) -> Result<(Vec<Field>, Value), Wrong> {
    let world = reader.world;
    let value = reader
        .evaluate(source, Instance::OWN, Environment::EMPTY, type_)
        .await?;
    let Node::FunctionType { closure, .. } = world.store.node(value) else {
        return Ok((Vec::new(), value));
    };
    let Form::FunctionType { binders, .. } = world.source(source).form(type_) else {
        return Err(Wrong::Malformed);
    };
    let mut context = Context::EMPTY;
    let mut values = FrozenArray::new();
    let mut fields = FrozenArray::new();
    for index in 0..binders.len() {
        let binder = binders.get(index);
        let field_type = reader.binder_type(closure, values.read()).await?;
        let variable = world.store.variable(world.depth(context));
        fields = fields.push(
            reader,
            Field {
                term: binder.type_,
                type_: field_type,
                variable,
                context,
                mark: binder.mark,
            },
        );
        values = values.push(reader, variable);
        context = world.bind(context, field_type, None);
    }
    let result = reader.result(closure, values.read()).await?;
    Ok((fields.to_vec(), result))
}

/// The class the sort that ends the declared type of a `type` writes.
#[waits]
fn stated_sort<'w, 'b>(
    reader: Reader<'w, 'b>,
    (source, type_): (Source, luminus_terms::Term),
) -> Result<Option<Class>, Wrong> {
    let world = reader.world;
    let mut sort = reader
        .evaluate(source, Instance::OWN, Environment::EMPTY, type_)
        .await?;
    let mut depth = 0;
    loop {
        sort = reader.weak_head(sort).await?;
        match world.store.node(sort) {
            Node::FunctionType { closure, .. } => {
                let count = reader.binders(closure) as u32;
                let variables = reader
                    .freeze_each((depth..depth + count).map(|level| world.store.variable(level)));
                sort = reader.result(closure, variables).await?;
                depth += count;
            }
            Node::Sort { class, .. } => return Ok(class),
            _ => return Err(Wrong::Malformed),
        }
    }
}

impl<'w> Walk<'w, '_> {
    /// Whether a field of a proof is a value an index of the result fixes,
    /// as a variable or under constructors only, or a value of a parameter
    /// whose `Objective` another parameter is.
    #[waits]
    fn fixed_or_objective<'a>(
        self,
        (variable, type_): (Value, Value),
        indices: &'w [Value],
        parameters: &'a [Field],
    ) -> Result<bool, Wrong> {
        for &index in indices {
            if self.under_constructors(index, variable).await? {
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
    fn indices(self, result: Value, parameters: u32) -> Result<Option<&'w [Value]>, Wrong> {
        let result = self.reader.weak_head(result).await?;
        Ok(match self.store().node(result) {
            Node::Rigid { arguments, .. } => {
                let arguments = self.store().list(arguments);
                Some(&arguments[(parameters as usize).min(arguments.len())..])
            }
            _ => None,
        })
    }
}
