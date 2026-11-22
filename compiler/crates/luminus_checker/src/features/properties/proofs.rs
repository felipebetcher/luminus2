//! What may be read out of a proof (`language/theory.md`, rule 4 of
//! Rules): which constructor proved a proposition is no data, since two
//! proofs of one proposition are one value.
//!
//! - A `match` on a proof gives data only where the proposition has at
//!   most one constructor, whose fields are propositions or values the
//!   indices of its result fix, none naming the proposition: the
//!   criterion of Gilbert, Cockx, Sozeau and Tabareau, "Definitional
//!   proof-irrelevance without K", POPL 2019, section 2.4, less a field
//!   that names the type, which makes `Acc` loop there (section 2.3).
//!   Anywhere else its type is a proposition.
//! - A field of a proof is read only where its type is a proposition.
//!
//! Data taken out of a proof is LUS2045.
//!
//! Time: the class of the proof's type, and of each field of its one
//! constructor where it has one, past the class of what is read.

use luminus_rules::Root;
use luminus_rules::{Array, Owned, Question, Refusal, ValueId, Values, ask, indices, rule, waits};
use luminus_structures::Handle;
use luminus_terms::Declaration;

use super::canonical::Visitor;
use super::class::TypeClass;
use super::{Properties, Property, PropertyAsked, Walk};
use crate::World;
use crate::values::{Node, Value, Values as ValueList};
use crate::waiting::{Budget, driven};
use crate::world::{Asked, Context, Wrong};

/// What a term reads out of a value: of the type `whole` read in
/// `context`, a value of the type `read` read in `read_context`. A
/// `match` reads by its motive, and takes the value apart.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Reading {
    pub(crate) whole: Value,
    pub(crate) context: Context,
    pub(crate) read: Value,
    pub(crate) read_context: Context,
    pub(crate) taken_apart: bool,
}

/// What a term reads out of a value, and the term.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct ProofRead {
    at: Handle<Asked>,
    reading: Reading,
}

/// That a term reads out of a proof only what rule 4 allows.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ReadsProof(pub(crate) Handle<ProofRead>);

impl luminus_rules::Value for ReadsProof {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> ReadsProof {
        ReadsProof(Handle::of(id))
    }
}

impl Question for ReadsProof {
    type Answer = ();
    type Owner = Properties;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

impl World<'_> {
    /// That `at`, which reads a value of the type `read` out of a value
    /// of the type `whole`, reads out of a proof only what rule 4 allows.
    pub(crate) fn reads_proof(&self, at: Asked, reading: Reading) -> ReadsProof {
        ReadsProof(self.properties.proofs.intern(ProofRead {
            at: self.asked.intern(at),
            reading,
        }))
    }
}

/// The class of a type read in a context.
fn class_of(
    world: &World<'_>,
    type_: Value,
    context: Context,
    clock: crate::world::Clock,
) -> super::OfType {
    world.property(Property::Class, type_, context, clock)
}

#[rule]
pub(crate) fn reads_proof<'w, 'b>(
    question: ReadsProof,
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    let ProofRead { at, reading: read } = *world.properties.proofs.get(question.0);
    let at = world.asked(at);
    let place = move |refusal| world.placed(at, refusal);
    let budget = Budget::new();
    // A value read apart is a proof where its type is a proposition at
    // its head: a `type` or a declared former by the class it states.
    let walk = Walk::new(
        world,
        PropertyAsked {
            property: Property::Class,
            type_: read.whole,
            context: read.context,
            clock: at.clock,
            facts: ValueList::NONE,
            standing: super::Standing::NONE,
            inside: None,
            matching: super::Matching::NONE,
        },
    );
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(
            walk.in_run(region)
                .known_proposition(read.whole, read.context),
        )
    };
    let (budget, proof) = driven(Some(at), budget, step, world).await?;
    let proof = proof.map_err(|wrong| world.fault(at, wrong))?;
    if !proof {
        return Ok(());
    }
    if read.taken_apart {
        // The fields of its one constructor, where it has at most one.
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(walk.in_run(region).singleton_fields(read.whole))
        };
        let fields = {
            let (_, fields) = driven(Some(at), budget, step, world).await?;
            let fields = fields.map_err(|wrong| world.fault(at, wrong))?;
            fields.map(|fields| Array::of(fields, world))
        };
        if let Some(fields) = fields {
            let mut stands = true;
            for at_field in indices(0..fields.len()) {
                let field = fields.read(world)[at_field];
                if field.fixed {
                    continue;
                }
                let class = ask(class_of(world, field.type_, field.context, at.clock))
                    .await
                    .map_err(place)?;
                stands &= TypeClass::of_word(class.0).proposition;
            }
            if stands {
                return Ok(());
            }
        }
    }
    let read_class = ask(class_of(world, read.read, read.read_context, at.clock))
        .await
        .map_err(place)?;
    if TypeClass::of_word(read_class.0).proposition {
        Ok(())
    } else {
        Err(world.fault(at, Wrong::DataOutOfProof))
    }
}

/// A field of the one constructor of a proposition: its type, the
/// context it is read in, and whether an index of the result fixes it.
#[derive(Clone, Copy, Debug)]
struct Held {
    type_: Value,
    context: Context,
    fixed: bool,
}

impl Walk<'_, '_> {
    /// The fields of the one constructor of a `type` of a proposition, at
    /// its arguments, or of a tuple type, each with its context and
    /// whether an index of the result fixes it: none where it has more
    /// than one constructor, or a field names the `type`. A `type` of no
    /// constructor has no field.
    #[waits]
    fn singleton_fields(self, type_: Value) -> Result<Option<Vec<Held>>, Wrong> {
        let store = self.store();
        let (global, instance, arguments) = match store.node(self.reader.weak_head(type_).await?) {
            Node::Rigid {
                global,
                instance,
                arguments,
            } => (global, instance, arguments),
            // A tuple type is one constructor, whose fields no index fixes.
            Node::TupleType(closure) => {
                let values = Values::new(run);
                let mut context = self.asked.context;
                let fields = Values::new(run);
                for _ in 0..self.reader.binders(closure) {
                    let type_ = self.reader.binder_type_values(closure, values).await?;
                    fields.push(
                        run,
                        Held {
                            type_,
                            context,
                            fixed: false,
                        },
                    );
                    values.push(run, store.variable(self.world.depth(context)));
                    context = self.world.bind(context, type_, None);
                }
                return Ok(Some(fields.read(&run).to_vec()));
            }
            _ => return Ok(None),
        };
        let Some(Declaration::Former { parameters, .. }) = self.reader.declaration(global) else {
            return Ok(None);
        };
        let constructor = match self.constructors(global)[..] {
            [] => return Ok(Some(Vec::new())),
            [constructor] => constructor,
            _ => return Ok(None),
        };
        let Some(closure) = self.constructor_closure(constructor, instance).await? else {
            return Ok(Some(Vec::new()));
        };
        let arguments = store.list(arguments);
        let values = Values::of(
            run,
            &arguments[..(parameters as usize).min(arguments.len())],
        );
        let mut context = self.asked.context;
        let fields = Values::new(run);
        for _ in values.len(run)..self.reader.binders(closure) {
            let type_ = self.reader.binder_type_values(closure, values).await?;
            let names = Owned::new(
                run,
                Visitor::Names {
                    member: global,
                    found: false,
                },
            );
            self.visit(type_, names).await?;
            if names.with(run, |names| names.found()) {
                return Ok(None);
            }
            let variable = store.variable(self.world.depth(context));
            fields.push(run, (type_, context, variable));
            values.push(run, variable);
            context = self.world.bind(context, type_, None);
        }
        let result = self.reader.result_values(closure, values).await?;
        let indices = match store.node(self.reader.weak_head(result).await?) {
            Node::Rigid { arguments, .. } => Values::of(
                run,
                &store.list(arguments)[(parameters as usize).min(store.list(arguments).len())..],
            ),
            _ => Values::new(run),
        };
        let read = Values::new(run);
        for (type_, context, variable) in fields {
            let mut fixed = false;
            for index in indices {
                fixed |= self.under_constructors(index, variable).await?;
            }
            read.push(
                run,
                Held {
                    type_,
                    context,
                    fixed,
                },
            );
        }
        Ok(Some(read.read(&run).to_vec()))
    }

    /// Whether `value` is `variable`, or holds it under constructors only.
    #[waits]
    pub(super) fn under_constructors(self, value: Value, variable: Value) -> Result<bool, Wrong> {
        let value = self.reader.weak_head(value).await?;
        if value == variable {
            return Ok(true);
        }
        let Some((global, arguments)) = self
            .reader
            .rigid_parts(value)
            .map(|(global, _, arguments)| (global, Values::of(run, &arguments)))
        else {
            return Ok(false);
        };
        if !matches!(
            self.reader.declaration(global),
            Some(Declaration::Constructor { .. })
        ) {
            return Ok(false);
        }
        for argument in arguments {
            if self.under_constructors(argument, variable).await? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
