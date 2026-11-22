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

use luminus_rules::{Array, Question, Refusal, ValueId, ask, indices, rule};
use luminus_structures::Handle;
use luminus_terms::Declaration;

use super::canonical::Visitor;
use super::class::TypeClass;
use super::{Properties, Property, PropertyAsked, Walk};
use crate::World;
use crate::values::{Global, Node, Value, Values};
use crate::waiting::RunFromPlain;
use crate::waiting::{Budget, Work, settled};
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
pub(crate) fn reads_proof<'b>(question: ReadsProof, world: &World<'b>) -> Result<(), Refusal> {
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
            facts: Values::NONE,
            standing: super::Standing::NONE,
            inside: None,
            matching: super::Matching::NONE,
        },
    );
    let step = move |work: &mut Work<'_>| walk.known_proposition(work, read.whole, read.context);
    let (budget, proof) = settled(Some(at), budget, step, world).await?;
    let proof = proof.map_err(|wrong| world.fault(at, wrong))?;
    if !proof {
        return Ok(());
    }
    if read.taken_apart {
        // The fields of its one constructor, where it has at most one.
        let step = move |work: &mut Work<'_>| walk.singleton_fields(work, read.whole);
        let fields = {
            let (_, fields) = settled(Some(at), budget, step, world).await?;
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

/// Whether a visit meets a member.
struct Names {
    member: Global,
    found: bool,
}

impl Visitor for Names {
    fn variable(&mut self, level: u32) -> Result<u32, Wrong> {
        Ok(level)
    }
    fn global(&mut self, global: Global) {
        self.found |= global == self.member;
    }
}

impl Walk<'_, '_> {
    /// The fields of the one constructor of a `type` of a proposition, at
    /// its arguments, or of a tuple type, each with its context and
    /// whether an index of the result fixes it: none where it has more
    /// than one constructor, or a field names the `type`. A `type` of no
    /// constructor has no field.
    fn singleton_fields(
        &self,
        work: &mut Work<'_>,
        type_: Value,
    ) -> Result<Option<Vec<Held>>, Wrong> {
        let store = self.store();
        let (global, instance, arguments) =
            match store.node(self.reader.weak_head(type_).driven(work)?) {
                Node::Rigid {
                    global,
                    instance,
                    arguments,
                } => (global, instance, arguments),
                // A tuple type is one constructor, whose fields no index fixes.
                Node::TupleType(closure) => {
                    let mut values = Vec::new();
                    let mut context = self.asked.context;
                    let mut fields = Vec::new();
                    for _ in 0..self.reader.binders(closure) {
                        let type_ = self
                            .reader
                            .binder_type_slice(closure, &values)
                            .driven(work)?;
                        fields.push(Held {
                            type_,
                            context,
                            fixed: false,
                        });
                        values.push(store.variable(self.world.depth(context)));
                        context = self.world.bind(context, type_, None);
                    }
                    return Ok(Some(fields));
                }
                _ => return Ok(None),
            };
        let Some(Declaration::Former { parameters, .. }) = self.reader.declaration(global) else {
            return Ok(None);
        };
        let constructors = self.constructors(global);
        let constructor = match constructors[..] {
            [] => return Ok(Some(Vec::new())),
            [constructor] => constructor,
            _ => return Ok(None),
        };
        let Some(closure) = self.constructor_closure(work, constructor, instance)? else {
            return Ok(Some(Vec::new()));
        };
        let arguments = store.list(arguments).to_vec();
        let mut values = arguments[..(parameters as usize).min(arguments.len())].to_vec();
        let mut context = self.asked.context;
        let mut fields = Vec::new();
        for _ in values.len()..self.reader.binders(closure) {
            let type_ = self
                .reader
                .binder_type_slice(closure, &values)
                .driven(work)?;
            let mut names = Names {
                member: global,
                found: false,
            };
            self.visit(work, type_, &mut names)?;
            if names.found {
                return Ok(None);
            }
            let variable = store.variable(self.world.depth(context));
            fields.push((type_, context, variable));
            values.push(variable);
            context = self.world.bind(context, type_, None);
        }
        let result = self.reader.result_slice(closure, &values).driven(work)?;
        let indices = match store.node(self.reader.weak_head(result).driven(work)?) {
            Node::Rigid { arguments, .. } => store
                .list(arguments)
                .iter()
                .skip(parameters as usize)
                .copied()
                .collect(),
            _ => Vec::new(),
        };
        let mut read = Vec::with_capacity(fields.len());
        for (type_, context, variable) in fields {
            let mut fixed = false;
            for index in &indices {
                fixed |= self.under_constructors(work, *index, variable)?;
            }
            read.push(Held {
                type_,
                context,
                fixed,
            });
        }
        Ok(Some(read))
    }

    /// Whether `value` is `variable`, or holds it under constructors only.
    pub(super) fn under_constructors(
        &self,
        work: &mut Work<'_>,
        value: Value,
        variable: Value,
    ) -> Result<bool, Wrong> {
        work.nested(|work| {
            work.step()?;
            let value = self.reader.weak_head(value).driven(work)?;
            if value == variable {
                return Ok(true);
            }
            let Some((global, _, arguments)) = self.reader.rigid_parts(value) else {
                return Ok(false);
            };
            if !matches!(
                self.reader.declaration(global),
                Some(Declaration::Constructor { .. })
            ) {
                return Ok(false);
            }
            for argument in arguments {
                if self.under_constructors(work, argument, variable)? {
                    return Ok(true);
                }
            }
            Ok(false)
        })
    }
}
