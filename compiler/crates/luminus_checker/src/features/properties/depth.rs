//! What a type reaches (`language/proofs.md`, Depth): the bounds of the
//! masks it reaches, which `depth` is the largest of, as the walk of its
//! parts reads them (`mod.rs`).
//!
//! - a sort, a function type that runs and a proposition reach nothing;
//!   an erased or tracked function type reaches what its binders and its
//!   result reach;
//! - a declared former reaches the level of the binder its
//!   `#[depth(binder)]` names, a `Natural` or the bound of a mask, and
//!   what its arguments of a sort that are not `unused` reach, but one of
//!   class `ghost` or `proposition`, whose values are facts and hold no
//!   token;
//! - a value that waits reaches `depth` of itself: it is a bound.
//!
//! The answer is the bounds in the order the walk meets them, each kept
//! as often as it is met, since decided arithmetic reads them as nested
//! maxima in that order. A part met again at its key adds nothing: it
//! reaches what the walk around it reaches, so the round of the engine
//! keeps its first answer (`OfType::join`). A bound that names a binder
//! inside the type, or a mask at `.Top`, is above every level the
//! arithmetic reads: the answer is then `Atom`, and `depth` of the type
//! stays an atom.
//!
//! Time: past the walk, one visit of each bound for each part that binds
//! a variable, and the bounds copied at each join.

use luminus_rules::Value as _;
use luminus_terms::{Class, Declaration, Kind, Known};

use luminus_rules::{FrozenArray, InRun, waits};

use super::canonical::Visitor;
use super::{Ending, Next, Parts, Property, Shape, Walk};
use crate::World;
use crate::values::{Global, Instance, Node, Value, Values as ValueList};
use crate::world::Wrong;

/// A bound a type reaches.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub(crate) enum Bound {
    /// A `Natural`: the level.
    Number(Value),
    /// A part nothing computes, which reaches `depth` of itself.
    Part(Value),
}

/// What a type reaches, as its answer reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Reach {
    /// The bounds, in order; none where it reaches no mask.
    Bounds(Vec<Bound>),
    /// A bound above every level the arithmetic reads.
    Atom,
}

/// The answer of a type that reaches nothing.
pub(super) const NOTHING: u64 = 0;
/// The answer of a type whose `depth` is an atom: above every handle.
const ATOM: u64 = 1 << 32;

impl World<'_> {
    /// The answer that says `reach`: a property's answer is a number, so
    /// bounds are the number of the word of their handle, which only
    /// `reach` reads back.
    pub(crate) fn reach_word(&self, reach: &Reach) -> u64 {
        match reach {
            Reach::Atom => ATOM,
            Reach::Bounds(bounds) if bounds.is_empty() => NOTHING,
            Reach::Bounds(bounds) => {
                u64::of(self.properties.bounds.intern(bounds.clone().into()).id())
            }
        }
    }

    /// What the answer `word` says.
    pub(crate) fn reach(&self, word: u64) -> Reach {
        if word == ATOM {
            return Reach::Atom;
        }
        match Option::of(word.id()) {
            Some(id) => Reach::Bounds(self.properties.bounds.get(id).to_vec()),
            None => Reach::Bounds(Vec::new()),
        }
    }

    /// The bounds of two parts, the first met first.
    pub(super) fn reach_join(&self, first: u64, second: u64) -> u64 {
        match (self.reach(first), self.reach(second)) {
            (Reach::Bounds(mut first), Reach::Bounds(second)) => {
                first.extend(second);
                self.reach_word(&Reach::Bounds(first))
            }
            _ => ATOM,
        }
    }
}

fn value_of(bound: Bound) -> Value {
    match bound {
        Bound::Number(value) | Bound::Part(value) => value,
    }
}

fn with_value(bound: Bound, value: Value) -> Bound {
    match bound {
        Bound::Number(_) => Bound::Number(value),
        Bound::Part(_) => Bound::Part(value),
    }
}

impl<'w> Walk<'w, '_> {
    /// What a type the walk reads without its parts reaches.
    #[waits]
    pub(super) fn depth_leaf(self, type_: Value, shape: Shape) -> Result<Next, Wrong> {
        match shape {
            Shape::Sort
            | Shape::Function {
                kind: Kind::Runs, ..
            } => Ok(Next::Answer(NOTHING)),
            Shape::Function { closure, .. } => {
                let mut next = Parts::new(self, &[NOTHING]);
                let mut values = FrozenArray::new();
                let mut context = self.asked.context;
                for _ in 0..self.reader.binders(closure) {
                    let binder = self.reader.binder_type(closure, values.read()).await?;
                    next = next.ask(self, self.part(Property::Depth, binder, context), 0, None);
                    values = values.push(self, self.store().variable(self.world.depth(context)));
                    context = self.world.bind(context, binder, None);
                }
                let result = self.reader.result(closure, values.read()).await?;
                next = next.ask(self, self.part(Property::Depth, result, context), 0, None);
                Ok(next.then(false, Ending::Nothing))
            }
            Shape::Declared {
                global,
                instance,
                arguments,
            } => {
                self.declared_reach((global, instance, arguments), type_)
                    .await
            }
            Shape::Ahead { .. } => Err(Wrong::NotAType),
            Shape::Waiting | Shape::Branches { .. } => {
                match self.waiting_sort(type_, self.asked.context).await? {
                    None => Err(Wrong::NotAType),
                    Some(Some(Class::Proposition)) => Ok(Next::Answer(NOTHING)),
                    Some(_) => Ok(Next::Answer(
                        self.world
                            .reach_word(&Reach::Bounds(vec![Bound::Part(type_)])),
                    )),
                }
            }
            Shape::Tuple(_) | Shape::Former { .. } | Shape::Standing(_) => Err(Wrong::Malformed),
        }
    }

    /// What a declared former reaches: the level of the binder its
    /// declaration names, then what the arguments the walk enters reach.
    #[waits]
    fn declared_reach(
        self,
        (global, instance, arguments): (Global, Instance, ValueList),
        type_: Value,
    ) -> Result<Next, Wrong> {
        let list = self.store().list(arguments);
        let mut bounds: Option<Bound> = None;
        if let Some((
            Declaration::External {
                depth: Some(position),
                ..
            },
            _,
        )) = self.reader.declaration(global).await?
        {
            let position = usize::from(position);
            let bound = *list.get(position).ok_or(Wrong::Malformed)?;
            let declared = self.reader.declared_type(global, instance).await?;
            let Node::FunctionType { closure, .. } = self
                .store()
                .node_as_it_stands(self.reader.weak_head(declared).await?.value())
            else {
                return Err(Wrong::Malformed);
            };
            let binder = self.reader.binder_type(closure, &list[..position]).await?;
            let binder = self.reader.weak_head(binder).await?.value();
            let natural = self
                .reader
                .applied(binder)
                .is_some_and(|(head, ..)| self.reader.known(head) == Some(Known::Natural));
            if natural {
                bounds = Some(Bound::Number(bound));
            } else {
                // The bound of a mask: `.Top`, of no field, or `.At(b)`.
                let bound = self.reader.weak_head(bound).await?.value();
                match self
                    .reader
                    .rigid_parts(bound)
                    .map(|(constructor, _, fields)| (constructor, self.reader.freeze(&fields)))
                {
                    Some((constructor, fields)) => {
                        let Some((Declaration::Constructor { number, .. }, _)) =
                            self.reader.declaration(constructor).await?
                        else {
                            return Err(Wrong::Malformed);
                        };
                        match (number, fields) {
                            (0, []) => return Ok(Next::Answer(ATOM)),
                            (1, [level]) => bounds = Some(Bound::Number(*level)),
                            _ => return Err(Wrong::Malformed),
                        }
                    }
                    None => bounds = Some(Bound::Part(type_)),
                }
            }
        }
        let start = self
            .world
            .reach_word(&Reach::Bounds(bounds.into_iter().collect()));
        let class = self.stated_class(global, instance, arguments).await?;
        let enters = !matches!(class, Some(Class::Ghost | Class::Proposition));
        let sorts = match enters {
            true => self
                .reader
                .freeze(&self.sort_binders(global, instance, list).await?),
            false => &[],
        };
        let mut next = Parts::new(self, &[start]);
        if enters {
            let Some((Declaration::External { polarities, .. }, _)) =
                self.reader.declaration(global).await?
            else {
                return Err(Wrong::Malformed);
            };
            for (position, argument) in list.iter().enumerate() {
                let of_a_sort = sorts.get(position).copied().unwrap_or(false);
                if of_a_sort && polarities.of(position as u32) != luminus_terms::Polarity::Unused {
                    next = next.ask(
                        self,
                        self.part(Property::Depth, *argument, self.asked.context),
                        0,
                        None,
                    );
                }
            }
        }
        Ok(next.then(false, Ending::Nothing))
    }

    /// The answer of this question, `Atom` where a bound names a variable
    /// it bound itself: one past its context.
    #[waits]
    pub(super) fn reach_inside(self, answer: u64) -> Result<u64, Wrong> {
        let bounds = match self.world.reach(answer) {
            Reach::Bounds(bounds) => self.freeze(&bounds),
            Reach::Atom => return Ok(answer),
        };
        let mut above = Visitor::Above {
            level: self.depth(),
            found: false,
        };
        for &bound in bounds {
            above = self.visit(value_of(bound), above).await?.1;
            if above.found() {
                return Ok(ATOM);
            }
        }
        Ok(answer)
    }

    /// The answer of a `type` asked at its key, read again where it was
    /// asked: each variable of the key at the level `renaming` renamed it
    /// from.
    #[waits]
    pub(super) fn reach_back(self, answer: u64, renaming: &'w [(u32, u32)]) -> Result<u64, Wrong> {
        let bounds = match self.world.reach(answer) {
            Reach::Bounds(bounds) => self.freeze(&bounds),
            Reach::Atom => return Ok(answer),
        };
        let back_visitor = Visitor::Back(renaming);
        let mut back = FrozenArray::new();
        for &bound in bounds {
            let (value, _) = self.visit(value_of(bound), back_visitor).await?;
            back = back.push(self, with_value(bound, value));
        }
        Ok(self.world.reach_word(&Reach::Bounds(back.to_vec())))
    }
}
