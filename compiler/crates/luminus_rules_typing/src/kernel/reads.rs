//! What typing reads of the parts of work alone: the type of a local,
//! the names of a telescope, the scope and the state of an entry, and
//! the shape of a value one level deep. Whoever holds the parts reads
//! them through a shared borrow (`TypingReads`): the check
//! (`luminus_rules`, `Check`), and the views of typing and of the
//! writer.
//!
//! Time: O(1) for each read but where it says; a read walks no more than
//! what it returns. Space: what it returns.

use crate::evaluate::State;
use crate::kernel::layer::Typing;
use crate::kernel::readback::shape::{
    EliminationShape, HeadShape, ListShape, LiteralShape, NeutralShape, mentioned,
};
use crate::value::{
    Elimination, Environment, Head, ListItems, Literal, LiteralNode, Local, Neutral, Value,
};
use luminus_rules_block_in_work::entries::{Entry, Leaned};
use luminus_rules_block_in_work::layer::ReadsWork;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::telescope::Telescope;
use luminus_terms::{BinderLevel, Depth, Unknown};

/// What typing reads of the parts of work alone, through a shared
/// borrow: of the check, or of a view that holds the parts. Each is written once, here. O(1) unless
/// said.
pub trait TypingReads<'s>: ReadsWork<'s> {
    /// The type of a variable of the check.
    #[must_use]
    fn local_type(&self, local: Local) -> Value {
        self.state().region()[local].type_()
    }

    /// The names of the binders of a telescope, given or not, in order.
    /// O(the binders).
    ///
    /// # Errors
    ///
    /// `Malformed` for a telescope of no function type.
    fn telescope_names(&self, telescope: &Telescope) -> Result<Vec<Option<String>>, Wrong> {
        let state = self.state();
        let closure = state.region()[telescope.closure()];
        (0..telescope.count() as usize)
            .map(|position| {
                let binder = state.binder(self.work(), closure, position)?;
                Ok(binder
                    .name
                    .map(|name| state.text(self.work(), closure, name).to_owned()))
            })
            .collect()
    }

    /// The environment of the scope of an open entry of a type.
    fn entry_environment(&self, unknown: Unknown) -> Option<Environment> {
        self.entries().environment(unknown)
    }

    /// How many values the scope of an entry of a type holds; none for
    /// an entry of no type.
    fn scope_depth(&self, unknown: Unknown) -> Option<Depth> {
        Some(
            self.state()
                .region()
                .depth(self.entry_environment(unknown)?),
        )
    }

    /// The local at a level of the scope of an entry of a type, where the
    /// value there is one. O(the frames walked).
    // tidy(as_it_stands): a variable in scope, the local its binder made
    fn scope_local(&self, unknown: Unknown, level: BinderLevel) -> Option<Local> {
        let environment = self.entry_environment(unknown)?;
        self.state()
            .region()
            .at_level(environment, level)?
            .as_it_stands()
            .local()
    }

    /// Whether the scope of `inner` is that of `outer` or goes on from
    /// it: the environment of `inner` holds the innermost value of that
    /// of `outer` at its level. False for an entry of no type. O(the
    /// frames walked).
    fn scope_within(&self, outer: Unknown, inner: Unknown) -> bool {
        let (Some(outer), Some(inner)) =
            (self.entry_environment(outer), self.entry_environment(inner))
        else {
            return false;
        };
        environment_within(self.state(), outer, inner)
    }

    /// Whether what a verdict leaned on makes the call a new value, where
    /// a member is an action where `acts` holds at its number, as the end
    /// of the block found them (`leaned_decided`).
    fn leaned_decided_as(&self, leaned: Leaned, acts: &[bool]) -> bool {
        self.entries()
            .leaned_decided(leaned, |member| Some(acts[member.index()]))
            .unwrap_or(false)
    }

    /// Whether an entry was given up: made in an attempt given up, or
    /// given up as no term holds it (`give_up_entry`). Nothing may give
    /// it a value, and no stage answers for it. O(1).
    fn entry_given_up(&self, unknown: Unknown) -> bool {
        matches!(self.entries().row(unknown), Entry::GivenUp)
    }

    /// Whether a local is the name of a join point (`join.rs`), which is
    /// never a value: it stands only as a callee, and inside its own
    /// function a call of it is the recursion of the body in work.
    #[must_use]
    fn is_join_point(&self, local: Local) -> bool {
        matches!(
            self.state().region()[local].origin(),
            crate::value::Origin::Join { .. }
        )
    }

    /// A number or a list, one level deep. O(the words of a number).
    #[must_use]
    fn literal(&self, literal: Literal) -> LiteralShape {
        let region = self.state().region();
        match region[literal] {
            LiteralNode::Natural { of, magnitude } => LiteralShape::Natural {
                of: Value::rigid(of),
                words: region.words(magnitude).to_vec(),
            },
            LiteralNode::Offset { of, by, rest } => LiteralShape::Offset {
                of: Value::rigid(of),
                by: region.words(by).to_vec(),
                rest,
            },
            LiteralNode::Word {
                of,
                negative,
                magnitude,
            } => LiteralShape::Word {
                of,
                negative,
                words: region.words(magnitude).to_vec(),
            },
            LiteralNode::List { of, items } => LiteralShape::List {
                of: Value::rigid(of),
                items: match items {
                    ListItems::Each(items) => ListShape::Each(items),
                    ListItems::Repeated { item, count } => ListShape::Repeated {
                        item,
                        count: region.words(count).to_vec(),
                    },
                },
            },
        }
    }

    #[must_use]
    fn neutral(&self, neutral: Neutral) -> NeutralShape<'s> {
        let node = self.state().region()[neutral];
        NeutralShape {
            head: match node.head() {
                Head::Local(local) => HeadShape::Local(local),
                Head::Unknown(flexible) => {
                    let flexible = self.state().region()[flexible];
                    let (unknown, environment) = (flexible.unknown(), flexible.environment());
                    HeadShape::Unknown {
                        unknown,
                        environment,
                    }
                }
                Head::Definition(mention) => {
                    HeadShape::Definition(mentioned(self.state(), mention))
                }
                Head::Cast(cast) => {
                    let cast = self.state().region()[cast];
                    HeadShape::Cast {
                        from: cast.from(),
                        to: cast.to(),
                        value: cast.value(),
                        proof: cast.proof(),
                        seen: cast.seen(),
                    }
                }
                Head::Member(rigid) => HeadShape::Member(Value::rigid(rigid)),
                Head::Join(sequence, cursor) => HeadShape::Join { sequence, cursor },
                Head::Decided(closure) => HeadShape::Decided(closure),
                Head::Unopened(closure) => HeadShape::Unopened(closure),
                Head::Ap(ap) => {
                    let ap = self.state().region()[ap];
                    HeadShape::Ap {
                        family: ap.family(),
                        left: ap.left(),
                        right: ap.right(),
                        proof: ap.proof(),
                    }
                }
            },
            of: node.of(),
            elimination: node.elimination().map(|elimination| match elimination {
                Elimination::Apply(arguments) => EliminationShape::Apply(arguments),
                Elimination::Case(closure, cursor) => EliminationShape::Case(closure, cursor),
                Elimination::Project(field) => EliminationShape::Project(field),
                Elimination::Address(type_, addressed) => {
                    EliminationShape::Address(type_, addressed)
                }
            }),
        }
    }
}

impl<'s> TypingReads<'s> for Typing<'_, 's> {}

/// The view reads what the count reads of the region.
impl<'s> luminus_rules_use_count::CountReads<'s> for Typing<'_, 's> {}

/// The view reads what conversion reads through a shared borrow.
impl<'s> luminus_rules_conversion::layer::ConversionReads<'s> for Typing<'_, 's> {
    fn conversion_kept(&self) -> &luminus_rules_conversion::kept::ConversionKept<'s> {
        self.conversion
    }
}

/// Whether `inner` holds every value of `outer`, which it holds where it
/// holds the innermost at its level. O(the frames walked).
pub(crate) fn environment_within(
    state: &State<'_>,
    outer: Environment,
    inner: Environment,
) -> bool {
    let region = state.region();
    let Some(innermost) = region.depth(outer).innermost() else {
        return true;
    };
    let value = region.at_level(outer, innermost);
    value.is_some() && region.at_level(inner, innermost) == value
}
