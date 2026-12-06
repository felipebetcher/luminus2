//! Two neutrals of one head compared along their spines, from the head
//! outward, each level a rest on the stack of the machine that waits for
//! the levels below it. A comparison that goes on past a pair apart goes
//! on along a spine only where what is before is of one shape.
//!
//! Time: one elimination for each level of the two spines, and the
//! comparison of what each level eliminates by.

use crate::comparison::arguments::ArgumentsThen;
use crate::comparison::machine::Answer;
use crate::comparison::machine::Cursor;
use crate::comparison::machine::Mode;
use crate::comparison::machine::Rest;
use crate::comparison::machine::Step;
use crate::comparison::matches::CastsRest;
use crate::comparison::undecided::Conversion;
use crate::comparison::undecided::Difference;
use crate::layer::Converting;
use crate::value::{Addressed, Elimination, Head, Neutral, Value};
use luminus_work::for_rules::WorkForRules;
use luminus_work::run::Wrong;

/// Where a level of two spines stands.
#[derive(Clone, Copy)]
pub(super) enum SpineAt<A> {
    /// What the two eliminate is compared as two values.
    Value,
    /// The two heads are compared.
    Heads,
    /// The level below is compared, and says once it is done whether
    /// it was of one shape.
    Below(Option<bool>),
    /// The eliminations of this level are compared, after what is below.
    Last { before: Conversion<A>, shaped: bool },
}

pub(super) struct SpineRest<A> {
    pub(super) left: crate::value::NeutralNode,
    pub(super) right: crate::value::NeutralNode,
    pub(super) mode: Mode,
    pub(super) at: SpineAt<A>,
}

impl<'s> Converting<'s> {
    /// What eliminates two neutrals of one head, from the head outward,
    /// each level a rest that waits for the levels below it. A
    /// comparison that goes on past a pair apart goes on along a spine
    /// only where what is before is of one shape: of one head, with as
    /// many eliminations, each of one kind, a field or an address of one
    /// field, a call on as many arguments. Two spines of two shapes hold
    /// no pair beside their difference: their parts stand at no one
    /// place.
    pub(super) fn spines_begin<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut left: Neutral,
        mut right: Neutral,
        mode: Mode,
    ) -> Answer<Step<A>> {
        loop {
            if left == right {
                return Ok(Self::spine_answers(rests, Conversion::Equal, true));
            }
            let (left_node, right_node) =
                (self.state().region()[left], self.state().region()[right]);
            let rest = |at| {
                Rest::Spine(SpineRest {
                    left: left_node,
                    right: right_node,
                    mode,
                    at,
                })
            };
            // What two cases wait on is compared as two values, so two
            // proofs are one whatever their heads; any other elimination is
            // of one head, compared from the head outward.
            if left_node
                .elimination()
                .and_then(Elimination::case)
                .is_some()
                && right_node
                    .elimination()
                    .and_then(Elimination::case)
                    .is_some()
            {
                let (one, other) = (
                    left_node.eliminated().ok_or(Wrong::malformed())?,
                    right_node.eliminated().ok_or(Wrong::malformed())?,
                );
                rests.push(rest(SpineAt::Value));
                return Ok(Step::Ask {
                    left: one,
                    right: other,
                    mode,
                    fit: false,
                });
            }
            match (left_node.of(), right_node.of()) {
                // Two heads: one variable or one definition, as whoever
                // asks has seen, or two casts, compared by their parts.
                (None, None) => {
                    return match (left_node.head(), right_node.head()) {
                        (Head::Member(one), Head::Member(other)) if one != other => {
                            rests.push(rest(SpineAt::Heads));
                            Ok(Step::Ask {
                                left: Value::Rigid(one),
                                right: Value::Rigid(other),
                                mode,
                                fit: false,
                            })
                        }
                        (Head::Join(one, at), Head::Join(other, there)) if one != other => {
                            let node = self.state().region()[one];
                            if at != there
                                || !self.state().same_term(node, self.state().region()[other])
                            {
                                let heads = self.different();
                                self.spine_level(rests, left_node, right_node, mode, heads, false)
                            } else {
                                let before = self.state().names_before(self.work(), node, at)?;
                                rests.push(rest(SpineAt::Heads));
                                let (left, right) =
                                    (self.state().region()[one], self.state().region()[other]);
                                self.reads_begin(rests, (left, right), before, None, mode)
                            }
                        }
                        (Head::Unknown(one), Head::Unknown(other))
                            if one != other && !self.one_reading(one, other) =>
                        {
                            let heads = self.different();
                            self.spine_level(rests, left_node, right_node, mode, heads, false)
                        }
                        (Head::Cast(one), Head::Cast(other)) if one != other => {
                            rests.push(rest(SpineAt::Heads));
                            let casts = CastsRest {
                                pairs: self.cast_parts(one, other),
                                cursor: Cursor::new(3),
                                mode,
                                answer: Conversion::Equal,
                            };
                            self.casts_next(rests, casts)
                        }
                        _ => self.spine_level(
                            rests,
                            left_node,
                            right_node,
                            mode,
                            Conversion::Equal,
                            true,
                        ),
                    };
                }
                (Some(left_of), Some(right_of)) => {
                    // A level walked is a step, as a turn is: no walk of a
                    // spine repeated at each level escapes the bound.
                    self.state_mut().step()?;
                    rests.push(rest(SpineAt::Below(None)));
                    self.holds(rests)?;
                    (left, right) = (left_of, right_of);
                }
                _ => {
                    let different = self.different();
                    return self.spine_level(rests, left_node, right_node, mode, different, false);
                }
            }
        }
    }

    /// A level of two spines once what is below it is compared: `before`
    /// is its answer, and `below` says it was of one shape.
    pub(super) fn spine_level<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: crate::value::NeutralNode,
        right: crate::value::NeutralNode,
        mode: Mode,
        before: Conversion<A>,
        below: bool,
    ) -> Answer<Step<A>> {
        let shaped = below
            && match (left.elimination(), right.elimination()) {
                (None, None) | (Some(Elimination::Case(..)), Some(Elimination::Case(..))) => true,
                (Some(Elimination::Apply(one)), Some(Elimination::Apply(other)))
                | (
                    Some(Elimination::Address(_, Addressed::View(one))),
                    Some(Elimination::Address(_, Addressed::View(other))),
                ) => one.count() == other.count(),
                (Some(Elimination::Project(one)), Some(Elimination::Project(other))) => {
                    one == other
                }
                (
                    Some(Elimination::Address(_, Addressed::Field(one))),
                    Some(Elimination::Address(_, Addressed::Field(other))),
                ) => one == other,
                _ => false,
            };
        if before.ends() || (A::GOES_ON && !shaped && before.differs()) {
            return Ok(Self::spine_answers(rests, before, shaped));
        }
        let last = SpineAt::Last { before, shaped };
        let rest = Rest::Spine(SpineRest {
            left,
            right,
            mode,
            at: last,
        });
        let last = match (left.elimination(), right.elimination()) {
            (None, None) => Conversion::Equal,
            (Some(Elimination::Apply(given)), Some(Elimination::Apply(other))) => {
                // The arguments a definition is called on first are at
                // the binders it declares.
                let skipped = match (left.head(), left.of()) {
                    (Head::Definition(mention), Some(of))
                        if self.state().region()[of].of().is_none() =>
                    {
                        self.skipped_positions(mention.global(), given.count())?
                    }
                    _ => None,
                };
                rests.push(rest);
                return self.arguments_begin(
                    rests,
                    given,
                    other,
                    given.count(),
                    mode,
                    skipped,
                    ArgumentsThen::Answer,
                );
            }
            // The type of a view is the value's at its values: the two
            // views compare by them.
            (
                Some(Elimination::Address(_, Addressed::View(given))),
                Some(Elimination::Address(_, Addressed::View(other))),
            ) => {
                rests.push(rest);
                return self.arguments_begin(
                    rests,
                    given,
                    other,
                    given.count(),
                    mode,
                    None,
                    ArgumentsThen::Answer,
                );
            }
            (Some(Elimination::Case(closure, stopped)), Some(Elimination::Case(other, at))) => {
                let waited = left.eliminated().ok_or(Wrong::malformed())?;
                rests.push(rest);
                return self.cases_begin(rests, (closure, stopped), (other, at), waited, mode);
            }
            (Some(Elimination::Project(left)), Some(Elimination::Project(right))) => {
                self.equal_if(left == right)
            }
            // The type of the address of a field is that of the field of
            // the record at the address: the two addresses compare by it.
            (
                Some(Elimination::Address(_, Addressed::Field(left))),
                Some(Elimination::Address(_, Addressed::Field(right))),
            ) => self.equal_if(left == right),
            _ => self.different(),
        };
        let answer = self.and(before, last);
        Ok(Self::spine_answers(rests, answer, shaped))
    }

    /// The answer of a level of two spines, holding no pair beside a
    /// difference where they are not of one shape; the level above, where
    /// one waits on it, is told whether it was.
    pub(super) fn spine_answers<A: Difference>(
        rests: &mut [Rest<A>],
        answer: Conversion<A>,
        shaped: bool,
    ) -> Step<A> {
        if let Some(Rest::Spine(SpineRest {
            at: SpineAt::Below(below @ None),
            ..
        })) = rests.last_mut()
        {
            *below = Some(shaped);
        }
        Step::Answer(Self::nothing_beside(answer, shaped))
    }
}
