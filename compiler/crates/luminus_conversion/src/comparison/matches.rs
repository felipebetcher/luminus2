//! **Two `match`es that wait** are one where the values they wait on
//! convert and they agree on what their term reads of its environment,
//! a variable read only through fields at those fields (`reads.rs`); two
//! of two terms where their motives and branches are one under the same
//! new variables, but that a pair of the same two terms met again inside
//! its own branches is not one (`matches_begin`): a branch that calls its
//! function opens two more `match`es there, and the comparison would
//! never end. A `match` on a proof is its branch once its indices convert
//! (`case_on_proof.rs`).
//!
//! **Casts.** A `cast` at the head of a value is opened by its rules
//! before anything around it (`cast.rs`); two casts that wait are
//! compared by their two types and their value, and never by their
//! proof.
//!
//! Time: one turn for each pair of such `match`es, which compares the two
//! values they were given, and O(what the sequence reads, or the arms)
//! comparisons for two cases.
//!
//! tidy(as_it_stands): the machine of conversion: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::comparison::machine::Answer;
use crate::comparison::machine::Cursor;
use crate::comparison::machine::Mode;
use crate::comparison::machine::Rest;
use crate::comparison::machine::Step;
use crate::comparison::undecided::Conversion;
use crate::comparison::undecided::Difference;
use crate::layer::Converting;
use crate::rules_only::ConstructorsForRules;
use crate::value::{Closure, Environment, Value};
use luminus_work::run::Wrong;

pub(super) struct ReadsRest<A> {
    left: crate::value::ClosureNode,
    right: crate::value::ClosureNode,
    reads: crate::reads::TermReads,
    cursor: Cursor,
    mode: Mode,
    pub(super) answer: Conversion<A>,
}

/// Two cases of two terms compared arm by arm: the motive at a new
/// value, each constructor named taken at its value over new fields, and
/// the default branch.
pub(super) struct ArmsRest<A> {
    left: (Closure, u32),
    right: (Closure, u32),
    arms: Vec<(Compared, Value)>,
    cursor: Cursor,
    mode: Mode,
    pub(super) answer: Conversion<A>,
}

/// An arm two cases are compared at: a branch each holds, the motive,
/// at the value, or the default, at none; or the case each takes at the
/// value of a constructor over so many fields.
#[derive(Clone, Copy)]
enum Compared {
    Branches([luminus_terms::Branch; 2], bool),
    Constructor(luminus_terms::ConstructorNumber, usize),
}

pub(super) struct CastsRest<A> {
    pub(super) pairs: [(Value, Value); 3],
    pub(super) cursor: Cursor,
    pub(super) mode: Mode,
    pub(super) answer: Conversion<A>,
}

impl<'s> Converting<'_, 's> {
    /// Two cases that wait on one value. Of one term at one cursor, they
    /// are one where what the sequence reads of its scope from the case
    /// on agrees, the names bound before the case among it: the value the
    /// case takes apart is no part of that, so two cases on two proofs
    /// are one where the rest is. Of two terms, they are one where they
    /// name the same constructors, with as many fields, and have a default
    /// branch alike, and where their motives, the two taken at each named
    /// constructor over the same new fields, and their default branches
    /// are one. O(what the sequence reads, or the arms) comparisons, beside
    /// the walk of the term the first time it is asked (`reads.rs`).
    pub(super) fn cases_begin<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: (Closure, u32),
        right: (Closure, u32),
        waited: Value,
        mode: Mode,
    ) -> Answer<Step<A>> {
        let (one, other) = (
            self.machine.region()[left.0],
            self.machine.region()[right.0],
        );
        if left.1 == right.1 && self.machine.same_term(one, other) {
            let before = self.machine.names_before(self.writer, one, left.1)?;
            return self.reads_begin(rests, (one, other), before, Some(left.1), mode);
        }
        if !self.matches_begin(one, other) {
            return Ok(Step::Answer(self.different()));
        }
        let one_arms = self.machine.case_arms(self.writer, one, left.1)?;
        let other_arms = self.machine.case_arms(self.writer, other, right.1)?;
        if one_arms.named != other_arms.named
            || one_arms.default.is_some() != other_arms.default.is_some()
        {
            let different = self.different();
            return self.matches_end(different);
        }
        let Some(type_) = self.matched_type(waited)? else {
            let different = self.different();
            return self.matches_end(different);
        };
        let Some(former) = self
            .weak_head(type_)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            let different = self.different();
            return self.matches_end(different);
        };
        let constructors = self
            .machine
            .constructor_mentions(self.writer, former.mention());
        let scrutinee = self.machine.values().local(type_);
        let mut arms = vec![(
            Compared::Branches([one_arms.motive, other_arms.motive], true),
            scrutinee.into(),
        )];
        for &(number, _) in &one_arms.named {
            let Some(&constructor) = number.item(&constructors) else {
                return Err(Wrong::malformed());
            };
            let built = self.constructed(former, constructor, Environment::EMPTY)?;
            let compared = Compared::Constructor(number, built.fields.len());
            arms.push((compared, built.value));
        }
        if let (Some(one), Some(other)) = (one_arms.default, other_arms.default) {
            arms.push((Compared::Branches([one, other], false), scrutinee.into()));
        }
        let rest = ArmsRest {
            left,
            right,
            cursor: Cursor::new(arms.len() as u32),
            arms,
            mode,
            answer: Conversion::Equal,
        };
        self.arms_next(rests, rest)
    }

    /// Two closures of one term are one where they agree on what the
    /// term reads of their environments, a variable read only through
    /// fields at those fields, and on the `inner` values that stand in
    /// front of that. With `from`, the term is a sequence stopped at the
    /// case at that cursor, read from there on (`reads.rs`).
    ///
    /// Time: O(what the term reads), beside the walk of the term the
    /// first time it is asked (`reads.rs`).
    pub(super) fn reads_begin<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        (left, right): (crate::value::ClosureNode, crate::value::ClosureNode),
        inner: u32,
        from: Option<u32>,
        mode: Mode,
    ) -> Answer<Step<A>> {
        let reads = self.machine.term_reads(self.writer, left, inner, from)?;
        let rest = ReadsRest {
            left,
            right,
            reads,
            cursor: Cursor::new(reads.count()),
            mode,
            answer: Conversion::Equal,
        };
        self.reads_next(rests, rest)
    }

    pub(super) fn reads_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: ReadsRest<A>,
    ) -> Answer<Step<A>> {
        let Some(at) = rest.cursor.next() else {
            return Ok(Step::Answer(rest.answer));
        };
        let (mut one, field) = self
            .machine
            .read_at(rest.reads, rest.left.environment(), at)?;
        let (mut other, _) = self
            .machine
            .read_at(rest.reads, rest.right.environment(), at)?;
        if field != crate::reads::WHOLE && one != other {
            one = self.machine.project(self.writer, one, field)?;
            other = self.machine.project(self.writer, other, field)?;
        }
        let mode = rest.mode;
        rests.push(Rest::Reads(rest));
        Ok(Step::Ask {
            left: one,
            right: other,
            mode,
            fit: false,
        })
    }

    /// Two cases of two terms are compared by their arms: whether they
    /// may be, and their two terms in work from here on. A pair of the same two terms met again inside its
    /// own branches is not one: on data, a branch that calls its
    /// function opens two more there at each level, and the comparison
    /// would never end. So two functions of one shape that call
    /// themselves are not one at a variable, which only induction shows.
    /// O(the pairs in work).
    fn matches_begin(
        &mut self,
        left: crate::value::ClosureNode,
        right: crate::value::ClosureNode,
    ) -> bool {
        let pair = [
            (left.instance(), left.term()),
            (right.instance(), right.term()),
        ];
        if self.kept.comparisons.matches_in_work.contains(&pair) {
            return false;
        }
        self.kept.comparisons.matches_in_work.push(pair);
        true
    }

    /// The answer of the arms of two cases, their terms out of work.
    pub(super) fn matches_end<A>(&mut self, answer: Conversion<A>) -> Answer<Step<A>> {
        self.kept.comparisons.matches_in_work.pop();
        Ok(Step::Answer(answer))
    }

    pub(super) fn arms_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: ArmsRest<A>,
    ) -> Answer<Step<A>> {
        let Some(at) = rest.cursor.next() else {
            return self.matches_end(rest.answer);
        };
        let (arm, value) = rest.arms[at as usize];
        let taken = |check: &mut Self, (stopped, cursor): (Closure, u32), side: usize| {
            let closure = check.machine.region()[stopped];
            match arm {
                // The case taken at the value of the constructor: its
                // branch, or the rest of its sequence.
                Compared::Constructor(number, fields) => check.machine.case_taken(
                    check.writer,
                    (stopped, cursor),
                    (number, fields),
                    value,
                ),
                Compared::Branches(branches, true) => {
                    check
                        .machine
                        .enter_branch(check.writer, closure, branches[side], &[value])
                }
                Compared::Branches(branches, false) => {
                    check
                        .machine
                        .enter_branch(check.writer, closure, branches[side], &[])
                }
            }
        };
        let one = taken(self, rest.left, 0)?;
        let other = taken(self, rest.right, 1)?;
        let mode = rest.mode;
        rests.push(Rest::Arms(rest));
        Ok(Step::Ask {
            left: one,
            right: other,
            mode,
            fit: false,
        })
    }

    pub(super) fn casts_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: CastsRest<A>,
    ) -> Answer<Step<A>> {
        let Some(at) = rest.cursor.next() else {
            return Ok(Step::Answer(rest.answer));
        };
        let (one, other) = rest.pairs[at as usize];
        let mode = rest.mode;
        rests.push(Rest::Casts(rest));
        Ok(Step::Ask {
            left: one,
            right: other,
            mode,
            fit: false,
        })
    }

    /// Whether two readings of unknowns are one value whatever the
    /// unknown is solved to: one unknown, read in two environments that
    /// hold the same values for its scope, since its solution is a term
    /// of that scope. O(the binders from the innermost to the last that
    /// differs).
    pub(super) fn one_reading(
        &self,
        left: crate::value::Flexible,
        right: crate::value::Flexible,
    ) -> bool {
        let (left, right) = (self.machine.region()[left], self.machine.region()[right]);
        let (unknown, home) = (left.unknown(), left.environment());
        let (other, read) = (right.unknown(), right.environment());
        unknown == other
            && self
                .differing(home, read, self.writer.unknown_depth(unknown))
                .is_some_and(|differ| differ.is_empty())
    }
}
