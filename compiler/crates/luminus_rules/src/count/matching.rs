//! What the replay asks of a `match`: the constructors that fit and can be
//! built, whether a type keeps a tag, and the refinement a path stands
//! under.
//!
//! Time: O(the constructors). Space: none.

use crate::check::Check;
use crate::value::Environment;
use crate::value::Refinement;
use crate::value::Value;
use crate::work::run::Refusal;
use crate::work::run::Wrong;

impl<'s> Check<'s> {
    /// How many constructors of a type fit it, by the unification of its
    /// indices, and can be built (`built.rs`): what rule 5 asks of a
    /// `match` that runs on a value with no tag. Nothing stays defined.
    /// O(the constructors), each one unification, and the walk of their
    /// fields.
    pub(crate) fn fitting(
        &mut self,
        type_: Value,
        environment: Environment,
    ) -> Result<u32, Refusal> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Err(Wrong::NotAnInductive.into());
        };
        let former = self.state.region()[rigid];
        let built = self.constructors_built(former)?;
        let mut fitting = 0;
        let constructors = self
            .state
            .constructor_mentions(&self.work, former.mention());
        for (constructor, built) in constructors.into_iter().zip(built) {
            if built == crate::conversion::built::Built::Never {
                continue;
            }
            let before = self.state.region().refined();
            let scrutinee = self.state.region_mut().local(type_);
            let fits = self.fit::<Refusal>(former, constructor, type_, scrutinee, environment);
            self.state
                .region_mut()
                .restore(before, &mut self.conversion_memos);
            fitting += u32::from(fits?.is_some());
        }
        Ok(fitting)
    }

    /// Whether the constructors of a `type` are told apart by a tag: its
    /// indices leave several at some instance (`needs_tag`). One laid out
    /// alone has none either, and a `match` on it has one constructor that
    /// fits and can be built (`fitting`).
    pub(crate) fn tagged(&mut self, type_: Value) -> Result<bool, Refusal> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let former = self.state.region()[rigid];
        self.needs_tag(former.global())
    }

    /// Makes the refinements in force those a `refinement` named: the
    /// rules' own, where a branch ends or where kept work is taken up
    /// (`refined_as`). A driver names none, so no branch's facts hold outside
    /// it.
    pub(crate) fn refine_to(&mut self, to: Option<Refinement>) {
        self.state
            .region_mut()
            .restore(to, &mut self.conversion_memos);
    }

    /// Runs `inside` under the refinement `to`, and comes back to the one
    /// in force before: the refinement something kept was made under,
    /// which the rules read off what they kept. O(the refinements between
    /// the two, both ways) beside `inside`.
    pub(crate) fn refined_as<T>(
        &mut self,
        to: Option<Refinement>,
        inside: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let from = self.refinement();
        if from == to {
            return inside(self);
        }
        self.refine_to(to);
        let answer = inside(self);
        self.refine_to(from);
        answer
    }
}
