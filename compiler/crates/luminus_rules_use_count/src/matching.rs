//! What the replay asks of a `match`: the constructors that fit and can be
//! built, whether a type keeps a tag, and the refinement a path stands
//! under.
//!
//! Time: O(the constructors). Space: none.

use crate::layer::Counting;
use crate::value::Environment;
use crate::value::Value;
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_block_in_work::run::Wrong;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::BuiltForRules;
use luminus_rules_conversion::rules_only::ConstructorsForRules;

impl<'s> Counting<'_, 's> {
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
        let Some(former) = self
            .converting()
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Err(Wrong::NotAnInductive.into());
        };
        let built = self.converting().constructors_built(former)?;
        let mut fitting = 0;
        let constructors = self
            .machine
            .constructor_mentions(self.writer, former.mention());
        for (constructor, built) in constructors.into_iter().zip(built) {
            if built == luminus_rules_conversion::built::Built::Never {
                continue;
            }
            // What the constructor's fit puts in force ends with it.
            let each = luminus_rules_conversion::layer::Refined::ByTheWalk;
            let fits = luminus_structures::setting::with(self, each, |check| {
                let scrutinee = check.machine.values().local(type_);
                check.converting().fit::<Refusal>(
                    former,
                    constructor,
                    type_,
                    scrutinee.into(),
                    environment,
                )
            });
            fitting += u32::from(fits?.is_some());
        }
        Ok(fitting)
    }

    /// Whether the constructors of a `type` are told apart by a tag: its
    /// indices leave several at some instance (`needs_tag`). One laid out
    /// alone has none either, and a `match` on it has one constructor that
    /// fits and can be built (`fitting`).
    pub(crate) fn tagged(&mut self, type_: Value) -> Result<bool, Refusal> {
        let Some(former) = self
            .converting()
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        self.converting().needs_tag(former.global())
    }
}
