//! What the block in work reads in a role (`luminus_checker::Statings`):
//! the member a declaration states plays the role of a member, or the
//! instance of a judgment or of `View` at a former, as the names give it
//! (`luminus_names`, `Names::stated_member`); and the rules of computation
//! in force on a head (`Names::rules_on`). The checker asks where
//! a rule of it reads a role the block does not state, and keeps the
//! mention written here, which the block frozen states (`measure.rs`,
//! `freeze`). A pure function of the names: the same in every order.
//! `layout` names no member it is stated of: the copies ask it of each
//! binder that runs (`luminus_checker`, `copies.rs`), and the block's try
//! says what they refuse where the term was written (`block.rs`,
//! `Placings`).
//!
//! Time: a lookup of the names, and a mention written, once for each role
//! read. Space: the mention.

use std::sync::Arc;

use luminus_names::{Names, Program};
use luminus_terms::{Block, Member, SourcePlace, Stating, Target, Term};

/// The names a block in work reads its roles from, and the place its
/// mentions are written at: one site for each member read.
pub struct StatedRoles<'b> {
    pub names: &'b Names,
    pub program: &'b Program,
    pub place: SourcePlace,
}

impl luminus_checker::Statings for StatedRoles<'_> {
    fn stated(
        &self,
        stating: Stating,
        named: Option<(&Arc<Block>, Member)>,
        written: &luminus_terms::GrowingTerms<luminus_rules::Hole>,
    ) -> Option<Term> {
        let (block, member) = self.names.stated_member(self.program, stating, named)?;
        Some(written.mention(Target::Imported(written.import(block, member)), self.place))
    }

    fn rules_on(
        &self,
        (block, member): (&Arc<Block>, Member),
        written: &luminus_terms::GrowingTerms<luminus_rules::Hole>,
    ) -> Vec<Term> {
        self.names
            .rules_on(self.program, block, member)
            .map(|(lemma, member)| {
                written.mention(Target::Imported(written.import(lemma, member)), self.place)
            })
            .collect()
    }
}
