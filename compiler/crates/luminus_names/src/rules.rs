//! The rules of computation a frozen block states (LUS2051). Each member
//! whose type states `Computes` is asked `rule_stands`
//! (`luminus_kernel`), with the rules of the file, those of the lemmas of
//! the block before it, and the rules each other module holds on its
//! heads. A rule is stated in the file of the head of its left side, so
//! one whose head is of another module is none. Whoever elaborates a
//! block asks this once the block is admitted.
//!
//! A definition is ranked by its module among the modules, its block
//! among the blocks of its file, then its body in the block
//! (`luminus_kernel::Rank`): the order is a fact of the modules, the same
//! in every run.
//!
//! Time: one `rule_stands` for each member that states a rule, and a walk
//! of the members to find them.

use std::sync::Arc;

use luminus_kernel::{Limits, Rule, RuleRefused, Stood, Symbol, rule_stands};
use luminus_terms::{Block, Member, Read as _};

use crate::{Names, Program};

/// Why a member that states a rule of computation is none (LUS2051).
#[derive(Debug)]
pub enum NoRule {
    /// The check of the rule refused it.
    Refused(RuleRefused),
    /// The head of its left side is a definition of another module: a
    /// rule is stated in the file of that definition, and a lemma about
    /// it states `Equal`.
    HeadElsewhere,
}

impl Names {
    /// Each member of `block`, frozen and admitted, that states a rule of
    /// computation, in the order of the members, with the rule or why it
    /// is none. A rule that stands is in force for the members after it.
    #[must_use]
    pub fn rules_stated(
        &self,
        program: &Program,
        block: &Arc<Block>,
        limits: Limits,
    ) -> Vec<(Member, Result<Stood, NoRule>)> {
        let own_place = self.order.len() as u32;
        let own_module = (
            self.header.height,
            Arc::<str>::from(self.header.name.as_str()),
        );
        let precedence = |of: &Arc<Block>, member: Member| {
            let address = Arc::as_ptr(of) as usize;
            let (module, place) = if Arc::ptr_eq(of, block) {
                (own_module.clone(), own_place)
            } else if let Some(place) = self.order.get(&address) {
                (own_module.clone(), *place)
            } else {
                let home = program.home(address);
                let module = home.map_or((0, Arc::from("")), |module| {
                    let (height, name) = module.order();
                    (height, Arc::from(name))
                });
                (
                    module,
                    home.and_then(|module| module.names.order.get(&address))
                        .copied()
                        .unwrap_or(0),
                )
            };
            (
                module,
                place,
                of.written(member).map_or(0, |written| written.defined),
            )
        };
        let beyond = |head| program.rules(head);
        let own = |symbol: Symbol| {
            let at = symbol.block();
            at == 0 || at == Arc::as_ptr(block) as usize || self.holds(at)
        };
        let mut in_block = self.rules.clone();
        let mut stated = Vec::new();
        for member in block.members() {
            if !Rule::is_stated(block, member) {
                continue;
            }
            let stood =
                match rule_stands(block, member, &in_block, &beyond, &own, &precedence, limits) {
                    Ok(stood) if own(stood.rule.head()) => {
                        in_block = in_block.with(Arc::clone(&stood.rule));
                        if let Some(order) = &stood.order {
                            in_block = in_block.ordered(Arc::clone(order));
                        }
                        Ok(stood)
                    }
                    Ok(_) => Err(NoRule::HeadElsewhere),
                    Err(refused) => Err(NoRule::Refused(refused)),
                };
            stated.push((member, stood));
        }
        stated
    }
}
