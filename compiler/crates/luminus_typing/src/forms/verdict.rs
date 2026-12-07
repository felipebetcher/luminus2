//! The verdict of a call and of a mention (rule 6 of Rules,
//! `language/theory.md`): whether what it names runs an action, as the
//! rules of typing say it where they type the call, and whether a body
//! runs what its definition states (`stated_action`). The reasons a
//! verdict leans on are the count's (`count/action.rs`).
//!
//! Time: O(the arguments of the call) for a verdict, O(the reasons
//! logged) for what a body ran. Space: none beyond the log.

use crate::forms::call::Callee;
use crate::kernel::layer::Typing;
use crate::value::Closure;
use crate::value::Global;
use crate::value::Value;
use luminus_conversion::layer::HoldsConverting;
use luminus_count::action::Ran;
use luminus_count::action::Reason;
use luminus_count::layer::{HoldsCountKept, HoldsCounting, ReadsCountKept};
use luminus_count::rules_only::ActionForRules;
use luminus_structures::Set;
use luminus_terms::Acts;
use luminus_terms::Among;
use luminus_terms::Declaration;
use luminus_terms::Giving;
use luminus_terms::Inside;
use luminus_terms::Kind;
use luminus_terms::Member;
use luminus_terms::Read;
use luminus_terms::Term;
use luminus_work::entries::Leaned;
use luminus_work::entries::Verdict;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

impl<'s> Typing<'_, 's> {
    /// The reason a mention of a member gives the member in work, where
    /// the mention may run: a member of the block in work by its name, and
    /// any other where it is an action.
    pub(crate) fn mention_runs(&mut self, global: Global) -> Rule<()> {
        if self.count_kept().position_here().nothing_runs() || self.count_kept().given_whole() {
            return Ok(());
        }
        let acts = self.counting().acts_of(global)?;
        let defined = match self
            .machine
            .declaration(self.writer, global)
            .map(Declaration::giving)
        {
            Some(Giving::Body) => true,
            Some(Giving::External | Giving::StaticCell | Giving::Data) | None => false,
        };
        if defined && self.machine.block_of(global).is_none() {
            self.count_kept_mut()
                .reason(Reason::Member(global.member()), acts);
        } else if acts == Some(true) {
            self.count_kept_mut().reason(Reason::Own, acts);
        }
        Ok(())
    }

    /// Keeps what the body of a function of the block in work ran, for a
    /// call through that function. A driver says so once the function is
    /// written, with what its rule answered.
    pub(super) fn function_ran(&mut self, function: Term, ran: Ran) {
        if ran != Ran::Nothing {
            self.count_kept_mut().keep_ran(function, ran);
        }
    }

    /// The verdict of a call by its callee alone: `function` of type
    /// `function_type`, which is a function type of kind `kind`; `looks`
    /// says the call is of a tracked function where nothing runs, which
    /// is a look or refused (`looks.rs`). The
    /// second answer is whether the callee is an action that runs. The
    /// members it leans on are added to `members`.
    pub(super) fn callee_verdict(
        &mut self,
        (function, callee): (Value, Callee),
        function_type: Value,
        kind: Kind,
        looks: bool,
        members: &mut Vec<Leaned>,
    ) -> Rule<(Verdict, bool)> {
        match kind {
            // An erased function runs nothing: its call is what it
            // computes.
            Kind::Erased => return Ok((Verdict::Term, false)),
            // A function the checker runs gives a value the checker
            // computes at each call, whatever its body runs.
            Kind::Checked => return Ok((Verdict::Term, false)),
            // A look where nothing runs takes none of its tokens and
            // changes none: it is a term (`looks.rs`); the rule of the call
            // refuses one that is no look once its arguments are given.
            // Any other call of a tracked function moves tokens.
            Kind::Tracked if looks => return Ok((Verdict::Term, false)),
            Kind::Tracked => return Ok((Verdict::NoTerm, false)),
            Kind::Runs => {}
        }
        if self.converting().takes_or_gives_used_once(function_type)? {
            // A call through a function value of such a type mentions an
            // action, whatever the value.
            self.count_kept_mut().reason(Reason::Own, Some(true));
            return Ok((Verdict::NoTerm, true));
        }
        let callee = match callee {
            Callee::Known(callee) => callee,
            // Its maker gives it only at a call of kind `Erased`, answered
            // above.
            Callee::ErasedUnknown => return Ok((Verdict::Term, false)),
        };
        let verdict = self.counting().known(function, members)?;
        let named = match callee.neutral() {
            Some(neutral) => {
                let node = self.machine.region()[neutral];
                node.head().definition().is_some() && node.elimination().is_none()
            }
            None => false,
        };
        Ok((verdict, verdict == Verdict::NoTerm && named))
    }

    /// The binders that the type of a function calls through: a later
    /// binder's type, or the result, holds a call whose callee is that
    /// binder (`language/theory.md`, rule 6 of Rules). It is read off the
    /// text of the type, once for each function type: O(the type), and
    /// O(1) after.
    pub(super) fn called_through(&mut self, closure: Closure) -> Result<Vec<u32>, Wrong> {
        let node = self.machine.region()[closure];
        let source = self.machine.region()[node.instance()].source();
        let key = (source, node.term());
        if self.work.limits().tuning.shortcuts.kept
            && let Some(&(start, end)) = self.kept.memos.called.get(&key)
        {
            return Ok(self.kept.memos.called_positions[start as usize..end as usize].to_vec());
        }
        let mut called = Vec::new();
        match self.machine.block_at(source) {
            None => calls_through(self.writer, node.term(), &mut called),
            Some(block) => calls_through(&**block, node.term(), &mut called),
        }
        called.sort_unstable();
        called.dedup();
        let positions = &mut self.kept.memos.called_positions;
        let start = positions.len() as u32;
        positions.extend_from_slice(&called);
        let end = positions.len() as u32;
        self.kept.memos.called.insert(key, (start, end));
        Ok(called)
    }
}

/// The variable a callee is a path of: the callee itself, or what a
/// field of it at any depth is read of (`ops.forge` of `ops`). O(the
/// projections).
fn callee_root<T: Read>(reader: &T, mut callee: Term) -> Term {
    while let Some((value, _)) = reader.form(callee).projection() {
        callee = value.term();
    }
    callee
}

/// The binders of a function type that a later binder's type or the
/// result calls through, by their positions.
// tidy(ends): terms, each once for each scope, by `seen`
fn calls_through<T: Read>(reader: &T, type_: Term, called: &mut Vec<u32>) {
    let Some((_, binders, result)) = reader.form(type_).function_type() else {
        return;
    };
    // A term, how many binders of the type stand before it, and where it
    // stands inside it.
    let mut work: Vec<(Term, u32, Inside)> = Vec::new();
    for position in 1..binders.len() {
        work.push((binders.get(position).type_, position as u32, Inside::ROOT));
    }
    work.push((result, binders.len() as u32, Inside::ROOT));
    let mut seen = Set::default();
    while let Some((term, before, inside)) = work.pop() {
        // A term that sees no binder of the type calls through none.
        if !inside.reaches_outside(reader.free_range(term)) || !seen.insert((term, before, inside))
        {
            continue;
        }
        let form = reader.form(term);
        if let Some((function, _)) = form.application()
            && let Some(index) = reader.form(callee_root(reader, function.term())).variable()
            && let Some(out) = inside.outside(index)
            && let Among::Binder(position) = out.among(before)
        {
            called.push(position);
        }
        let mut part = |term: Term, more: u32| work.push((term, before, inside.under(more)));
        form.parts(|branch| reader.branch_form(branch), &mut part);
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait VerdictForRules<'s> {
    /// Checks what is stated of a member of the block in work against the
    /// reasons its typing found (`take_reasons`): closed, and least.
    ///
    /// # Errors
    ///
    /// `ActionNotStated` where a reason holds and the member is stated no
    /// action; `ActionNotWitnessed` where it is stated an action and no
    /// reason shows it at its rank.
    fn stated_action(&mut self, member: Member, reasons: &[Reason]) -> Result<(), Wrong>;
}

impl<'s> VerdictForRules<'s> for Typing<'_, 's> {
    fn stated_action(&mut self, member: Member, reasons: &[Reason]) -> Result<(), Wrong> {
        let of = |other: Member| self.writer.acts(other).unwrap_or_default();
        let stated = of(member);
        match stated {
            Acts::No => {
                let holds = reasons.iter().any(|reason| match reason {
                    Reason::Own => true,
                    Reason::Member(other) => of(*other).is_action(),
                });
                if holds {
                    return Err(Wrong::ActionNotStated);
                }
            }
            Acts::Yes { rank } => {
                let witnessed = reasons.iter().any(|reason| match reason {
                    Reason::Own => true,
                    Reason::Member(other) => {
                        matches!(of(*other), Acts::Yes { rank: below } if below < rank)
                    }
                });
                if !witnessed {
                    return Err(Wrong::ActionNotWitnessed);
                }
            }
        }
        Ok(())
    }
}
