//! What is being decided on the path of the search (`InWork`): the
//! conditions of the rules at a call, the rules of a goal, or the fields
//! of a goal of one constructor, each in its scope (`Scope`). A question
//! asked again under itself is not taken up (`conditional.rs`), and a
//! part asked in the scope of a goal in work is that question
//! (`asked_further_out`).
//!
//! Time: O(1) to put a question in work and take it out; O(the
//! questions in work), each a comparison of scopes and a conversion, to
//! ask whether a part is one of them.

use std::rc::Rc;

use crate::goal::Goal;
use crate::view::Searching;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Stopping;
use luminus_rules::HoldsConverting;
use luminus_rules::Value;

/// The question `value` in work while `walk` runs, as `in_work` says;
/// taken out on every path after.
pub(crate) fn working<'c, 's, R>(
    check: &mut Searching<'c, 's>,
    value: Value,
    in_work: InWork,
    walk: impl FnOnce(&mut Searching<'c, 's>) -> R,
) -> R {
    check.searching.work_on(value, in_work);
    let walked = walk(check);
    check.searching.work_done();
    walked
}

/// What is being decided of a goal or a call in work on the path of the
/// search (`Searching::in_work`).
#[derive(Clone)]
pub(crate) enum InWork {
    /// The conditions of the rules at a call the closure read.
    Read,
    /// The conditions of the rules of a goal, in its scope.
    Rules(Rc<Scope>),
    /// The fields of a goal of one constructor, each a part, in its
    /// scope (`one_constructor.rs`, `one_constructor`).
    Fields(Rc<Scope>),
}

/// The scope a goal is asked in: its hypotheses, and the refinement in
/// force. Two questions of one goal in one scope are one question.
pub(crate) struct Scope {
    hypotheses: Vec<(Value, Value)>,
    refinement: Option<luminus_rules::Refinement>,
}

impl Scope {
    /// The scope of a goal. O(its hypotheses).
    pub(crate) fn of(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Rc<Scope>> {
        Ok(Rc::new(Scope {
            hypotheses: goal.hypotheses(check)?,
            refinement: check.checker.rules.converting().refinement(),
        }))
    }
}

/// Whether a part is a goal in work further out, in the same scope: its
/// rules' conditions being decided (module top, Rules of a goal), or its
/// fields, each a part (`one_constructor.rs`, `one_constructor`). The question
/// in work there answers it as this one would, by the same deciders over
/// the same hypotheses: asked again under itself, it is the call of a
/// goal in progress in tabled resolution, which has no answer yet, and
/// a `type` met again inside its own fields, which no constructor
/// builds (`language/theory.md`, Rules, rule 5). O(the goals in work),
/// each a comparison of the scopes and, where they are one, a
/// conversion.
pub(crate) fn asked_further_out(
    check: &mut Searching<'_, '_>,
    part: Value,
    hypotheses: &[(Value, Value)],
) -> Stopping<bool> {
    let refinement = check.checker.rules.converting().refinement();
    let asked = check.searching.in_work().to_vec();
    for (before, in_work) in asked {
        let (InWork::Rules(scope) | InWork::Fields(scope)) = in_work else {
            continue;
        };
        if scope.refinement != refinement || scope.hypotheses != hypotheses {
            continue;
        }
        if before == part || check.asking().converts_where_it_stands(before, part)? {
            return Ok(true);
        }
    }
    Ok(false)
}
