//! A type's one value (`language/proofs.md`, Decided holes, One value;
//! `language/syntax.md`, What is left out): of the ways of finding what
//! the source leaves out, the one after tokens.
//!
//! - **A step of a decided hole's item.** The item of a hole the source
//!   leaves out asked for at a type (`decided.rs`, `Decide`) asks this
//!   once it has read the type as no goal a decider reads: of a goal, a
//!   proof the decider finds is the one value too. It runs after tokens
//!   and before the table, as the language orders them, and opens no
//!   trial of its own, which every frame a later decider opens would pay
//!   a barrier for again; nor does it wait on a type the item does not
//!   wait on.
//! - **It reads the type alone.** A hole of a type of one value is that
//!   value whatever else tells it, so nothing of what the hole holds is
//!   read.
//! - **What it writes.** Where the checker reads the type as one of one
//!   value a term builds (`luminus_checker::one_value_built`): a tuple of
//!   the tuple type, or the one constructor of the `type`, each binder
//!   left out (`features/entries.rs`), as a block with no value writes its
//!   value. The parameters are found from the type the checker checks the
//!   term at; each field is a hole the source leaves out, decided in turn,
//!   since the field's type has one value built too. The hole is required
//!   to be the term.
//!
//! Time: the property's walk of the type, kept by the engine's memory,
//! and the writing and the check of one tuple or one application.

use luminus_checker::{
    Comparison, TupleExpected, Value, one_value_built, tuple_expected, type_former, value_at,
};
use luminus_rules::{Acting, Array, Hole, Refusal, ask, require, waits};

use crate::Elaborating;
use crate::features::At;
use crate::features::entries::{Callee, Leaving, Naming, One, arguments, constructor_applied};
use crate::features::names::only_constructor;
use crate::holes::{HoleDescription, Reading, Stands};

/// The hole `cell`, `hole` what it is, of the type `type_`, required to be
/// the one value of its type where a term builds that value: whether it
/// was.
#[waits]
pub(crate) fn one_value<'w, 'b>(
    (cell, hole, type_): (Hole, HoleDescription, Value),
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<bool, Refusal> {
    let (
        Stands::LeftOut {
            statement,
            node,
            locals,
            ..
        },
        Some(type_hole),
    ) = (hole.stands, hole.type_)
    else {
        return Ok(false);
    };
    let checker = &world.world;
    let at = At {
        hole: cell,
        statement: world.syntax.statements[statement as usize],
        index: statement,
        node,
        reading: Reading::Value,
        locals,
        scope: hole.scope,
        type_: Some(type_hole),
    };
    let asked = checker.asked_at(hole.scope, at.mention(world, type_hole)?);
    if !one_value_built(asked, type_, checker).await? {
        return Ok(false);
    }
    let term = match tuple_expected(asked, type_, checker).await? {
        TupleExpected::Tuple(binders) => {
            let filling = (crate::holes::Binders::of(binders), Array::new(), None, 0);
            let naming = (Naming::Callee(Callee::Erased), One::ByPlace, Leaving::Found);
            let fields = arguments((at, acting), filling, naming, world).await?;
            checker.growing().tuple(fields.read(world))
        }
        TupleExpected::Row => return Ok(false),
        TupleExpected::Neither => {
            let sort = checker.growing().sort_at(None, None);
            let former = type_former(checker.asked_at(hole.scope, sort), type_, checker).await?;
            let Some(name) = former.and_then(|former| only_constructor(former, world)) else {
                return Ok(false);
            };
            constructor_applied((at, acting), (name, Array::new()), type_, world).await?
        }
    };
    let checked = checker.asked_at(hole.scope, term).expecting(Some(type_));
    ask(checker.check(checked)).await?;
    let mention = at.mention(world, cell)?;
    let value = value_at(checker.asked_at(hole.scope, mention), mention, checker).await?;
    let built = value_at(checker.asked_at(hole.scope, term), term, checker).await?;
    let same = (asked.context(), value, built, Comparison::Same);
    require(checker.converts(asked, same), ()).await;
    Ok(true)
}
