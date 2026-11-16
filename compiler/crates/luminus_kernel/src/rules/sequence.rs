//! Sequences (`language/syntax.md`, Blocks): statements in their order,
//! then a result.

use luminus_terms::{Form, Tag};

use crate::rules::extension::{Extension, Table};
use crate::rules::run::{Run, Wrong};

/// The rules of sequences.
pub struct Sequences;

impl<'s, R: Run<'s>> Extension<'s, R> for Sequences {
    const RULES: Table<'s, R> =
        Table::of("sequences").evaluates(Tag::Sequence, "a sequence", |state, run, closure| {
            let Form::Sequence { statements, .. } = state.form_at(run, closure) else {
                return Err(Wrong::Malformed);
            };
            let frame = state
                .region
                .frame(closure.environment, statements.slots() as usize);
            state.sequence_from(run, closure, frame, 0, None, None)
        });
}
