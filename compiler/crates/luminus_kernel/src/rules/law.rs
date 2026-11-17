//! The rules of the kernel: the table of every extension, joined.

use crate::rules::action::Actions;
use crate::rules::atoms::Atoms;
use crate::rules::constant::Constants;
use crate::rules::count::Counts;
use crate::rules::decided::Decided;
use crate::rules::equality::Casts;
use crate::rules::extension::{Extension, Table};
use crate::rules::function::Functions;
use crate::rules::matching::Matches;
use crate::rules::memory::Memory;
use crate::rules::numbers::Numbers;
use crate::rules::run::Run;
use crate::rules::sequence::Sequences;
use crate::rules::termination::Terminations;
use crate::rules::tuple::Tuples;

/// Every extension of the kernel, as one.
pub(crate) struct Law;

impl<'s, R: Run<'s>> Extension<'s, R> for Law {
    const RULES: Table<'s, R> = Table::of("")
        .with(<Atoms as Extension<'s, R>>::RULES)
        .with(<Functions as Extension<'s, R>>::RULES)
        .with(<Matches as Extension<'s, R>>::RULES)
        .with(<Sequences as Extension<'s, R>>::RULES)
        .with(<Tuples as Extension<'s, R>>::RULES)
        .with(<Numbers as Extension<'s, R>>::RULES)
        .with(<Casts as Extension<'s, R>>::RULES)
        .with(<Decided as Extension<'s, R>>::RULES)
        .with(<Memory as Extension<'s, R>>::RULES)
        .with(<Actions as Extension<'s, R>>::RULES)
        .with(<Counts as Extension<'s, R>>::RULES)
        .with(<Constants as Extension<'s, R>>::RULES)
        .with(<Terminations as Extension<'s, R>>::RULES)
        .whole();
}
