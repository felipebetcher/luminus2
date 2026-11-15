//! The copies a block demands, walked when it ends (`luminus_kernel`,
//! `copies.rs`; `language/values.md`, Keys; `language/compilation.md`,
//! Instances).
//!
//! Each call compiled at value forms of the instance binders of its
//! callee was kept by the replay with its place. Once every definition of
//! the block is written and no cycle of it grows (LUS6004), each such copy
//! is walked with every copy it demands, each once, and what stops one is
//! said at the call that chose the values: the place where the program
//! can change them.
//!
//! Time: what the kernel's walk costs. Space: the copies walked.

use luminus_diagnostics::{Code, Diagnostic, Message};
use luminus_kernel::{CopyFails, CrossingRefused};

use crate::elaboration::Ck;

/// Walks the copies the block demanded and says what stops each. Whether
/// none stopped.
pub(crate) fn settle(check: &mut Ck<'_>) -> bool {
    if check.run().cycles.copies_without_end {
        check.take_demanded();
        return true;
    }
    let stopped = match check.copies_demanded() {
        Ok(walked) => walked.stopped,
        Err(_) => return true,
    };
    let none = stopped.is_empty();
    for (fails, member, place) in stopped {
        let run = check.run_mut();
        let Some(place) = place.or_else(|| member.map(|member| run.places[member.index()])) else {
            continue;
        };
        let (code, text) = match fails {
            CopyFails::Stuck(_) => (
                Code::ConstantIsStuck,
                "the copy this call makes, at the values of its keys, computes a constant that is stuck there",
            ),
            CopyFails::NoLayout(_) => (
                Code::NoLayout,
                "the copy this call makes, at the values of its keys and types, holds a value in the program of a type with no layout there",
            ),
            CopyFails::Erases => (
                Code::InstanceErasesBinderRead,
                "the copy this call makes erases a binder that its body hands to a declared function, or looks at with a `match` of several arms",
            ),
            CopyFails::Crossing(CrossingRefused::Array) => (
                Code::ArrayCrossesByValue,
                "the copy this call makes passes an array by value to a C function",
            ),
            CopyFails::Crossing(CrossingRefused::Promoted) => (
                Code::PromotedArgument,
                "the copy this call makes passes after `...` what C promotes there",
            ),
        };
        run.logs
            .diagnostics
            .push(Diagnostic::new(code, place, Message::new(text)));
    }
    none
}
