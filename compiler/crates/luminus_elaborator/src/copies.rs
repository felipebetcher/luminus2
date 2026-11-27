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
use luminus_kernel::{CopyFails, CopyStopped, CrossingRefused};

use crate::elaboration::Elaborator;

/// Walks the copies the block demanded and says what stops each. Whether
/// none stopped.
pub(crate) fn settle(check: &mut Elaborator<'_, '_>) -> bool {
    if check.elaboration.cycles.copies_without_end {
        check.take_demanded();
        return true;
    }
    let (stopped, crossed) = match check.copies_demanded() {
        Ok(walked) => (walked.stopped, walked.crossed),
        Err(_) => return true,
    };
    let errors = check.elaboration.logs.diagnostics.len();
    // A C function a copy calls has a C type there, which the table of
    // the run compares with its other ones (LUS6006). A declared function
    // of the library is an instruction, which the table holds none of.
    for (crossed, place) in crossed {
        let run = &mut *check.elaboration;
        let member = Some(crossed.member);
        let symbol = match &crossed.block {
            None if !run.names.header.library => run
                .logs
                .symbols
                .iter()
                .find(|symbol| symbol.member == member)
                .map(|symbol| symbol.symbol.clone()),
            None => None,
            Some(block) => {
                crate::outside::Asking::ask(
                    &run.asked,
                    crate::outside::Asked::Symbol(std::sync::Arc::clone(block), crossed.member),
                );
                crate::outside::symbol(run.names, run.program, block, crossed.member)
                    .map(<[u8]>::to_vec)
            }
        };
        let (Some(symbol), Some(place)) = (symbol, crate::names::Place::of_spot(place)) else {
            continue;
        };
        // A C function crosses at the copy, or the call is refused there.
        let Some(prototype) = crossed.prototype else {
            run.logs.diagnostics.push(Diagnostic::new(
                Code::NoLayout,
                place,
                Message::new(
                    "the copy this call makes calls a C function with a binder whose type has no layout there",
                ),
            )
            .found_by("compilation.md"));
            continue;
        };
        if let Some(&(_, refused)) = prototype.refusals().first() {
            let text = match refused {
                CrossingRefused::Array => {
                    "the copy this call makes passes an array by value to a C function"
                }
                CrossingRefused::Promoted => {
                    "the copy this call makes passes after `...` what C promotes there"
                }
                CrossingRefused::Vector => {
                    "the copy this call makes passes a vector of other than 8 or 16 bytes to a C function"
                }
            };
            run.logs.diagnostics.push(Diagnostic::new(
                crate::crossing::refused_code(refused),
                place,
                Message::new(text),
            ));
            continue;
        }
        run.logs.symbols.push(crate::names::ExternalSymbol {
            symbol,
            prototype: Some(prototype),
            member: None,
            place,
        });
    }
    let none = stopped.is_empty() && check.elaboration.logs.diagnostics.len() == errors;
    // A copy that stopped the kernel's admission judges again
    // (`Wrong::CopyFails`); how a declared function crosses is the run's
    // to judge, since the kernel knows no symbol (`definition.rs`,
    // `judged`).
    check.elaboration.refused_for_a_rule |= !stopped.is_empty();
    for (fails, member, place) in stopped {
        let run = &mut *check.elaboration;
        let Some(place) = crate::names::Place::of_spot(place)
            .or_else(|| member.map(|member| run.places[member.index()]))
        else {
            continue;
        };
        if let CopyFails::Stuck(at) = fails {
            let diagnostic = crate::usage::stuck(
                check,
                place,
                "the copy this call makes, at the values of its keys, computes a constant that is stuck there, at {name}",
                crate::usage::Stopped::At(Some(at)),
            );
            check.elaboration.logs.diagnostics.push(diagnostic);
            continue;
        }
        let (code, section, text) = error_of(fails.stopped());
        run.logs
            .diagnostics
            .push(Diagnostic::new(code, place, Message::new(text)).found_by(section));
    }
    none
}

/// The error of a copy that stopped, by what stopped it: its code, the
/// section of its rule and its message. A constant stuck is said with
/// what it is stuck at where that is known (`settle`).
pub(crate) fn error_of(stopped: CopyStopped) -> (Code, &'static str, &'static str) {
    match stopped {
        CopyStopped::Stuck => (
            Code::ConstantIsStuck,
            "values.md#constants-and-keys",
            "a copy this definition demands computes a constant that is stuck at its values",
        ),
        CopyStopped::NoLayout => (
            Code::NoLayout,
            "compilation.md",
            "the copy this call makes, at the values of its keys and types, holds a value in the program of a type with no layout there",
        ),
        CopyStopped::Erases => (
            Code::InstanceErasesBinderRead,
            "compilation.md",
            "the copy this call makes erases a binder that its body hands to a declared function, or looks at with a `match` of several arms",
        ),
    }
}
