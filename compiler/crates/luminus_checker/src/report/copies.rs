//! What stops a copy a block demands, said (`luminus_rules`, `copies.rs`;
//! `language/values.md`, Keys; `language/compilation.md`, Instances).
//!
//! Each call compiled at value forms of the instance binders of its
//! callee was kept by the replay with its place. Once every definition of
//! the block is written and no cycle of it grows (LUS6004), the rules walk
//! each such copy with every copy it demands, each once, where the block
//! ends (`Check::block_ends`), and what stops one is said here at the call
//! that chose the values: the place where the program can change them.
//!
//! Time: what the walk of a finished term costs. Space: the copies walked.

use luminus_diagnostics::{Code, Diagnostic, Message};
use luminus_rules::{CopiesWalked, CopyFails, CopyStopped, CrossingRefused, Wrong};

use crate::state::elaboration::Elaborator;

/// Says what stops each copy the block demanded, as the rules walked them
/// where it ends (`Check::block_ends`), and keeps each C function a copy
/// calls for the table of the run.
pub(crate) fn said<'s, C: crate::report::printer::Says<'s>>(
    check: &mut Elaborator<'s, C>,
    walked: &Result<CopiesWalked, Wrong>,
) {
    let (stopped, crossed) = match walked {
        Ok(walked) => (walked.stopped.clone(), walked.crossed.clone()),
        Err(wrong) => {
            let at = check.elaboration.statement.root();
            crate::report::blame::blame(
                check,
                (*wrong).into(),
                crate::state::elaboration::node(at),
            );
            return;
        }
    };
    // A C function a copy calls has a C type there, which the table of
    // the run compares with its other ones (LUS6006). A declared function
    // of the library is an instruction, which the table holds none of.
    for (crossed, place) in crossed {
        let run = &mut check.elaboration;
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
                luminus_names::outside::symbol(run.names, run.program, block, crossed.member)
                    .map(<[u8]>::to_vec)
            }
        };
        let (Some(symbol), Some(place)) = (symbol, luminus_names::names::Place::of_spot(place))
        else {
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
                crate::report::copies::refused_code(refused),
                place,
                Message::new(text),
            ));
            continue;
        }
        run.logs.symbols.push(luminus_names::names::ExternalSymbol {
            symbol,
            prototype: Some(prototype),
            member: None,
            place,
        });
    }
    for (fails, member, place) in stopped {
        let run = &mut check.elaboration;
        let Some(place) = luminus_names::names::Place::of_spot(place)
            .or_else(|| member.map(|member| run.places[member.index()]))
        else {
            continue;
        };
        if let CopyFails::Stuck(at) = fails {
            let diagnostic = crate::report::usage::stuck(
                check,
                place,
                "the copy this call makes, at the values of its keys, computes a constant that is stuck there, at {name}",
                crate::report::usage::Stopped::At(Some(at)),
            );
            check.elaboration.logs.diagnostics.push(diagnostic);
            continue;
        }
        let (code, section, text) = error_of(fails.stopped());
        run.logs
            .diagnostics
            .push(Diagnostic::new(code, place, Message::new(text)).found_by(section));
    }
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

/// The code of what does not cross, for a declaration and for a copy
/// alike.
pub(crate) fn refused_code(refused: CrossingRefused) -> Code {
    match refused {
        CrossingRefused::Array => Code::ArrayCrossesByValue,
        CrossingRefused::Promoted => Code::PromotedArgument,
        CrossingRefused::Vector => Code::VectorCrosses,
    }
}
