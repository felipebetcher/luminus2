//! What stops a copy, said (`luminus_rules`, `copies.rs`;
//! `language/values.md`, Keys; `language/compilation.md`, Instances).
//!
//! Each call compiled at value forms of the instance binders of its
//! callee was kept by the replay with its place. Once every definition of
//! the block is written and no cycle of it grows (LUS6004), the rules walk
//! each such copy with every copy it demands, each once, where the block
//! ends (`Check::block_ends`), and what stops one is said here at the call
//! that chose the values: the place where the program can change them
//! (`said`). The walk of a build starts at its roots once their blocks
//! stood (`luminus_rules`, `copies/build.rs`), and what stops a copy
//! there is said at the root whose walk met it, naming the root and the
//! copy, as rustc notes the instance it was collecting where an error
//! rose (`built_said`).
//!
//! Time: what the walk of a finished term costs. Space: the copies walked.

use luminus_diagnostics::{Code, Diagnostic, Message};
use luminus_names::names::Place;
use luminus_names::role_table::Role;
use luminus_rules::{
    BuildWalked, CopiesWalked, CopyFails, CopyStopped, Crossed, CrossingRefused, Wrong,
};

use luminus_checker_state::checker::Checker;

/// Says what stops each copy the block demanded, as the rules walked them
/// where it ends (`Check::block_ends`), and keeps each C function a copy
/// calls for the table of the run.
pub fn said<'s, C: crate::printer::Says<'s>>(
    check: &mut Checker<'s, C>,
    walked: &Result<CopiesWalked, Wrong>,
) {
    let (stopped, crossed) = match walked {
        Ok(walked) => (walked.stopped.clone(), walked.crossed.clone()),
        Err(wrong) => {
            let at = check.here.statement().root();
            crate::blame::said(check, *wrong, luminus_checker_state::checker::node(at));
            return;
        }
    };
    let crossed = crossed
        .into_iter()
        .filter_map(|(crossed, place)| Some((crossed, Place::of_spot(place)?)));
    crossed_said(check, crossed);
    for (fails, member, place) in stopped {
        let Some(place) = luminus_names::names::Place::of_spot(place)
            .or_else(|| member.map(|member| check.members.places()[member.index()]))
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
            check.said.say(diagnostic);
            continue;
        }
        let (code, section, text) = error_of(fails.stopped());
        check
            .said
            .say(Diagnostic::new(code, place, Message::new(text)).found_by(section));
    }
}

/// Says what of each C function a copy calls does not cross, at the
/// place the copy was demanded, and keeps each that crosses for the
/// table of the run.
fn crossed_said<'s, C: crate::printer::Says<'s>>(
    check: &mut Checker<'s, C>,
    crossed: impl Iterator<Item = (Crossed, Place)>,
) {
    // A C function a copy calls has a C type there, which the table of
    // the run compares with its other ones (LUS6006). A declared function
    // that plays a row of the backend's table is an instruction, which
    // the table holds none of (`compilation.md`, Declared functions).
    for (crossed, place) in crossed {
        let row = check
            .members
            .played_by(crossed.block.as_ref(), crossed.member)
            .and_then(Role::row);
        if row.is_some() {
            continue;
        }
        let member = Some(crossed.member);
        let symbol = match &crossed.block {
            None => check
                .members
                .symbols()
                .iter()
                .find(|symbol| symbol.member == member)
                .map(|symbol| symbol.symbol.clone()),
            Some(block) => luminus_names::outside::symbol(
                check.members.names(),
                check.members.program(),
                block,
                crossed.member,
            )
            .map(<[u8]>::to_vec),
        };
        let Some(symbol) = symbol else {
            continue;
        };
        // A C function crosses at the copy, or the call is refused there.
        let Some(prototype) = crossed.prototype else {
            check.said.say(Diagnostic::new(
                Code::NoLayout,
                place,
                Message::new(
                    "the copy this call makes calls a C function with a binder whose type has no layout there",
                ),
            )
            .found_by("compilation.md"));
            continue;
        };
        if let Some(&(_, refused)) = luminus_rules::refusals(&prototype).first() {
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
            check.said.say(Diagnostic::new(
                crate::copies::refused_code(refused),
                place,
                Message::new(text),
            ));
            continue;
        }
        check
            .members
            .keep_symbol(luminus_names::names::ExternalSymbol {
                symbol,
                prototype: Some(prototype),
                member: None,
                place,
            });
    }
}

/// Says what stops each copy the walk of a build met, at the root whose
/// walk met it, `roots` giving each root's place and name in the order
/// the walk took them, and keeps each C function a copy calls for the
/// table of the run. Gives back the copies the walk wrote, none where it
/// stopped.
pub fn built_said<'s, C: crate::printer::Says<'s>>(
    check: &mut Checker<'s, C>,
    walked: Result<BuildWalked, Wrong>,
    roots: &[(Place, String)],
) -> Option<std::sync::Arc<luminus_rules::Copies>> {
    let walked = match walked {
        Ok(walked) => walked,
        Err(wrong) => {
            let at = check.here.statement().root();
            crate::blame::said(check, wrong, luminus_checker_state::checker::node(at));
            return None;
        }
    };
    let crossed = walked
        .crossed
        .iter()
        .map(|(crossed, root)| (crossed.clone(), roots[*root].0));
    crossed_said(check, crossed);
    for stopped in &walked.stopped {
        let (place, root) = &roots[stopped.root];
        let copy = crate::printer::written_member(
            &check.members,
            stopped.copy.block.as_ref(),
            stopped.copy.member,
        );
        let named = |message: luminus_diagnostics::Message| {
            message
                .with("root", luminus_diagnostics::Value::Text(root.clone()))
                .with("copy", luminus_diagnostics::Value::Text(copy.clone()))
        };
        let (code, text) = match stopped.fails {
            CopyFails::Stuck(at) => {
                let mut diagnostic = crate::usage::stuck(
                    check,
                    *place,
                    "the copy of `{copy}` that the build reaches from `{root}` computes a constant that is stuck there, at {name}",
                    crate::usage::Stopped::At(Some(at)),
                );
                diagnostic.message = named(diagnostic.message);
                check.said.say(diagnostic);
                continue;
            }
            CopyFails::NoLayout(_) => (
                Code::NoLayout,
                "the copy of `{copy}` that the build reaches from `{root}` holds a value in the program of a type with no layout there",
            ),
            CopyFails::Erases => (
                Code::InstanceErasesBinderRead,
                "the copy of `{copy}` that the build reaches from `{root}` erases a binder that its body hands to a declared function, or looks at with a `match` of several arms",
            ),
        };
        check.said.say(
            Diagnostic::new(code, *place, named(Message::new(text))).found_by("compilation.md"),
        );
    }
    walked.written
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
pub fn refused_code(refused: CrossingRefused) -> Code {
    match refused {
        CrossingRefused::Array => Code::ArrayCrossesByValue,
        CrossingRefused::Promoted => Code::PromotedArgument,
        CrossingRefused::Vector => Code::VectorCrosses,
    }
}
