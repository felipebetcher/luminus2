//! An `external` at the C boundary (`language/compilation.md`, Declared
//! functions): the kernel's rule reads its prototype (`luminus_kernel`,
//! `crossing.rs`), and this reports what does not cross, LUS6010,
//! LUS6013 and LUS6015, at the binder written, and keeps the prototype with the
//! symbol for the table of the run (LUS6006, `luminus_cli`). `...` is
//! no binder of the signature; where it stands is stated on the
//! declaration (`signatures.rs`, `variadic_place`).
//!
//! Time: what the kernel's rule costs, and the binders of the signature
//! for each refusal.

use luminus_diagnostics::{Code, Message};
use luminus_kernel::{CrossingRefused, Place as CrossingPlace, Value};
use luminus_syntax::{Expression, Node, Token};
use luminus_terms::Unknown;

use crate::contents::library_value;
use crate::elaboration::{Ck, Elab, node as at_node, token as at_token};
use crate::names::ExternalSymbol;
use crate::roles::Role;

/// Reads how the declared function of type `type_`, written at `node`,
/// crosses to C, says what does not cross, and keeps its symbol: the
/// string after `=` where one is written, else the name.
pub(crate) fn declared(
    check: &mut Ck<'_>,
    (member, name, symbol): (luminus_terms::Member, Token, Option<Token>),
    node: Node,
    type_: Value<Unknown>,
    variadic: Option<u32>,
) -> Elab<()> {
    let Some(layout) = library_value(check, Role::LayoutOf, &[])? else {
        return Ok(());
    };
    let crossing = check.crossing(layout, type_, variadic, None)?;
    let statement = check.run().statement;
    let refusals = crossing
        .as_ref()
        .map(|crossing| crossing.prototype.refusals())
        .unwrap_or_default();
    for (place, refused) in refusals {
        let Some(crossing) = &crossing else {
            break;
        };
        let at = match place {
            CrossingPlace::Parameter(number) => {
                crate::signatures::signature_binder(check, node, crossing.binders[number])
            }
            CrossingPlace::Result => match statement.expression(node) {
                Expression::Function { result, .. } => result,
                _ => None,
            },
        };
        let at = at.map_or(at_node(node), at_node);
        let message = match refused {
            CrossingRefused::Array => "pass a `Pointer` to it, or a record that holds it",
            CrossingRefused::Promoted => {
                "declare the type C promotes it to: an integer of 32 bits or more, or an `f64`"
            }
            CrossingRefused::Vector => {
                "pass a `Pointer` to it, or vectors of 8 or 16 bytes, which every target passes in its vector registers"
            }
        };
        let _ = check
            .run_mut()
            .error(refused_code(refused), at, Message::new(message));
    }
    let written = match symbol {
        Some(symbol) => luminus_syntax::string_bytes(statement.token_text(symbol)),
        None => statement.token_text(name).as_bytes().to_vec(),
    };
    let run = check.run_mut();
    let place = run.place(at_token(symbol.unwrap_or(name)));
    run.logs.symbols.push(ExternalSymbol {
        symbol: written,
        prototype: crossing.map(|crossing| crossing.prototype),
        member: Some(member),
        place,
    });
    Ok(())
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
