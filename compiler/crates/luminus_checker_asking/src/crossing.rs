//! An `external` at the C boundary (`language/compilation.md`, Declared
//! functions): the rule reads its prototype (`luminus_rules`,
//! `crossing.rs`), and this reports what does not cross, LUS6010,
//! LUS6013 and LUS6015, at the binder written, and keeps the prototype with the
//! symbol for the table of the run (LUS6006, `luminus_cli`). `...` is
//! no binder of the signature; where it stands is stated on the
//! declaration (`luminus_checker`, `signatures.rs`, `variadic_place`).
//!
//! Time: what the rule costs, and the binders of the signature
//! for each refusal.

use luminus_diagnostics::Message;
use luminus_rules::{CrossingRefused, Place as CrossingPlace, Value};
use luminus_syntax::{Expression, Node, Token};

use crate::layer::Asking;
use crate::library::library_value;
use luminus_checker_report::copies::refused_code;
use luminus_checker_state::checker::{Stopping, node as at_node, token as at_token};
use luminus_names::names::ExternalSymbol;
use luminus_names::role_table::Role;

/// Reads how the declared function of type `type_`, written at `node`,
/// crosses to C, says what does not cross, and keeps its symbol: the
/// string after `=` where one is written, else the name.
pub fn declared(
    check: &mut Asking<'_>,
    (member, name, symbol): (luminus_rules::terms::Member, Token, Option<Token>),
    node: Node,
    type_: Value,
    variadic: Option<u32>,
) -> Stopping<()> {
    let Some(layout) = library_value(check, Role::LayoutOf, &[])? else {
        return Ok(());
    };
    let crossing = check.crossing(layout, type_, variadic, None)?;
    let statement = check.state.statement();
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
                crate::function_drivers::signature_binder(check, node, crossing.binders[number])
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
        let place = check.state.place(at);
        check.state.say(luminus_diagnostics::Diagnostic::new(
            refused_code(refused),
            place,
            Message::new(message),
        ));
    }
    let written = match symbol {
        Some(symbol) => luminus_syntax::string_bytes(statement.token_text(symbol)),
        None => statement.token_text(name).as_bytes().to_vec(),
    };
    let run = &mut check.state;
    let place = run.place(at_token(symbol.unwrap_or(name)));
    run.keep_symbol(ExternalSymbol {
        symbol: written,
        prototype: crossing.map(|crossing| crossing.prototype),
        member: Some(member),
        place,
    });
    Ok(())
}
