//! The attributes of a top-level statement (`language/syntax.md`,
//! Attributes), read in one place.
//!
//! `inline`, `noinline` and `cold` say how a definition is compiled, and
//! `budget(n)` how far it is checked; the checker reads the effect of
//! none of them yet. `tagged(W)`, of layout, gives a `type` the tag shape with
//! a tag of the bytes of `W`, one of `u8`, `u16`, `u32` and `u64`, where
//! the niche shape would apply: the former states it (`Declaration::Former`)
//! and `layout` reads it (`luminus_kernel`, `layout.rs`). A name that is no
//! attribute is LUS1014; `tagged` with other arguments, or before what is
//! no `type`, is LUS1015.
//!
//! Time: O(the attributes).

use luminus_diagnostics::{Code, Message};
use luminus_syntax::{Children, Expression, Node};

use crate::elaboration::{Ck, Elab, node as at_node, token as at_token};

/// The tag a statement's attributes fix, its bytes and where it is
/// written; none where they fix none.
pub(crate) fn tagged(
    check: &mut Ck<'_>,
    attributes: Option<Children<'_>>,
    on_type: bool,
) -> Elab<Option<(u8, Node)>> {
    let statement = check.run().statement;
    let mut tag = None;
    for node in attributes.into_iter().flatten() {
        let attribute = statement.attribute(node);
        match statement.token_text(attribute.name) {
            "inline" | "noinline" | "cold" | "budget" => {}
            "tagged" => {
                let arguments: Vec<Node> = attribute.arguments.collect();
                let bytes = match arguments[..] {
                    [argument] => match statement.expression(argument) {
                        Expression::Name(width) => match statement.token_text(width) {
                            "u8" => Some(1),
                            "u16" => Some(2),
                            "u32" => Some(4),
                            "u64" => Some(8),
                            _ => None,
                        },
                        _ => None,
                    },
                    _ => None,
                };
                match bytes {
                    Some(bytes) if on_type => tag = Some((bytes, node)),
                    _ => return Err(misplaced(check, node)),
                }
            }
            _ => {
                return Err(check.run_mut().error(
                    Code::UnknownAttribute,
                    at_token(attribute.name),
                    Message::new(
                        "this is no attribute: the attributes are `inline`, `noinline`, `cold`, `tagged(W)` and `budget(n)`",
                    ),
                ));
            }
        }
    }
    Ok(tag)
}

/// LUS1015 at an attribute.
pub(crate) fn misplaced(check: &mut Ck<'_>, node: Node) -> crate::elaboration::Stop {
    check.run_mut().error(
        Code::AttributeDoesNotFit,
        at_node(node),
        Message::new(
            "`tagged(W)` stands before a `type` that needs a tag and is not `ghost` or `tracked`, with `W` one of `u8`, `u16`, `u32` and `u64` that holds the number of its last constructor",
        ),
    )
}
