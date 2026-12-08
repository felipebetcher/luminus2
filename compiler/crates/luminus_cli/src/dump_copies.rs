//! The erased copies of a build written for people: `luminus dump copies`
//! (`luminus_copies`). Each copy is a line with its id, its member and its
//! frame, then a line for each statement of its body and one for its
//! value; each declared function a copy calls is a line with its
//! prototype.
//!
//! A node is written as the source would write the value: a call is its
//! callee and one argument for each binder, `_` for one that is erased; a
//! slot of the frame is `$n`, a value bound to a slot is `$n = value`, a
//! number is its digits, a list is `[ ]`, a tuple `( )`, and a value of a
//! constructor `.#n( )` by the constructor's number in its type. A copy
//! called is named with its id, `main#0`, since a member has a copy for
//! each value of its keys. A form the walk does not write yet is
//! `unwritten`.
//!
//! Time: O(the nodes of the copies, and the digits of their numbers).
//! Space: a stack of the work waiting, and the text.

use luminus_copies::{Callee, Copies, List, Node, Owner};
use luminus_structures::Id;

/// What waits to be written.
enum Work {
    Node(Id<Node>),
    Text(&'static str),
}

/// The copies and the declared functions, each on its lines, a member
/// named by `name`.
pub(crate) fn written(copies: &Copies, name: &dyn Fn(&Owner) -> String) -> String {
    let mut out = String::new();
    for (id, copy) in copies.each_copy() {
        out.push_str(&format!(
            "copy #{} {}: {} slots, of which {} binders\n",
            id.index(),
            name(copy.owner()),
            copy.slots(),
            copy.parameters()
        ));
        let Some(body) = copy.body() else {
            out.push_str("  unwritten\n");
            continue;
        };
        // The statements of the body each on a line.
        let lines: Vec<Id<Node>> = if let Node::Sequence { statements, result } = copies.read(body)
        {
            let mut lines = copies.items(statements).to_vec();
            lines.push(result);
            lines
        } else {
            vec![body]
        };
        let last = lines.len() - 1;
        for (index, line) in lines.into_iter().enumerate() {
            out.push_str("  ");
            node(copies, name, line, &mut out);
            out.push_str(if index < last { ";\n" } else { "\n" });
        }
    }
    for index in 0..copies.declared_count() {
        let declared = copies.declared(Id::from_index(index));
        out.push_str(&format!("declared #{index} {}", name(&declared.owner)));
        match &declared.prototype {
            Some(prototype) => {
                let parameters: Vec<String> = prototype
                    .parameters()
                    .iter()
                    .map(|parameter| format!("{parameter:?}"))
                    .collect();
                let result = prototype
                    .result()
                    .map_or_else(|| "void".to_owned(), |result| format!("{result:?}"));
                out.push_str(&format!(": ({}) -> {result}\n", parameters.join(", ")));
            }
            None => out.push_str(": no prototype\n"),
        }
    }
    out
}

/// Writes a node and the nodes it holds, from a stack of its own.
fn node(copies: &Copies, name: &dyn Fn(&Owner) -> String, at: Id<Node>, out: &mut String) {
    let mut work = vec![Work::Node(at)];
    while let Some(next) = work.pop() {
        let at = match next {
            Work::Text(text) => {
                out.push_str(text);
                continue;
            }
            Work::Node(at) => at,
        };
        // The items of a list, in order, between `open` and `close`.
        let mut items =
            |list: List, (open, close): (&'static str, &'static str), out: &mut String| {
                out.push_str(open);
                work.push(Work::Text(close));
                for (index, &item) in copies.items(list).iter().enumerate().rev() {
                    work.push(Work::Node(item));
                    if index > 0 {
                        work.push(Work::Text(", "));
                    }
                }
            };
        match copies.read(at) {
            Node::Unwritten => out.push_str("unwritten"),
            Node::Erased => out.push('_'),
            Node::Local(slot) => out.push_str(&format!("${}", slot.0)),
            Node::Number {
                negative,
                magnitude,
            } => {
                if negative {
                    out.push('-');
                }
                out.push_str(&luminus_structures::natural::to_decimal(
                    copies.words(magnitude),
                ));
            }
            Node::Items(list) => items(list, ("[", "]"), out),
            Node::Tuple(list) => items(list, ("(", ")"), out),
            Node::Constructed {
                constructor,
                fields,
            } => {
                out.push_str(&format!(".#{constructor}"));
                items(fields, ("(", ")"), out);
            }
            Node::Call { callee, arguments } => {
                match callee {
                    Callee::Copy(copy) => {
                        let owner = copies.copy(copy).owner();
                        out.push_str(&format!("{}#{}", name(owner), copy.index()));
                    }
                    Callee::Declared(declared) => {
                        out.push_str(&name(&copies.declared(declared).owner));
                    }
                }
                items(arguments, ("(", ")"), out);
            }
            Node::Sequence { statements, result } => {
                out.push_str("{ ");
                work.push(Work::Text(" }"));
                work.push(Work::Node(result));
                for &statement in copies.items(statements).iter().rev() {
                    work.push(Work::Text("; "));
                    work.push(Work::Node(statement));
                }
            }
            Node::Bind { slot, value } => {
                if let Some(slot) = slot {
                    out.push_str(&format!("${} = ", slot.0));
                }
                work.push(Work::Node(value));
            }
        }
    }
}
