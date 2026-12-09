//! The erased copies of a build written for people: `luminus dump copies`
//! (`luminus_copies`). Each layout is a line, `layout #n`, with its
//! shape, the layouts it holds named by their ids. Each copy is a line
//! with its id, its member and its frame, the layout of each slot and of
//! its result, `_` for none, then a line for each statement of its body
//! and one for its value; each declared function a copy calls is a line with its
//! prototype, its keys by their place among its binders, the layout of
//! each `Type` argument after the place of its binder, and how it runs,
//! its row of the backend's table or its C symbol; and each data symbol a copy reads is a line with the layout
//! of what it holds and, for a cell of static memory, its first value.
//!
//! A node is written as the source would write the value: a call is its
//! callee and one argument for each binder, `_` for one that is erased; a
//! slot of the frame is `$n`, a value bound to a slot is `$n = value`, a
//! number is its digits, a list is `[ ]`, a tuple `( )`, and a value of a
//! constructor `.#n( )` by the constructor's number in its type. A copy
//! called is named with its id, `main#0`, since a member has a copy for
//! each value of its keys, and so is a declared function, `puts#0`, by
//! its instance; a function written in a body that a value carries is
//! `function`; a function value is `&` and its code, and the
//! address of a data symbol `&` and its name. A copy used as a value says
//! on its line the C prototype it is called by, `as a value`, and a call
//! through a value says it after its arguments, `as`. A join
//! point or a label is named by the id of its statement, `#n`, which a
//! `jump #n( )` goes to. A form the walk does not write yet is
//! `unwritten`.
//!
//! Time: O(the nodes of the copies, and the digits of their numbers).
//! Space: a stack of the work waiting, and the text.

use luminus_copies::{
    Callee, Copies, Fact, Implementation, Layout, Layouts, List, Machine, Node, Owner, Prototype,
};
use luminus_structures::Id;

/// What waits to be written.
enum Work {
    Node(Id<Node>),
    Text(&'static str),
    Owned(String),
}

/// The copies and the declared functions, each on its lines, a member
/// named by `name`.
pub(crate) fn written(
    copies: &Copies,
    implementations: &[Option<Implementation>],
    name: &dyn Fn(&Owner) -> String,
) -> String {
    let mut out = String::new();
    let layouts = copies.layouts();
    for index in 0..layouts.count() {
        out.push_str(&format!("layout #{index}: "));
        layout(layouts, Id::from_index(index), &mut out);
        out.push('\n');
    }
    let named = |layout: Option<Id<Layout>>| {
        layout.map_or_else(|| "_".to_owned(), |layout| format!("#{}", layout.index()))
    };
    for (id, copy) in copies.each_copy() {
        let frame: Vec<String> = copies.frame(id).iter().map(|slot| named(*slot)).collect();
        out.push_str(&format!(
            "copy #{} {}: {} slots, of which {} binders, [{}] -> {}\n",
            id.index(),
            copy_name(copy, name),
            copy.slots(),
            copy.parameters(),
            frame.join(", "),
            named(copy.result())
        ));
        for given in copies.given_back(id) {
            // A parameter given back in place, by the field of the result.
            out.pop();
            out.push_str(&format!(
                ", ${} given back in place in field {}\n",
                given.parameter, given.field
            ));
        }
        if let Some(prototype) = copy.prototype() {
            // A copy used as a value: the C prototype it is called by.
            out.pop();
            let text = prototype_text(copies.prototype(prototype));
            out.push_str(&format!(", as a value {text}\n"));
        }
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
        match &declared.crossing {
            Some(crossing) => out.push_str(&format!(": {}", prototype_text(&crossing.prototype))),
            None => out.push_str(": no prototype"),
        }
        if !declared.keys.is_empty() {
            let keys: Vec<String> = declared.keys.iter().map(u32::to_string).collect();
            out.push_str(&format!(", keys {}", keys.join(", ")));
        }
        if !declared.types.is_empty() {
            let types: Vec<String> = declared
                .types
                .iter()
                .map(|argument| {
                    let held: String = argument
                        .held
                        .iter()
                        .map(|constructor| format!(" .#{constructor}"))
                        .collect();
                    let held = if held.is_empty() {
                        held
                    } else {
                        format!(" holding{held}")
                    };
                    format!("{}: {}{held}", argument.binder, named(argument.layout))
                })
                .collect();
            out.push_str(&format!(", types {}", types.join(", ")));
        }
        if !declared.values.is_empty() {
            let values: Vec<String> = declared
                .values
                .iter()
                .map(|value| {
                    let prototype = copies.prototype(value.prototype);
                    format!("{}: {}", value.binder, prototype_text(prototype))
                })
                .collect();
            out.push_str(&format!(", function values {}", values.join(", ")));
        }
        match implementations.get(index).cloned().flatten() {
            Some(Implementation::Row(row)) => out.push_str(&format!(", the row {row:?}\n")),
            Some(Implementation::Symbol(symbol)) => out.push_str(&format!(
                ", the C symbol {}\n",
                String::from_utf8_lossy(&symbol)
            )),
            None => out.push_str(", no row and no symbol\n"),
        }
    }
    for index in 0..copies.data_count() {
        let data = copies.data(Id::from_index(index));
        out.push_str(&format!("data #{index} {}: ", name(&data.owner)));
        match data.layout {
            Some(layout) => out.push_str(&format!("#{}", layout.index())),
            None => out.push('_'),
        }
        if let Some(value) = data.value {
            out.push_str(" = ");
            node(copies, name, value, &mut out);
        }
        out.push('\n');
    }
    out
}

/// A layout, the layouts it holds named by their ids.
fn layout(layouts: &Layouts, id: Id<Layout>, out: &mut String) {
    let list = |ids: &[Id<Layout>]| {
        ids.iter()
            .map(|id| format!("#{}", id.index()))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let sign = |signed: bool| if signed { "i" } else { "u" };
    let text = match layouts.layout(id) {
        Layout::Scalar { machine, .. } => match machine {
            Machine::Integer { bytes, signed } => {
                format!("{}{}", sign(signed), u32::from(bytes) * 8)
            }
            Machine::Float { bytes } => format!("f{}", u32::from(bytes) * 8),
            Machine::Vector {
                lane_bytes,
                count,
                signed,
            } => format!("{count} x {}{}", sign(signed), u32::from(lane_bytes) * 8),
            Machine::Byte => "byte".to_owned(),
            Machine::Address => "address".to_owned(),
            Machine::Code => "code".to_owned(),
        },
        Layout::Array { element, count } => format!("[#{}; {count}]", element.index()),
        Layout::Unaligned { inner } => format!("unaligned #{}", inner.index()),
        Layout::Record {
            fields,
            size,
            align,
        } => {
            let fields: Vec<String> = layouts
                .fields(fields)
                .iter()
                .map(|field| match field {
                    Some(field) => format!("#{} at {}", field.layout.index(), field.offset),
                    None => "_".to_owned(),
                })
                .collect();
            format!("record ({}), {size} bytes at {align}", fields.join(", "))
        }
        Layout::Tagged {
            records,
            tag,
            start,
            size,
            align,
        } => format!(
            "tag of {tag} bytes, records at {start} [{}], {size} bytes at {align}",
            list(layouts.records(records))
        ),
        Layout::Untagged {
            records,
            size,
            align,
        } => format!(
            "untagged [{}], {size} bytes at {align}",
            list(layouts.records(records))
        ),
        Layout::Niche {
            records,
            held,
            at,
            width,
            low,
            size,
            align,
        } => format!(
            "niche of {width} bytes at {at} from {low}, record {held} holds the rest [{}], {size} bytes at {align}",
            list(layouts.records(records))
        ),
    };
    out.push_str(&text);
}

/// A C prototype: its parameters and its result, `void` for none.
fn prototype_text(prototype: &Prototype) -> String {
    let parameters: Vec<String> = prototype
        .parameters()
        .iter()
        .map(|parameter| format!("{parameter:?}"))
        .collect();
    let result = prototype
        .result()
        .map_or_else(|| "void".to_owned(), |result| format!("{result:?}"));
    format!("({}) -> {result}", parameters.join(", "))
}

/// The name of what a call calls or a function value is the code of,
/// with its id: a member has a copy, and a declared function an
/// instance, for each value of its `Type` arguments and keys.
fn callee_name(copies: &Copies, name: &dyn Fn(&Owner) -> String, callee: Callee) -> String {
    match callee {
        Callee::Copy(copy) => format!("{}#{}", copy_name(copies.copy(copy), name), copy.index()),
        Callee::Declared(declared) => format!(
            "{}#{}",
            name(&copies.declared(declared).owner),
            declared.index()
        ),
    }
}

/// A copy by its member, `function` for a function written in a body.
fn copy_name(copy: &luminus_copies::Copy, name: &dyn Fn(&Owner) -> String) -> String {
    copy.owner().map_or_else(|| "function".to_owned(), name)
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
            Work::Owned(text) => {
                out.push_str(&text);
                continue;
            }
            Work::Node(at) => at,
        };
        // The items of a list, in order, between `open` and `close`.
        let items =
            |list: List, (open, close): (&'static str, &'static str), work: &mut Vec<Work>| {
                work.push(Work::Text(close));
                for (index, &item) in copies.items(list).iter().enumerate().rev() {
                    work.push(Work::Node(item));
                    if index > 0 {
                        work.push(Work::Text(", "));
                    }
                }
                work.push(Work::Text(open));
            };
        match copies.read(at) {
            Node::Unwritten => out.push_str("unwritten"),
            Node::Erased => out.push('_'),
            Node::Local(slot) => out.push_str(&format!("${}", slot.0)),
            Node::Data(data) => out.push_str(&format!("&{}", name(&copies.data(data).owner))),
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
            Node::Items(list) => items(list, ("[", "]"), &mut work),
            Node::Repeated { item, count } => {
                out.push('[');
                let count = luminus_structures::natural::to_decimal(copies.words(count));
                work.push(Work::Text("]"));
                work.push(Work::Owned(format!("; {count}")));
                work.push(Work::Node(item));
            }
            Node::Tuple(list) => items(list, ("(", ")"), &mut work),
            Node::Constructed {
                constructor,
                fields,
            } => {
                out.push_str(&format!(".#{constructor}"));
                items(fields, ("(", ")"), &mut work);
            }
            Node::Code(callee) => out.push_str(&format!("&{}", callee_name(copies, name, callee))),
            Node::Field { value, field } => {
                work.push(Work::Owned(format!(".{field}")));
                work.push(Work::Node(value));
            }
            Node::FieldAddress {
                address,
                constructor,
                field,
                cell,
            } => {
                out.push_str("&(");
                let cell = cell.map_or("_".to_owned(), |cell| format!("#{}", cell.index()));
                work.push(Work::Owned(format!(").#{constructor}.{field} in {cell}")));
                work.push(Work::Node(address));
            }
            Node::Call { callee, arguments } => {
                out.push_str(&callee_name(copies, name, callee));
                items(arguments, ("(", ")"), &mut work);
            }
            Node::CallValue {
                function,
                arguments,
                prototype,
                ..
            } => {
                // The C prototype it calls by, `as _` where it has none.
                work.push(Work::Owned(prototype.map_or_else(
                    || " as _".to_owned(),
                    |prototype| format!(" as {}", prototype_text(copies.prototype(prototype))),
                )));
                items(arguments, ("(", ")"), &mut work);
                work.push(Work::Node(function));
            }
            Node::Function {
                parameters, body, ..
            } => {
                out.push_str("function ");
                work.push(Work::Text(" }"));
                work.push(Work::Node(body));
                work.push(Work::Text(" { "));
                items(parameters, ("(", ")"), &mut work);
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
            Node::Match { scrutinee, arms } => {
                out.push_str("match ");
                work.push(Work::Text(" }"));
                for &arm in copies.items(arms).iter().rev() {
                    work.push(Work::Node(arm));
                    work.push(Work::Text(" "));
                }
                work.push(Work::Text(" {"));
                work.push(Work::Node(scrutinee));
            }
            Node::Arm {
                constructor,
                fields,
                body,
            } => {
                out.push_str(
                    &constructor.map_or_else(|| "_".to_owned(), |number| format!(".#{number}")),
                );
                work.push(Work::Text(" }"));
                work.push(Work::Node(body));
                work.push(Work::Text(" { "));
                items(fields, ("(", ")"), &mut work);
            }
            Node::Take {
                scrutinee,
                constructor,
                fields,
                others,
            } => {
                out.push_str(&format!(".#{constructor}"));
                work.push(Work::Text(" }"));
                for &arm in copies.items(others).iter().rev() {
                    work.push(Work::Node(arm));
                    work.push(Work::Text(" "));
                }
                work.push(Work::Text(" else {"));
                work.push(Work::Node(scrutinee));
                work.push(Work::Text(" = "));
                items(fields, ("(", ")"), &mut work);
            }
            Node::Join { function } => {
                out.push_str(&format!("join #{} = ", at.index()));
                work.push(Work::Node(function));
            }
            Node::Label { parameters, entry } => {
                out.push_str(&format!("label #{}", at.index()));
                work.push(Work::Node(entry));
                work.push(Work::Text(" from "));
                items(parameters, ("(", ")"), &mut work);
            }
            Node::Jump { target, arguments } => {
                out.push_str(&format!("jump #{}", target.index()));
                items(arguments, ("(", ")"), &mut work);
            }
            Node::Assume { fact, values } => {
                let number =
                    |magnitude| luminus_structures::natural::to_decimal(copies.words(magnitude));
                let fact = match fact {
                    Fact::AtLeast(least) => format!("at least {}", number(least)),
                    Fact::AtMost(most) => format!("at most {}", number(most)),
                    Fact::Not(not) => format!("not {}", number(not)),
                    Fact::NoMoreThan => "no more than".to_owned(),
                    Fact::Below => "below".to_owned(),
                    Fact::Differ => "differ".to_owned(),
                    Fact::PowerOfTwo => "power of two".to_owned(),
                };
                out.push_str(&format!("assume {fact} "));
                items(values, ("(", ")"), &mut work);
            }
        }
    }
}
