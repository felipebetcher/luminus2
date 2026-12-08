//! The lowering of erased copies written by hand: `main` with calls of
//! rows and of C symbols becomes the code form, verified, and each form
//! not lowered yet is refused by its form, never skipped.

mod written;

use luminus_backend::code::text_of_program;
use luminus_backend::lower::{Form, NotLowered, lower};
use luminus_copies::{CType, Callee, Declared, Implementation, Node, Prototype, Row, Slot};
use luminus_structures::Id;
use written::{Written, int, row};

/// The address of a text, as `text_address` of its bytes.
fn text_of(written: &mut Written, text_address: Id<Declared>, text: &[u8]) -> Id<Node> {
    let bytes: Vec<Id<Node>> = text
        .iter()
        .map(|&byte| written.number(false, &[u32::from(byte)]))
        .collect();
    let items = written.copies.list(&bytes);
    let items = written.copies.node(Node::Items(items));
    written.call(text_address, &[items])
}

/// A call of `puts` as the library declares it: the text the third of its
/// six binders, the others erased.
fn call_puts(written: &mut Written, puts: Id<Declared>, text: Id<Node>) -> Id<Node> {
    let mut arguments: Vec<Id<Node>> = (0..6).map(|_| written.erased()).collect();
    arguments[2] = text;
    written.call(puts, &arguments)
}

/// The text of the program `main` of these statements lowers to.
fn lowered(
    written: Written,
    statements: &[(Option<Slot>, Id<Node>)],
    slots: u32,
) -> Result<String, NotLowered> {
    written
        .main(statements, slots)
        .map(|program| text_of_program(&program))
}

#[test]
fn main_that_says_hello_twice_lays_one_datum() {
    let mut written = Written::new();
    let text_address = written.declared(row(Row::TextAddress), None);
    let puts = written.declared(
        row(Row::Puts),
        Some(Prototype::new(vec![CType::Address], None, None)),
    );
    let calls: Vec<(Option<Slot>, Id<Node>)> = ["hello", "world", "hello"]
        .iter()
        .map(|text| {
            let text = text_of(&mut written, text_address, text.as_bytes());
            (None, call_puts(&mut written, puts, text))
        })
        .collect();
    let text = lowered(written, &calls, 0).expect("lowered");
    assert_eq!(
        text,
        "symbol puts(address) -> (i32)\n\
         data d0 = \"hello\\x00\"\n\
         data d1 = \"world\\x00\"\n\
         \n\
         function main() -> (i32) c {\n\
         b0():\n  \
           v0 = address of d0\n  \
           v1 = call symbol puts(v0)\n  \
           v2 = address of d1\n  \
           v3 = call symbol puts(v2)\n  \
           v4 = address of d0\n  \
           v5 = call symbol puts(v4)\n  \
           v6 = constant i32 0\n  \
           return v6\n\
         }\n"
    );
}

/// A C function's numbers take the width of the parameter each fills, a
/// negative one in two's complement, and its result bound to a slot is
/// what a later read of the slot gives.
#[test]
fn a_c_call_takes_its_numbers_at_their_parameters_widths() {
    let mut written = Written::new();
    let prototype = Prototype::new(vec![int(1, true), int(8, false)], None, Some(int(4, true)));
    let mix = written.declared(
        Some(Implementation::Symbol(b"mix".to_vec())),
        Some(prototype),
    );
    let minus_one = written.number(true, &[1]);
    let large = written.number(false, &[0, 1]);
    let first = written.call(mix, &[minus_one, large]);
    let slot = written.copies.node(Node::Local(Slot(0)));
    let byte = written.number(false, &[7]);
    let widen = written.declared(
        Some(Implementation::Symbol(b"widen".to_vec())),
        Some(Prototype::new(
            vec![int(4, true), int(2, false)],
            None,
            None,
        )),
    );
    let second = written.call(widen, &[slot, byte]);
    let text = lowered(written, &[(Some(Slot(0)), first), (None, second)], 1).expect("lowered");
    assert_eq!(
        text,
        "symbol mix(i8, i64) -> (i32)\n\
         symbol widen(i32, i16) -> ()\n\
         \n\
         function main() -> (i32) c {\n\
         b0():\n  \
           v0 = constant i8 255\n  \
           v1 = constant i64 4294967296\n  \
           v2 = call symbol mix(v0, v1)\n  \
           v3 = constant i16 7\n  \
           call symbol widen(v2, v3)\n  \
           v4 = constant i32 0\n  \
           return v4\n\
         }\n"
    );
}

/// The form a `main` that runs one statement is refused for.
fn refused(statement: impl FnOnce(&mut Written) -> Id<Node>) -> Form {
    let mut written = Written::new();
    let node = statement(&mut written);
    match lowered(written, &[(None, node)], 0) {
        Err(NotLowered::Waits { form, .. }) => form,
        other => panic!("not refused by its form: {other:?}"),
    }
}

#[test]
fn each_form_not_lowered_yet_is_refused_by_its_form() {
    assert_eq!(
        refused(|written| written.copies.node(Node::Unwritten)),
        Form::Unwritten
    );
    assert_eq!(
        refused(|written| written.number(false, &[1])),
        Form::NumberOfNoWidth
    );
    assert_eq!(
        refused(|written| {
            let list = written.copies.list(&[]);
            written.copies.node(Node::Tuple(list))
        }),
        Form::Record
    );
    assert_eq!(
        refused(|written| {
            let main = written.copies.declare_copy(None);
            let arguments = written.copies.list(&[]);
            written.copies.node(Node::Call {
                callee: Callee::Copy(main),
                arguments,
            })
        }),
        Form::CallOfCopy
    );
    assert_eq!(
        refused(|written| {
            let list = written.copies.list(&[]);
            written.copies.node(Node::Items(list))
        }),
        Form::Memory
    );
    assert_eq!(
        refused(|written| {
            let declared = written.declared(None, None);
            written.call(declared, &[])
        }),
        Form::NoRow
    );
    assert_eq!(
        refused(|written| {
            let exit = written.declared(row(Row::Exit), None);
            let status = written.number(false, &[3]);
            written.call(exit, &[status])
        }),
        Form::Exit
    );
    assert_eq!(
        refused(|written| {
            let declared = written.declared(Some(Implementation::Symbol(b"f".to_vec())), None);
            written.call(declared, &[])
        }),
        Form::NoPrototype
    );
    assert_eq!(
        refused(|written| {
            let prototype = Prototype::new(vec![int(4, true)], None, None);
            let declared =
                written.declared(Some(Implementation::Symbol(b"f".to_vec())), Some(prototype));
            written.call(declared, &[])
        }),
        Form::ArgumentsUnpaired
    );
    assert_eq!(
        refused(|written| {
            let text_address = written.declared(row(Row::TextAddress), None);
            let erased = written.erased();
            let repeated = {
                let count = written.copies.magnitude(&[2]);
                written.copies.node(Node::Repeated {
                    item: erased,
                    count,
                })
            };
            written.call(text_address, &[repeated])
        }),
        Form::TextNotBytes
    );
}

/// A statement other than a bind ends the sequence where it stands, and
/// is refused by its form too.
#[test]
fn a_statement_that_is_no_bind_is_refused_by_its_form() {
    let mut written = Written::new();
    let function = written.erased();
    let join = written.copies.node(Node::Join { function });
    let statements = written.copies.list(&[join]);
    let result = written.erased();
    let body = written.copies.node(Node::Sequence { statements, result });
    let main = written.copies.declare_copy(None);
    written.copies.write_body(main, (0, 0), body);
    let refused = lower(&written.copies, main, &written.implementations);
    assert_eq!(
        refused.map(|_| ()),
        Err(NotLowered::Waits {
            form: Form::Loop,
            declared: None
        })
    );
}

/// A row that is an instruction takes its last arguments as operands,
/// its keys and proofs left out, and carries the facts its text gives:
/// a sum that fits is `nuw` unsigned and `nsw` signed, a wrapping one
/// none, and a conversion that cuts what fits its target says so.
#[test]
fn a_row_takes_its_operands_and_carries_the_facts_of_its_text() {
    let mut written = Written::new();
    let key = |written: &mut Written, constructor| {
        let fields = written.copies.list(&[]);
        written.copies.node(Node::Constructed {
            constructor,
            fields,
        })
    };
    let mut statements = Vec::new();
    for (implementation, from, to) in [
        (Row::Sum, int(1, false), int(1, false)),
        (Row::Sum, int(4, true), int(4, true)),
        (Row::WrappingSum, int(4, true), int(4, true)),
        (Row::Convert, int(8, true), int(1, false)),
        (Row::Convert, int(2, false), int(8, true)),
    ] {
        let operands = if implementation == Row::Convert { 1 } else { 2 };
        let declared = written.declared(
            row(implementation),
            Some(Prototype::new(
                vec![from; operands],
                None,
                Some(CType::Record(vec![to])),
            )),
        );
        let mut arguments = vec![key(&mut written, 0), key(&mut written, 2)];
        for value in 0..operands {
            arguments.push(written.number(false, &[u32::try_from(value).expect("small") + 1]));
        }
        arguments.push(written.erased());
        statements.push((None, written.call(declared, &arguments)));
    }
    let text = lowered(written, &statements, 0).expect("lowered");
    assert_eq!(
        text,
        "\n\
         function main() -> (i32) c {\n\
         b0():\n  \
           v0 = constant i8 1\n  \
           v1 = constant i8 2\n  \
           v2 = sum nuw v0, v1\n  \
           v3 = constant i32 1\n  \
           v4 = constant i32 2\n  \
           v5 = sum nsw v3, v4\n  \
           v6 = constant i32 1\n  \
           v7 = constant i32 2\n  \
           v8 = sum v6, v7\n  \
           v9 = constant i64 1\n  \
           v10 = convert signed nuw v9 to i8\n  \
           v11 = constant i16 1\n  \
           v12 = convert v11 to i64\n  \
           v13 = constant i32 0\n  \
           return v13\n\
         }\n"
    );
}
