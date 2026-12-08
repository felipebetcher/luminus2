//! A static cell and a constant hold the bytes C gives their value
//! (`language/compilation.md`, Values): copies written by hand hold a
//! cell of each value below and take the address of the same value as a
//! constant, and `main` hands each address to C, which
//! writes the same value field by field into zeroed bytes and finds the
//! two alike, byte for byte, and the cell at the alignment of its type.
//!
//! The values are a record with padding; a record of `Unaligned` fields
//! at odd offsets; a variant of the tag shape in a constructor with
//! fields and in one with none; one of the niche shape, its held
//! constructor and one other; an array written as one item repeated; and
//! a negative number. A cell the program writes holds what it wrote,
//! and the address of a field is at the offset C gives it.

mod clang;
mod written;

use clang::printed;
use luminus_copies::{
    CType, Data, FieldAt, Layout, Machine, Node, Prototype, Row, Shape, TypeArgument,
};
use luminus_structures::Id;
use std::fmt::Write as _;
use written::{Written, int, row};

/// The C types of the checks.
const C_TYPES: &str = "\
typedef struct { uint8_t a; uint64_t b; uint16_t c; } padded;
typedef struct __attribute__((packed)) { uint8_t a; uint32_t b; uint64_t c; uint8_t d; } unaligned;
typedef struct { uint8_t tag; union { struct { uint32_t x; } a; struct { uint64_t y; uint8_t z; } b; } u; } tagged;
typedef struct { uint32_t w; uint8_t n; } niche;
typedef struct { uint16_t x[3]; } three;
typedef struct { int32_t x; } negative;
";

/// A value of a type at a layout, and the C that writes it field by
/// field at `v`, a pointer to its C type.
struct Check {
    name: &'static str,
    layout: Id<Layout>,
    value: Id<Node>,
    c_type: &'static str,
    fill: &'static str,
}

fn scalar(written: &mut Written, machine: Machine, size: u64) -> Id<Layout> {
    written.copies.layouts_mut().write(Shape::Scalar {
        machine,
        size,
        align: size,
    })
}

fn record(
    written: &mut Written,
    fields: &[(u64, Id<Layout>)],
    size: u64,
    align: u64,
) -> Id<Layout> {
    let fields: Vec<Option<FieldAt>> = fields
        .iter()
        .map(|&(offset, layout)| Some(FieldAt { offset, layout }))
        .collect();
    written.copies.layouts_mut().write(Shape::Record {
        fields: &fields,
        size,
        align,
    })
}

/// A number of at most 64 bits.
fn number(written: &mut Written, value: u64) -> Id<Node> {
    let low = u32::try_from(value & 0xffff_ffff).expect("a low word");
    let high = u32::try_from(value >> 32).expect("a high word");
    written.number(false, &[low, high])
}

fn tuple(written: &mut Written, values: &[u64]) -> Id<Node> {
    let fields: Vec<Id<Node>> = values.iter().map(|&value| number(written, value)).collect();
    let fields = written.copies.list(&fields);
    written.copies.node(Node::Tuple(fields))
}

fn constructed(written: &mut Written, constructor: u32, values: &[u64]) -> Id<Node> {
    let fields: Vec<Id<Node>> = values.iter().map(|&value| number(written, value)).collect();
    let fields = written.copies.list(&fields);
    written.copies.node(Node::Constructed {
        constructor,
        fields,
    })
}

// tidy(costless): the layouts and values of the checks, written once
fn checks(written: &mut Written) -> Vec<Check> {
    let number_of = |bytes, signed| Machine::Integer { bytes, signed };
    let u8 = scalar(written, number_of(1, false), 1);
    let u16 = scalar(written, number_of(2, false), 2);
    let u32 = scalar(written, number_of(4, false), 4);
    let i32 = scalar(written, number_of(4, true), 4);
    let u64 = scalar(written, number_of(8, false), 8);
    let padded = record(written, &[(0, u8), (8, u64), (16, u16)], 24, 8);
    let loose32 = written
        .copies
        .layouts_mut()
        .write(Shape::Unaligned { inner: u32 });
    let loose64 = written
        .copies
        .layouts_mut()
        .write(Shape::Unaligned { inner: u64 });
    let unaligned = record(
        written,
        &[(0, u8), (1, loose32), (5, loose64), (13, u8)],
        14,
        1,
    );
    let first = record(written, &[(0, u32)], 4, 4);
    let second = record(written, &[(0, u64), (8, u8)], 16, 8);
    let none = record(written, &[], 0, 1);
    let tagged = written.copies.layouts_mut().write(Shape::Tagged {
        records: &[first, second, none],
        tag: 1,
        start: 8,
        size: 24,
        align: 8,
    });
    let held = record(written, &[(0, u32), (4, u8)], 8, 4);
    let niche = written.copies.layouts_mut().write(Shape::Niche {
        records: &[held, none, none],
        held: 0,
        at: 4,
        width: 1,
        low: 254,
        size: 8,
        align: 4,
    });
    let three = written.copies.layouts_mut().write(Shape::Array {
        element: u16,
        count: 3,
    });
    let negative = record(written, &[(0, i32)], 4, 4);
    let item = number(written, 0x1234);
    let repeated = written.copies.magnitude(&[3]);
    let repeated = written.copies.node(Node::Repeated {
        item,
        count: repeated,
    });
    let minus_two = written.number(true, &[2]);
    let minus_two = written.copies.list(&[minus_two]);
    let minus_two = written.copies.node(Node::Tuple(minus_two));
    vec![
        Check {
            name: "padded",
            layout: padded,
            value: tuple(written, &[0x81, 0x0102_0304_0506_0708, 0xfedc]),
            c_type: "padded",
            fill: "v->a = 0x81; v->b = 0x0102030405060708ULL; v->c = 0xfedc;",
        },
        Check {
            name: "unaligned",
            layout: unaligned,
            value: tuple(written, &[0x11, 0x2233_4455, 0x6677_8899_aabb_ccdd, 0xee]),
            c_type: "unaligned",
            fill: "v->a = 0x11; v->b = 0x22334455; v->c = 0x66778899aabbccddULL; v->d = 0xee;",
        },
        Check {
            name: "tagged, second",
            layout: tagged,
            value: constructed(written, 1, &[0x0123_4567_89ab_cdef, 0x42]),
            c_type: "tagged",
            fill: "v->tag = 1; v->u.b.y = 0x0123456789abcdefULL; v->u.b.z = 0x42;",
        },
        Check {
            name: "tagged, third",
            layout: tagged,
            value: constructed(written, 2, &[]),
            c_type: "tagged",
            fill: "v->tag = 2;",
        },
        Check {
            name: "niche, held",
            layout: niche,
            value: constructed(written, 0, &[0xcafe_f00d, 199]),
            c_type: "niche",
            fill: "v->w = 0xcafef00d; v->n = 199;",
        },
        Check {
            name: "niche, second other",
            layout: niche,
            value: constructed(written, 2, &[]),
            c_type: "niche",
            fill: "((uint8_t *)v)[4] = 255;",
        },
        Check {
            name: "repeated",
            layout: three,
            value: repeated,
            c_type: "three",
            fill: "v->x[0] = 0x1234; v->x[1] = 0x1234; v->x[2] = 0x1234;",
        },
        Check {
            name: "negative",
            layout: negative,
            value: minus_two,
            c_type: "negative",
            fill: "v->x = -2;",
        },
    ]
}

/// The C that checks each cell.
fn c_checks(checks: &[Check]) -> String {
    let mut c = format!(
        "#include <stddef.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n{C_TYPES}\
         static int checked, failed;\n\
         __attribute__((destructor)) static void counted(void) {{ printf(\"%d checked, %d failed\\n\", checked, failed); }}\n"
    );
    for (index, check) in checks.iter().enumerate() {
        let _ = writeln!(
            c,
            "void check_{index}(unsigned char *at) {{ unsigned char expected[sizeof({c_type})]; \
             memset(expected, 0, sizeof expected); {c_type} *v = ({c_type} *)expected; {fill} checked++; \
             if ((uintptr_t)at % _Alignof({c_type}) != 0) {{ failed++; printf(\"{name}: misaligned\\n\"); }} \
             for (unsigned b = 0; b < sizeof expected; b++) if (at[b] != expected[b]) {{ failed++; \
             printf(\"{name}: byte %u is %02x where C has %02x\\n\", b, at[b], expected[b]); break; }} }}",
            c_type = check.c_type,
            fill = check.fill,
            name = check.name,
        );
    }
    c
}

#[test]
fn each_static_cell_holds_the_bytes_c_gives_its_value() {
    let mut written = Written::new();
    let checks = checks(&mut written);
    let mut statements = Vec::new();
    let mut cells = Vec::new();
    for (index, check) in checks.iter().enumerate() {
        let owner = written.owner();
        let cell = written.copies.data_symbol(Data {
            owner,
            layout: Some(check.layout),
            value: Some(check.value),
        });
        cells.push(cell);
        let checker = written.declared(
            Some(luminus_copies::Implementation::Symbol(
                format!("check_{index}").into(),
            )),
            Some(Prototype::new(vec![CType::Address], None, None)),
        );
        let address = written.copies.node(Node::Data(cell));
        statements.push((None, written.call(checker, &[address])));
        // The same value as a constant, in read-only data.
        let constant = written.typed(
            row(Row::ConstantAddress),
            None,
            (&[], &[1]),
            &[TypeArgument {
                binder: 0,
                layout: Some(check.layout),
                held: Vec::new(),
            }],
        );
        let erased = written.erased();
        let address = written.call(constant, &[erased, check.value]);
        statements.push((None, written.call(checker, &[address])));
    }
    // A cell of 5 the program writes 9 to, which C then reads.
    let word = scalar(
        &mut written,
        Machine::Integer {
            bytes: 8,
            signed: false,
        },
        8,
    );
    let five = number(&mut written, 5);
    let owner = written.owner();
    let cell = written.copies.data_symbol(Data {
        owner,
        layout: Some(word),
        value: Some(five),
    });
    let write = written.typed(
        row(Row::Write),
        Some(Prototype::new(
            vec![CType::Address, int(8, false)],
            None,
            None,
        )),
        (&[0, 1], &[]),
        &[TypeArgument {
            binder: 0,
            layout: Some(word),
            held: Vec::new(),
        }],
    );
    let address = written.copies.node(Node::Data(cell));
    let nine = number(&mut written, 9);
    statements.push((None, written.call(write, &[address, nine])));
    let reader = written.declared(
        Some(luminus_copies::Implementation::Symbol(b"written".to_vec())),
        Some(Prototype::new(vec![CType::Address], None, None)),
    );
    statements.push((None, written.call(reader, &[address])));
    // The address of a field: of a record, of a record of `Unaligned`
    // fields, and of the record of a constructor of a variant, each at the
    // offset C's `offsetof` gives.
    let fields = [
        (0, 0, 1, "offsetof(padded, b)"),
        (1, 0, 2, "offsetof(unaligned, c)"),
        (2, 1, 1, "offsetof(tagged, u.b.z)"),
    ];
    let mut c_fields = String::new();
    for (index, &(check, constructor, field, offset)) in fields.iter().enumerate() {
        let base = written.copies.node(Node::Data(cells[check]));
        let address = written.copies.node(Node::Data(cells[check]));
        let address = written.copies.node(Node::FieldAddress {
            address,
            constructor,
            field,
            cell: Some(checks[check].layout),
        });
        let checker = written.declared(
            Some(luminus_copies::Implementation::Symbol(
                format!("field_{index}").into(),
            )),
            Some(Prototype::new(
                vec![CType::Address, CType::Address],
                None,
                None,
            )),
        );
        statements.push((None, written.call(checker, &[base, address])));
        let _ = writeln!(
            c_fields,
            "void field_{index}(unsigned char *base, unsigned char *at) {{ checked++; \
             if (at != base + {offset}) {{ failed++; printf(\"{offset}: at %ld\\n\", (long)(at - base)); }} }}"
        );
    }
    let c = c_checks(&checks)
        + &c_fields
        + "void written(uint64_t *at) { checked++; if (*at != 9) { failed++; printf(\"the cell holds %llu\\n\", (unsigned long long)*at); } }\n";
    let program = written.framed(&statements, 0, None).expect("lowered");
    for printed in printed("static_cells", &program, &c, &["-O0", "-O2"], true) {
        assert_eq!(
            printed,
            format!(
                "{} checked, 0 failed\n",
                2 * checks.len() + 1 + fields.len()
            )
        );
    }
}
