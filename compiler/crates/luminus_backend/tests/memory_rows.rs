//! A read and a write of `memory.lus` move the bytes C does and no
//! other (`language/compilation.md`, Values): copies written by hand read
//! a value with `read` from an address a C function fills and gives, and
//! write it with `write` at an address C fills with a pattern; C then
//! writes the same value field by field into a buffer of the same
//! pattern, and every byte of the two buffers must agree, so a byte the
//! write should not touch, padding or the bytes of another constructor,
//! still holds the pattern. `read_at` and `write_at` do the same from one
//! cell of an array to another.
//!
//! The values are a record with padding; a record of `Unaligned` fields
//! at odd offsets, at an odd address; a variant of the tag shape in each
//! of its constructors; one of the niche shape, its held constructor and
//! each other, and `Option` of an address, whose `.None` is the null
//! address. A variant with no tag is read and taken apart by its one
//! constructor, and written as the constructor its copy says it holds;
//! one whose copy says none is moved whole, each field of each member of
//! the union, in each of its constructors. The
//! accesses of `Unaligned` fields are at alignment 1. A write through a
//! layout planted wrong is seen to fail. The lanes of a vector loaded
//! and stored by `simd.lus` move the cells C's `memcpy` does.

mod clang;
mod written;

use clang::printed;
use luminus_backend::lower::NotLowered;
use luminus_copies::{
    CType, FieldAt, Layout, Machine, Node, Prototype, Row, Shape, Slot, TypeArgument,
};
use luminus_structures::Id;
use std::fmt::Write as _;
use written::{Written, int, row};

/// The slots each check binds: the source address, the result of the
/// read, the value, the target address, and a field and a match of a
/// value with no tag.
const SLOTS: u32 = 6;

/// The C bytes each buffer holds, and the pattern C fills it with first.
const BUFFER: usize = 128;

/// A value of a type at a layout, and the C that writes it field by
/// field at `v`, a pointer to its C type.
struct Check {
    name: &'static str,
    layout: Id<Layout>,
    c_type: &'static str,
    fill: &'static str,
    /// Where the value stands from the start of its buffer.
    offset: usize,
    /// Whether it is read from cell 1 of an array and written to cell 2.
    at_index: bool,
    /// The C type of the one field a value with no tag is taken apart to,
    /// where it is not written back.
    taken: Option<&'static str>,
    /// Of a value moved whole, the C that copies it from `s` to `v`, in
    /// place of `fill`, where C writes what the value holds.
    copied: Option<&'static str>,
}

/// The C types of the checks.
const C_TYPES: &str = "\
typedef struct { uint8_t a; uint64_t b; uint16_t c; } padded;
typedef struct __attribute__((packed)) { uint8_t a; uint32_t b; uint64_t c; uint8_t d; } unaligned;
typedef struct { uint8_t tag; union { struct { uint32_t x; } a; struct { uint64_t y; uint8_t z; } b; } u; } tagged;
typedef struct { uint32_t w; uint8_t n; } niche;
typedef struct { void *p; } pointer;
typedef union { uint32_t x; uint64_t y; } untagged;
typedef union { struct { uint64_t x; } a; struct { uint64_t y; uint32_t z; } b; } spread;
static uint64_t pointed;
";

/// The layouts of the checks.
struct Layouts {
    padded: Id<Layout>,
    unaligned: Id<Layout>,
    tagged: Id<Layout>,
    niche: Id<Layout>,
    pointer: Id<Layout>,
    untagged: Id<Layout>,
    /// A variant with no tag whose leaves share no byte at two types.
    spread: Id<Layout>,
    u32: Id<Layout>,
    address: Id<Layout>,
    /// The tagged layout with its records at 4 in place of 8.
    planted: Id<Layout>,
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

fn layouts(written: &mut Written) -> Layouts {
    let number = |bytes| Machine::Integer {
        bytes,
        signed: false,
    };
    let u8 = scalar(written, number(1), 1);
    let u16 = scalar(written, number(2), 2);
    let u32 = scalar(written, number(4), 4);
    let u64 = scalar(written, number(8), 8);
    let address = scalar(written, Machine::Address, 8);
    let padded = record(written, &[(0, u8), (8, u64), (16, u16)], 24, 8);
    let loose = |written: &mut Written, inner| {
        written
            .copies
            .layouts_mut()
            .write(Shape::Unaligned { inner })
    };
    let loose32 = loose(written, u32);
    let loose64 = loose(written, u64);
    let unaligned = record(
        written,
        &[(0, u8), (1, loose32), (5, loose64), (13, u8)],
        14,
        1,
    );
    let first = record(written, &[(0, u32)], 4, 4);
    let second = record(written, &[(0, u64), (8, u8)], 16, 8);
    let none = record(written, &[], 0, 1);
    let tagged_at = |written: &mut Written, start| {
        written.copies.layouts_mut().write(Shape::Tagged {
            records: &[first, second, none],
            tag: 1,
            start,
            size: start + 16,
            align: 8,
        })
    };
    let tagged = tagged_at(written, 8);
    let planted = tagged_at(written, 4);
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
    let some = record(written, &[(0, address)], 8, 8);
    let pointer = written.copies.layouts_mut().write(Shape::Niche {
        records: &[none, some],
        held: 1,
        at: 0,
        width: 8,
        low: 0,
        size: 8,
        align: 8,
    });
    let wide = record(written, &[(0, u64)], 8, 8);
    let untagged = written.copies.layouts_mut().write(Shape::Untagged {
        records: &[first, wide],
        size: 8,
        align: 8,
    });
    let pair = record(written, &[(0, u64), (8, u32)], 16, 8);
    let spread = written.copies.layouts_mut().write(Shape::Untagged {
        records: &[wide, pair],
        size: 16,
        align: 8,
    });
    Layouts {
        padded,
        unaligned,
        tagged,
        niche,
        pointer,
        untagged,
        spread,
        u32,
        address,
        planted,
    }
}

fn checks(layouts: &Layouts) -> Vec<Check> {
    let check = |name, layout, c_type, fill| Check {
        name,
        layout,
        c_type,
        fill,
        offset: 0,
        at_index: false,
        taken: None,
        copied: None,
    };
    vec![
        check(
            "padded",
            layouts.padded,
            "padded",
            "v->a = 0x81; v->b = 0x0102030405060708ULL; v->c = 0xfedc;",
        ),
        Check {
            at_index: true,
            ..check(
                "padded at an index",
                layouts.padded,
                "padded",
                "v->a = 0x7f; v->b = 0x8877665544332211ULL; v->c = 0x1234;",
            )
        },
        Check {
            offset: 1,
            ..check(
                "unaligned",
                layouts.unaligned,
                "unaligned",
                "v->a = 0x11; v->b = 0x22334455; v->c = 0x66778899aabbccddULL; v->d = 0xee;",
            )
        },
        check(
            "tagged, first",
            layouts.tagged,
            "tagged",
            "v->tag = 0; v->u.a.x = 0xdeadbeef;",
        ),
        check(
            "tagged, second",
            layouts.tagged,
            "tagged",
            "v->tag = 1; v->u.b.y = 0x0123456789abcdefULL; v->u.b.z = 0x42;",
        ),
        check("tagged, third", layouts.tagged, "tagged", "v->tag = 2;"),
        Check {
            at_index: true,
            ..check(
                "tagged at an index",
                layouts.tagged,
                "tagged",
                "v->tag = 1; v->u.b.y = 7; v->u.b.z = 9;",
            )
        },
        check(
            "niche, held",
            layouts.niche,
            "niche",
            "v->w = 0xcafef00d; v->n = 199;",
        ),
        check(
            "niche, first other",
            layouts.niche,
            "niche",
            "((uint8_t *)v)[4] = 254;",
        ),
        check(
            "niche, second other",
            layouts.niche,
            "niche",
            "((uint8_t *)v)[4] = 255;",
        ),
        check("pointer, none", layouts.pointer, "pointer", "v->p = 0;"),
        check(
            "pointer, some",
            layouts.pointer,
            "pointer",
            "v->p = &pointed;",
        ),
        Check {
            taken: Some("uint32_t"),
            ..check(
                "untagged",
                layouts.untagged,
                "untagged",
                "v->x = 0x5a5aa5a5;",
            )
        },
        Check {
            copied: Some(SPREAD_COPIED),
            ..check(
                "spread, first",
                layouts.spread,
                "spread",
                "v->a.x = 0x1122334455667788ULL;",
            )
        },
        Check {
            copied: Some(SPREAD_COPIED),
            ..check(
                "spread, second",
                layouts.spread,
                "spread",
                "v->b.y = 0x0102030405060708ULL; v->b.z = 0x99aabbcc;",
            )
        },
    ]
}

/// C's copy of `spread` member by member, field by field: the bytes of
/// a member the value does not hold are copied as whatever they are.
const SPREAD_COPIED: &str = "v->a.x = s->a.x; v->b.y = s->b.y; v->b.z = s->b.z;";

/// The C that fills each source and target, and checks each.
fn c_checks(checks: &[Check]) -> String {
    let mut c = format!(
        "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n{C_TYPES}\
         static int checked, failed;\n\
         __attribute__((destructor)) static void counted(void) {{ printf(\"%d checked, %d failed\\n\", checked, failed); }}\n"
    );
    for (index, check) in checks.iter().enumerate() {
        let (from, to) = if check.at_index {
            ("sizeof(T)", "2 * sizeof(T)")
        } else {
            ("0", "0")
        };
        // What the target must hold: the value as C writes it, or the
        // value C copies whole from the source.
        let expected = match check.copied {
            Some(copied) => format!(
                "{{ T *v = (T *)(expected_{index} + {offset} + {to}); \
                 const T *s = (const T *)(source_{index} + {offset} + {from}); {copied} }}",
                offset = check.offset,
            ),
            None => format!(
                "fill_{index}(expected_{index} + {offset} + {to});",
                offset = check.offset
            ),
        };
        let _ = writeln!(
            c,
            "#define T {c_type}\n\
             static unsigned char source_{index}[{BUFFER}] __attribute__((aligned(16)));\n\
             static unsigned char target_{index}[{BUFFER}] __attribute__((aligned(16)));\n\
             static unsigned char expected_{index}[{BUFFER}] __attribute__((aligned(16)));\n\
             static void fill_{index}(unsigned char *at) {{ T *v = (T *)at; {fill} }}\n\
             void *source_at_{index}(void) {{ memset(source_{index}, 0x55, {BUFFER}); \
             fill_{index}(source_{index} + {offset} + {from}); return source_{index} + {offset}; }}\n\
             void *target_at_{index}(void) {{ memset(target_{index}, 0xaa, {BUFFER}); return target_{index} + {offset}; }}\n\
             void check_{index}(void) {{ memset(expected_{index}, 0xaa, {BUFFER}); \
             {expected} checked++; \
             for (int b = 0; b < {BUFFER}; b++) if (target_{index}[b] != expected_{index}[b]) {{ failed++; \
             printf(\"{name}: byte %d is %02x where C has %02x\\n\", b, target_{index}[b], expected_{index}[b]); break; }} }}\n\
             #undef T",
            c_type = check.c_type,
            fill = check.fill,
            offset = check.offset,
            name = check.name,
        );
        if let Some(taken) = check.taken {
            let _ = writeln!(
                c,
                "void taken_{index}({taken} got) {{ {taken} want = *({taken} *)(source_at_{index}()); checked++; \
                 if (got != want) {{ failed++; printf(\"{name}: took %llx where C has %llx\\n\", \
                 (unsigned long long)got, (unsigned long long)want); }} }}",
                name = check.name,
            );
        }
    }
    c
}

/// The C type a prototype names where the lowering reads the layout of
/// the `Type` argument in its place: any, as the walk of copies would
/// write it, since no C function is called.
fn value_type() -> CType {
    CType::Record(vec![int(1, false)])
}

/// `main`, which reads each value and writes it back, or takes apart one
/// with no tag. `planted` writes the tagged values through the layout
/// planted wrong.
fn program(
    planted: bool,
    only: Option<&str>,
) -> Result<luminus_backend::code::Program, NotLowered> {
    let mut written = Written::new();
    let layouts = layouts(&mut written);
    let checks: Vec<Check> = checks(&layouts)
        .into_iter()
        .filter(|check| only.is_none_or(|only| check.name == only))
        .collect();
    let symbol = |name: &str| Some(luminus_copies::Implementation::Symbol(name.into()));
    let gives_address = Some(Prototype::new(Vec::new(), None, Some(CType::Address)));
    let mut statements = Vec::new();
    let mut frame = Vec::new();
    for (index, check) in checks.iter().enumerate() {
        let source = written.declared(symbol(&format!("source_at_{index}")), gives_address.clone());
        let target = written.declared(symbol(&format!("target_at_{index}")), gives_address.clone());
        let checker = written.declared(
            symbol(&format!("check_{index}")),
            Some(Prototype::new(Vec::new(), None, None)),
        );
        let written_layout = if planted && check.layout == layouts.tagged {
            layouts.planted
        } else {
            check.layout
        };
        let at = |layout| {
            [TypeArgument {
                binder: 0,
                layout: Some(layout),
                held: Vec::new(),
            }]
        };
        let (read, write) = if check.at_index {
            (
                written.typed(
                    row(Row::ReadAt),
                    Some(Prototype::new(
                        vec![CType::Address, int(8, false)],
                        None,
                        Some(value_type()),
                    )),
                    (&[2, 5], &[]),
                    &at(check.layout),
                ),
                written.typed(
                    row(Row::WriteAt),
                    Some(Prototype::new(
                        vec![CType::Address, int(8, false), value_type()],
                        None,
                        None,
                    )),
                    (&[2, 4, 8], &[]),
                    &at(written_layout),
                ),
            )
        } else {
            (
                written.typed(
                    row(Row::Read),
                    Some(Prototype::new(
                        vec![CType::Address],
                        None,
                        Some(value_type()),
                    )),
                    (&[1], &[]),
                    &at(check.layout),
                ),
                written.typed(
                    row(Row::Write),
                    Some(Prototype::new(
                        vec![CType::Address, value_type()],
                        None,
                        None,
                    )),
                    (&[1, 3], &[]),
                    &at(written_layout),
                ),
            )
        };
        let base = u32::try_from(index).expect("few checks") * SLOTS;
        let slot = |place: u32| Slot(base + place);
        let (size, align) = written.copies.layouts().size_and_align(check.layout);
        let result = record(&mut written, &[(0, check.layout)], size, align);
        frame.extend([
            Some(layouts.address),
            Some(result),
            Some(check.layout),
            Some(layouts.address),
            Some(layouts.u32),
            Some(layouts.u32),
        ]);
        statements.push((Some(slot(0)), written.call(source, &[])));
        // The arguments at the places of the binders of `memory.lus`,
        // each erased but the address, the index and the value.
        let local = |written: &mut Written, place| written.copies.node(Node::Local(slot(place)));
        let mut arguments = Vec::new();
        let erased = |written: &mut Written, count: usize, into: &mut Vec<Id<Node>>| {
            for _ in 0..count {
                into.push(written.erased());
            }
        };
        if check.at_index {
            erased(&mut written, 2, &mut arguments);
            arguments.push(local(&mut written, 0));
            erased(&mut written, 2, &mut arguments);
            arguments.push(written.number(false, &[1]));
            erased(&mut written, 3, &mut arguments);
        } else {
            erased(&mut written, 1, &mut arguments);
            arguments.push(local(&mut written, 0));
            erased(&mut written, 4, &mut arguments);
        }
        statements.push((Some(slot(1)), written.call(read, &arguments)));
        let got = local(&mut written, 1);
        let value = written.copies.node(Node::Field {
            value: got,
            field: 0,
        });
        statements.push((Some(slot(2)), value));
        if check.taken.is_some() {
            let field = local(&mut written, 4);
            let fields = written.copies.list(&[field]);
            let body = local(&mut written, 4);
            let arm = written.copies.node(Node::Arm {
                constructor: Some(0),
                fields,
                body,
            });
            let arms = written.copies.list(&[arm]);
            let scrutinee = local(&mut written, 2);
            let taken = written.copies.node(Node::Match { scrutinee, arms });
            statements.push((Some(slot(5)), taken));
            let taker = written.declared(
                symbol(&format!("taken_{index}")),
                Some(Prototype::new(vec![int(4, false)], None, None)),
            );
            let taken = local(&mut written, 5);
            statements.push((None, written.call(taker, &[taken])));
            continue;
        }
        statements.push((Some(slot(3)), written.call(target, &[])));
        let mut arguments = Vec::new();
        if check.at_index {
            erased(&mut written, 2, &mut arguments);
            arguments.push(local(&mut written, 3));
            erased(&mut written, 1, &mut arguments);
            arguments.push(written.number(false, &[2]));
            erased(&mut written, 3, &mut arguments);
        } else {
            erased(&mut written, 1, &mut arguments);
            arguments.push(local(&mut written, 3));
            erased(&mut written, 1, &mut arguments);
        }
        arguments.push(local(&mut written, 2));
        statements.push((None, written.call(write, &arguments)));
        statements.push((None, written.call(checker, &[])));
    }
    let slots = u32::try_from(frame.len()).expect("few slots");
    written.framed(&statements, slots, Some(&frame))
}

#[test]
fn each_read_and_write_moves_the_bytes_c_does_and_no_other() {
    let mut written = Written::new();
    let checks = checks(&layouts(&mut written));
    let program = program(false, None).expect("lowered");
    for printed in printed(
        "memory_rows",
        &program,
        &c_checks(&checks),
        &["-O0", "-O2"],
        true,
    ) {
        assert_eq!(printed, format!("{} checked, 0 failed\n", checks.len()));
    }
}

/// A variant written through a layout whose records start at 4 in place
/// of 8 is seen.
#[test]
fn a_write_at_a_layout_planted_wrong_is_seen() {
    let mut written = Written::new();
    let checks = checks(&layouts(&mut written));
    let program = program(true, None).expect("lowered");
    for printed in printed(
        "memory_rows_planted",
        &program,
        &c_checks(&checks),
        &["-O0"],
        false,
    ) {
        assert!(
            !printed.ends_with(" 0 failed\n"),
            "a variant written at the wrong offsets passed:\n{printed}"
        );
    }
}

/// Each access of the record of `Unaligned` fields is at alignment 1.
#[test]
fn an_unaligned_field_is_accessed_at_alignment_one() {
    let program = program(false, Some("unaligned")).expect("lowered");
    let host = luminus_target::Target::host().unwrap_or(luminus_target::Target::ALL[0]);
    let text =
        luminus_backend::llvm::llvm_text(&program, host, luminus_backend::llvm::Facts::Written)
            .expect("emitted");
    let accesses: Vec<&str> = text
        .lines()
        .filter(|line| line.contains(" load i") || line.trim_start().starts_with("store i"))
        .collect();
    assert_eq!(accesses.len(), 8, "{text}");
    for access in accesses {
        assert!(access.ends_with(", align 1"), "{access}");
    }
}

/// A write of a value with no tag at a type whose copy says which
/// constructor it holds, and at one whose copy does not.
fn untagged_write(held: Vec<u32>) -> Result<luminus_backend::code::Program, NotLowered> {
    let mut written = Written::new();
    let layouts = layouts(&mut written);
    let write = written.typed(
        row(Row::Write),
        Some(Prototype::new(
            vec![CType::Address, value_type()],
            None,
            None,
        )),
        (&[1, 3], &[]),
        &[TypeArgument {
            binder: 0,
            layout: Some(layouts.untagged),
            held,
        }],
    );
    let symbol = Some(luminus_copies::Implementation::Symbol(
        b"somewhere".to_vec(),
    ));
    let somewhere = written.declared(
        symbol,
        Some(Prototype::new(Vec::new(), None, Some(CType::Address))),
    );
    let address = written.call(somewhere, &[]);
    let x = written.number(false, &[3]);
    let fields = written.copies.list(&[x]);
    let value = written.copies.node(Node::Constructed {
        constructor: 0,
        fields,
    });
    let erased = [written.erased(), written.erased()];
    let call = written.call(write, &[erased[0], address, erased[1], value]);
    written.framed(&[(None, call)], 0, None)
}

/// A value with no tag is written as the record of the constructor its
/// copy says it holds, as C's `u.x = 3` of the union stores its four
/// bytes and no other. Where the copy does not say, it is moved whole, as
/// C copies the union: its `uint32_t` and its `uint64_t` share four bytes,
/// so the value is its block, and its eight bytes are copied once.
#[test]
fn a_value_with_no_tag_is_written_as_the_constructor_it_holds() {
    let host = luminus_target::Target::host().unwrap_or(luminus_target::Target::ALL[0]);
    let text_of = |held| {
        let program = untagged_write(held).expect("lowered");
        luminus_backend::llvm::llvm_text(&program, host, luminus_backend::llvm::Facts::Written)
            .expect("emitted")
    };
    // The writes into the address `somewhere` gives.
    let writes = |text: &str| -> Vec<String> {
        let target = text
            .lines()
            .find_map(|line| line.trim().strip_suffix(" = call ptr @\"somewhere\"()"))
            .expect("the address is given")
            .to_owned();
        text.lines()
            .map(str::trim)
            .filter(|line| {
                line.starts_with("store ") && line.contains(&format!("ptr {target},"))
                    || line.contains("llvm.memcpy") && line.contains(&format!("{target},"))
            })
            .map(str::to_owned)
            .collect()
    };
    let told = text_of(vec![0]);
    let stores = writes(&told);
    assert_eq!(stores.len(), 1, "{told}");
    assert!(stores[0].starts_with("store i32 "), "{told}");
    let whole = text_of(Vec::new());
    let copies = writes(&whole);
    assert_eq!(copies.len(), 1, "{whole}");
    assert!(
        copies[0].contains("llvm.memcpy") && copies[0].contains("i64 8,"),
        "{whole}"
    );
}

/// The lanes of a vector of four `u32` loaded from the cells of an array
/// at an index on and stored at another, each at the alignment of a lane
/// or of the vector, move the bytes C's `memcpy` of the same cells does.
#[test]
fn the_lanes_of_a_vector_are_loaded_and_stored_as_c_moves_their_cells() {
    let mut written = Written::new();
    let lanes = CType::Vector {
        lane_bytes: 4,
        count: 4,
        signed: false,
    };
    let vector = written.copies.layouts_mut().write(Shape::Scalar {
        machine: Machine::Vector {
            lane_bytes: 4,
            count: 4,
            signed: false,
        },
        size: 16,
        align: 16,
    });
    let loaded = record(&mut written, &[(0, vector)], 16, 16);
    let address = scalar(&mut written, Machine::Address, 8);
    let keys = [0, 1, 2];
    let loader = |written: &mut Written, which| {
        written.typed(
            row(which),
            Some(Prototype::new(
                vec![CType::Address, int(8, false)],
                None,
                Some(CType::Record(vec![lanes.clone()])),
            )),
            (&[4, 7], &keys),
            &[],
        )
    };
    let storer = |written: &mut Written, which| {
        written.typed(
            row(which),
            Some(Prototype::new(
                vec![CType::Address, int(8, false), lanes.clone()],
                None,
                None,
            )),
            (&[4, 6, 7], &keys),
            &[],
        )
    };
    let load = loader(&mut written, Row::LoadLanes);
    let load_aligned = loader(&mut written, Row::LoadLanesAligned);
    let store = storer(&mut written, Row::StoreLanes);
    let store_aligned = storer(&mut written, Row::StoreLanesAligned);
    let symbol = |name: &str| Some(luminus_copies::Implementation::Symbol(name.into()));
    let gives_address = Some(Prototype::new(Vec::new(), None, Some(CType::Address)));
    let source = written.declared(symbol("lane_source"), gives_address.clone());
    let target = written.declared(symbol("lane_target"), gives_address);
    let checker = written.declared(
        symbol("lanes_checked"),
        Some(Prototype::new(Vec::new(), None, None)),
    );
    let local = |written: &mut Written, slot| written.copies.node(Node::Local(Slot(slot)));
    // The keys `sign`, `width` and `lanes`, then the binders of `simd.lus`.
    let keyed = |written: &mut Written| -> Vec<Id<Node>> {
        (0..3)
            .map(|constructor| {
                let fields = written.copies.list(&[]);
                written.copies.node(Node::Constructed {
                    constructor,
                    fields,
                })
            })
            .collect()
    };
    let mut statements = vec![
        (Some(Slot(0)), written.call(source, &[])),
        (Some(Slot(1)), written.call(target, &[])),
    ];
    // From cell 1, at a lane's alignment, to cell 4 at the vector's; from
    // cell 8 at the vector's to cell 3 at a lane's.
    for (slot, (from, read), (to, wrote)) in [
        (2, (1, load), (4, store_aligned)),
        (4, (8, load_aligned), (3, store)),
    ] {
        let mut arguments = keyed(&mut written);
        arguments.push(written.erased());
        arguments.push(local(&mut written, 0));
        arguments.push(written.erased());
        arguments.push(written.erased());
        arguments.push(written.number(false, &[from]));
        let call = written.call(read, &arguments);
        statements.push((Some(Slot(slot)), call));
        let got = local(&mut written, slot);
        let value = written.copies.node(Node::Field {
            value: got,
            field: 0,
        });
        statements.push((Some(Slot(slot + 1)), value));
        let mut arguments = keyed(&mut written);
        arguments.push(written.erased());
        arguments.push(local(&mut written, 1));
        arguments.push(written.erased());
        arguments.push(written.number(false, &[to]));
        arguments.push(local(&mut written, slot + 1));
        statements.push((None, written.call(wrote, &arguments)));
    }
    statements.push((None, written.call(checker, &[])));
    let frame = [
        Some(address),
        Some(address),
        Some(loaded),
        Some(vector),
        Some(loaded),
        Some(vector),
    ];
    let program = written
        .framed(&statements, 6, Some(&frame))
        .expect("lowered");
    let c = "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n\
        static uint32_t source[16] __attribute__((aligned(16)));\n\
        static uint32_t target[16] __attribute__((aligned(16)));\n\
        void *lane_source(void) { for (int i = 0; i < 16; i++) source[i] = 0x01010101u * (uint32_t)(i + 1); return source; }\n\
        void *lane_target(void) { memset(target, 0xaa, sizeof target); return target; }\n\
        void lanes_checked(void) { uint32_t expected[16]; memset(expected, 0xaa, sizeof expected); \
        memcpy(expected + 4, source + 1, 16); memcpy(expected + 3, source + 8, 16); \
        printf(\"%s\\n\", memcmp(expected, target, sizeof target) == 0 ? \"same\" : \"different\"); }\n";
    for printed in printed("lane_rows", &program, c, &["-O0", "-O2"], true) {
        assert_eq!(printed, "same\n");
    }
}
