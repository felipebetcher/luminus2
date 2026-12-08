//! The rows of `memory.lus` that call C do what its functions do
//! (`language/compilation.md`, Declared functions): copies written by
//! hand allocate an array of three cells of 24 bytes, which C fills;
//! resize it to five, and C finds the first 72 bytes kept; move two
//! cells one cell on, overlapping, as `memmove` does; copy the first
//! cell to the fourth with `copy_bytes` and freeze the four with
//! `freeze_bytes`, which keeps each byte that holds a number; step its address
//! by one byte with `with_address` and retype it, which C finds at the
//! addresses it expects, as `outer`; expose it and make it again from
//! its number; read the size and the alignment of its cells; resize it to no cell, which keeps a block; and
//! free it. An array whose bytes pass 2^64 is `.None`, the null address,
//! and one cell is allocated and freed.

mod clang;
mod written;

use clang::printed;
use luminus_copies::{CType, Layout, Machine, Node, Prototype, Row, Shape, Slot, TypeArgument};
use luminus_structures::Id;
use written::{Written, int, row};

/// The C that checks what each step left.
const C_CHECKS: &str = "\
#include <stdint.h>
#include <stdio.h>
static int checked, failed;
__attribute__((destructor)) static void counted(void) { printf(\"%d checked, %d failed\\n\", checked, failed); }
#define CHECK(holds, what) do { checked++; if (!(holds)) { failed++; printf(\"%s\\n\", what); } } while (0)
static unsigned char *block;
void filled(void *at) {
    CHECK(at != 0, \"three cells gave no block\");
    block = at;
    for (int b = 0; b < 72; b++) block[b] = (unsigned char)b;
}
void grown(void *at) {
    CHECK(at != 0, \"five cells gave no block\");
    block = at;
    int kept = 1;
    for (int b = 0; b < 72; b++) kept &= block[b] == b;
    CHECK(kept, \"the resize lost a byte\");
}
void *second_cell(void *at) { return (unsigned char *)at + 24; }
void moved(void) {
    int same = 1;
    for (int b = 0; b < 24; b++) same &= block[b] == b;
    for (int b = 0; b < 48; b++) same &= block[24 + b] == b;
    CHECK(same, \"the move is not memmove's\");
}
void *fourth_cell(void *at) { return (unsigned char *)at + 72; }
void copied(void) {
    int same = 1;
    for (int b = 0; b < 24; b++) same &= block[b] == b && block[72 + b] == b;
    for (int b = 0; b < 48; b++) same &= block[24 + b] == b;
    CHECK(same, \"the copy or the freeze is not C's\");
}
void exposed(uint64_t number, void *at) {
    CHECK(number == (uint64_t)(uintptr_t)block, \"expose is not the number of the address\");
    CHECK(at == block, \"from_exposed is not the address of the number\");
}
void measured(uint64_t size, uint64_t align) {
    CHECK(size == 24, \"size_word is not the size of the cell\");
    CHECK(align == 8, \"align_word is not the alignment of the cell\");
}
uint64_t number_past(void *at) { return (uint64_t)(uintptr_t)at + 1; }
void stepped(void *at) { CHECK(at == block + 1, \"with_address is not at the number\"); }
void retyped(void *at) { CHECK(at == block, \"retype moved the address\"); }
void kept(void *at) { CHECK(at != 0, \"a resize to no cell gave no block\"); }
void none(void *at) { CHECK(at == 0, \"a count past 2^64 bytes gave a block\"); }
void single(void *at) { CHECK(at != 0, \"one cell gave no block\"); }
";

/// A function of no row, which C defines, of these parameters and
/// result.
fn c_function(
    written: &mut Written,
    name: &str,
    parameters: Vec<CType>,
    result: Option<CType>,
) -> Id<luminus_copies::Declared> {
    written.declared(
        Some(luminus_copies::Implementation::Symbol(name.into())),
        Some(Prototype::new(parameters, None, result)),
    )
}

/// `main` of the steps the file's head names, at a record of 24 bytes.
fn program() -> luminus_backend::code::Program {
    let mut written = Written::new();
    let address = written.copies.layouts_mut().write(Shape::Scalar {
        machine: Machine::Address,
        size: 8,
        align: 8,
    });
    let word = written.copies.layouts_mut().write(Shape::Scalar {
        machine: Machine::Integer {
            bytes: 8,
            signed: false,
        },
        size: 8,
        align: 8,
    });
    let cell: Id<Layout> = written.copies.layouts_mut().write(Shape::Record {
        fields: &[
            Some(luminus_copies::FieldAt {
                offset: 0,
                layout: word,
            }),
            Some(luminus_copies::FieldAt {
                offset: 8,
                layout: word,
            }),
        ],
        size: 24,
        align: 8,
    });
    let u64 = int(8, false);
    let at = CType::Address;
    let typed = |written: &mut Written, which, parameters: Vec<CType>, result| {
        let binders: Vec<u32> = (0..).take(parameters.len()).collect();
        written.typed(
            row(which),
            Some(Prototype::new(parameters, None, result)),
            (&binders, &[]),
            &[TypeArgument {
                binder: 0,
                layout: Some(cell),
                held: Vec::new(),
            }],
        )
    };
    let allocate_array = typed(
        &mut written,
        Row::AllocateArray,
        vec![u64.clone()],
        Some(at.clone()),
    );
    let allocate = typed(&mut written, Row::Allocate, Vec::new(), Some(at.clone()));
    let resize = typed(
        &mut written,
        Row::ResizeArray,
        vec![at.clone(), u64.clone()],
        Some(at.clone()),
    );
    let move_array = typed(
        &mut written,
        Row::MoveArray,
        vec![u64.clone(), at.clone(), at.clone()],
        None,
    );
    let with_address = typed(
        &mut written,
        Row::WithAddress,
        vec![at.clone(), u64.clone()],
        Some(at.clone()),
    );
    let retype = typed(
        &mut written,
        Row::Retype,
        vec![at.clone()],
        Some(at.clone()),
    );
    let free_array = typed(&mut written, Row::DeallocateArray, vec![at.clone()], None);
    let free = typed(&mut written, Row::Deallocate, vec![at.clone()], None);
    let checks: Vec<_> = [
        "filled", "grown", "stepped", "retyped", "kept", "none", "single",
    ]
    .into_iter()
    .map(|name| c_function(&mut written, name, vec![at.clone()], None))
    .collect();
    let [filled, grown, stepped, retyped, kept, none, single] = checks[..] else {
        unreachable!("seven checks")
    };
    let second_cell = c_function(
        &mut written,
        "second_cell",
        vec![at.clone()],
        Some(at.clone()),
    );
    let moved = c_function(&mut written, "moved", Vec::new(), None);
    let copied = c_function(&mut written, "copied", Vec::new(), None);
    let measured = c_function(
        &mut written,
        "measured",
        vec![u64.clone(), u64.clone()],
        None,
    );
    let size_word = typed(&mut written, Row::SizeWord, Vec::new(), Some(u64.clone()));
    let align_word = typed(&mut written, Row::AlignWord, Vec::new(), Some(u64.clone()));
    let outer = typed(&mut written, Row::Outer, vec![at.clone()], Some(at.clone()));
    let exposed = c_function(&mut written, "exposed", vec![u64.clone(), at.clone()], None);
    let expose = typed(
        &mut written,
        Row::Expose,
        vec![at.clone()],
        Some(u64.clone()),
    );
    let from_exposed = typed(
        &mut written,
        Row::FromExposed,
        vec![u64.clone()],
        Some(at.clone()),
    );
    let fourth_cell = c_function(
        &mut written,
        "fourth_cell",
        vec![at.clone()],
        Some(at.clone()),
    );
    let copy_bytes = written.declared(
        row(Row::CopyBytes),
        Some(Prototype::new(
            vec![u64.clone(), at.clone(), at.clone()],
            None,
            None,
        )),
    );
    let freeze_bytes = written.declared(
        row(Row::FreezeBytes),
        Some(Prototype::new(vec![u64.clone(), at.clone()], None, None)),
    );
    let number_past = c_function(&mut written, "number_past", vec![at.clone()], Some(u64));
    let local = |written: &mut Written, slot| written.copies.node(Node::Local(Slot(slot)));
    let mut statements = Vec::new();
    let mut step = |written: &mut Written, slot: Option<u32>, callee, arguments: &[Id<Node>]| {
        let call = written.call(callee, arguments);
        statements.push((slot.map(Slot), call));
    };
    let three = written.number(false, &[3]);
    step(&mut written, Some(0), allocate_array, &[three]);
    let block = local(&mut written, 0);
    step(&mut written, None, filled, &[block]);
    let five = written.number(false, &[5]);
    step(&mut written, Some(1), resize, &[block, five]);
    let block = local(&mut written, 1);
    step(&mut written, None, grown, &[block]);
    step(&mut written, Some(2), second_cell, &[block]);
    let two = written.number(false, &[2]);
    let target = local(&mut written, 2);
    step(&mut written, None, move_array, &[two, block, target]);
    step(&mut written, None, moved, &[]);
    // A copy of the first cell to the fourth, then each of the first four
    // cells frozen, which keeps every byte that holds a number.
    step(&mut written, Some(9), fourth_cell, &[block]);
    let bytes = written.number(false, &[24]);
    let fourth = local(&mut written, 9);
    step(&mut written, None, copy_bytes, &[bytes, block, fourth]);
    let bytes = written.number(false, &[96]);
    step(&mut written, None, freeze_bytes, &[bytes, block]);
    step(&mut written, None, copied, &[]);
    step(&mut written, Some(10), expose, &[block]);
    let number = local(&mut written, 10);
    step(&mut written, Some(11), from_exposed, &[number]);
    let back = local(&mut written, 11);
    step(&mut written, None, exposed, &[number, back]);
    step(&mut written, Some(12), size_word, &[]);
    step(&mut written, Some(13), align_word, &[]);
    let (size, align) = (local(&mut written, 12), local(&mut written, 13));
    step(&mut written, None, measured, &[size, align]);
    step(&mut written, Some(14), outer, &[block]);
    let outer_at = local(&mut written, 14);
    step(&mut written, None, retyped, &[outer_at]);
    step(&mut written, Some(3), number_past, &[block]);
    let number = local(&mut written, 3);
    step(&mut written, Some(4), with_address, &[block, number]);
    let stepped_at = local(&mut written, 4);
    step(&mut written, None, stepped, &[stepped_at]);
    step(&mut written, Some(5), retype, &[block]);
    let retyped_at = local(&mut written, 5);
    step(&mut written, None, retyped, &[retyped_at]);
    let zero = written.number(false, &[0]);
    step(&mut written, Some(6), resize, &[block, zero]);
    let last = local(&mut written, 6);
    step(&mut written, None, kept, &[last]);
    step(&mut written, None, free_array, &[last]);
    // 2^62 cells of 24 bytes pass 2^64 bytes.
    let many = written.number(false, &[0, 1 << 30]);
    step(&mut written, Some(7), allocate_array, &[many]);
    let refused = local(&mut written, 7);
    step(&mut written, None, none, &[refused]);
    step(&mut written, Some(8), allocate, &[]);
    let one = local(&mut written, 8);
    step(&mut written, None, single, &[one]);
    step(&mut written, None, free, &[one]);
    let frame = [
        Some(address),
        Some(address),
        Some(address),
        Some(word),
        Some(address),
        Some(address),
        Some(address),
        Some(address),
        Some(address),
        Some(address),
        Some(word),
        Some(address),
        Some(word),
        Some(word),
        Some(address),
    ];
    written
        .framed(&statements, 15, Some(&frame))
        .expect("lowered")
}

#[test]
fn each_row_of_the_heap_does_what_its_c_function_does() {
    let program = program();
    for printed in printed("heap_rows", &program, C_CHECKS, &["-O0", "-O2"], true) {
        assert_eq!(printed, "15 checked, 0 failed\n");
    }
}
