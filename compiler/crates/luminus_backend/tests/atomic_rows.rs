//! Each row of `atomic.lus` gives and leaves what C's `__atomic`
//! builtins do: copies written by hand call the row, at each order and
//! each operation its keys can name, on a cell a C function fills and
//! gives the address of, and C runs the builtin of the same order on a
//! twin of the cell and compares what each gave and what each cell holds.
//! A compare and exchange is given a value the cell holds and one it does
//! not. The arguments stand at the places of the binders of `atomic.lus`,
//! the keys among them and a proof erased after them, as the walk of
//! copies writes a call. Which instruction each order is, and that it
//! keeps the order, is `atomics.rs`.
//!
//! The text is built at `-O0` and at `-O2`. An update whose operation is
//! planted wrong is seen to fail.

mod clang;
mod values;
mod written;

use clang::printed;
use luminus_copies::{CType, Declared, Node, Prototype, Row, Slot};
use luminus_structures::Id;
use std::fmt::Write as _;
use values::{decision, integer, tag};
use written::{Written, int, row};

/// The orders of `MemoryOrder`, by the number of each constructor, and
/// the C order of each.
const ORDERS: [&str; 5] = [
    "__ATOMIC_RELAXED",
    "__ATOMIC_ACQUIRE",
    "__ATOMIC_RELEASE",
    "__ATOMIC_ACQ_REL",
    "__ATOMIC_SEQ_CST",
];

/// The operations of `ReadModifyWrite`, by the number of each
/// constructor, and the C builtin of each.
const UPDATES: [&str; 5] = [
    "__atomic_fetch_add",
    "__atomic_fetch_add",
    "__atomic_fetch_sub",
    "__atomic_fetch_or",
    "__atomic_fetch_and",
];

/// What a row gives back.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Gives {
    /// A tuple of what the cell held.
    Held,
    /// Nothing.
    Nothing,
    /// What the cell held and a decision of whether it was the one
    /// expected.
    Exchanged,
}

/// A row at its keys, the value the cell holds first, the operands after
/// the address, and the C that runs on the twin `twin` and sets `e0`
/// (and `e1`) from them.
struct Check {
    row: Row,
    /// The places of the keys among the binders, and the constructor
    /// each is given.
    keys: Vec<(u32, u32)>,
    first: u64,
    operands: Vec<u64>,
    gives: Gives,
    c: String,
}

const LOAD_ORDERS: [u32; 3] = [0, 1, 4];
const STORE_ORDERS: [u32; 3] = [0, 2, 4];

fn checks() -> Vec<Check> {
    let mut checks = Vec::new();
    let held = 0x0123_4567_89ab_cdef;
    for order in LOAD_ORDERS {
        checks.push(Check {
            row: Row::AtomicLoad,
            keys: vec![(1, order)],
            first: held,
            operands: Vec::new(),
            gives: Gives::Held,
            c: format!("e0 = __atomic_load_n(&twin, {});", ORDERS[order as usize]),
        });
    }
    for order in STORE_ORDERS {
        checks.push(Check {
            row: Row::AtomicStore,
            keys: vec![(2, order)],
            first: held,
            operands: vec![42],
            gives: Gives::Nothing,
            c: format!("__atomic_store_n(&twin, a, {});", ORDERS[order as usize]),
        });
    }
    for success in 0..5 {
        for failure in LOAD_ORDERS {
            for expected in [held, held + 1] {
                checks.push(Check {
                    row: Row::AtomicCompareExchange,
                    keys: vec![(3, success), (4, failure)],
                    first: held,
                    operands: vec![expected, 7],
                    gives: Gives::Exchanged,
                    c: exchange(),
                });
            }
        }
    }
    // The operands of each operation, which a sum fits and a wrapping one
    // passes.
    let updates: [(u64, u64); 5] = [
        (5, 7),
        (u64::MAX, 2),
        (9, 4),
        (0b1010, 0b0110),
        (0b1010, 0b0110),
    ];
    for (operation, &(first, by)) in updates.iter().enumerate() {
        let operation = u32::try_from(operation).expect("five operations");
        for order in 0..5 {
            checks.push(Check {
                row: Row::AtomicUpdate,
                keys: vec![(2, operation), (3, order)],
                first,
                operands: vec![by],
                gives: Gives::Held,
                c: format!(
                    "e0 = {}(&twin, a, {});",
                    UPDATES[operation as usize], ORDERS[order as usize]
                ),
            });
        }
        checks.push(Check {
            row: Row::SequentialUpdate,
            keys: vec![(2, operation)],
            first,
            operands: vec![by],
            gives: Gives::Held,
            c: format!(
                "e0 = {}(&twin, a, __ATOMIC_SEQ_CST);",
                UPDATES[operation as usize]
            ),
        });
    }
    for order in 0..5 {
        checks.push(Check {
            row: Row::Fence,
            keys: vec![(0, order)],
            first: held,
            operands: Vec::new(),
            gives: Gives::Nothing,
            c: String::new(),
        });
    }
    checks.push(Check {
        row: Row::SequentialLoad,
        keys: Vec::new(),
        first: held,
        operands: Vec::new(),
        gives: Gives::Held,
        c: "e0 = __atomic_load_n(&twin, __ATOMIC_SEQ_CST);".to_owned(),
    });
    checks.push(Check {
        row: Row::SequentialStore,
        keys: Vec::new(),
        first: held,
        operands: vec![42],
        gives: Gives::Nothing,
        c: "__atomic_store_n(&twin, a, __ATOMIC_SEQ_CST);".to_owned(),
    });
    for expected in [held, held + 1] {
        checks.push(Check {
            row: Row::SequentialCompareExchange,
            keys: Vec::new(),
            first: held,
            operands: vec![expected, 7],
            gives: Gives::Exchanged,
            c: exchange(),
        });
    }
    checks
}

/// The C of a compare and exchange on the twin: what it held, and the
/// tag of `.Yes` where it was the one expected. The value it gives does
/// not hang on the order, which `atomics.rs` checks.
fn exchange() -> String {
    "uint64_t found = a; e1 = __atomic_compare_exchange_n(&twin, &found, b, 0, \
     __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST) ? 0 : 1; e0 = found;"
        .to_owned()
}

impl Check {
    /// The binders of the row with bytes, as its prototype has them.
    fn prototype(&self) -> Prototype {
        let mut parameters = vec![CType::Address];
        if self.row == Row::Fence {
            parameters.clear();
        }
        parameters.extend(self.operands.iter().map(|_| int(8, false)));
        let result = match self.gives {
            Gives::Held => Some(CType::Record(vec![int(8, false)])),
            Gives::Nothing => None,
            Gives::Exchanged => Some(CType::Record(vec![int(8, false), decision()])),
        };
        Prototype::new(parameters, None, result)
    }
}

/// The C that fills the cell and its twin, and checks each result.
fn c_checks(checks: &[Check]) -> String {
    let mut c = String::from(
        "#include <stdint.h>\n#include <stdio.h>\n\
         static int checked, failed;\n\
         static uint64_t cell, twin;\n\
         __attribute__((noinline)) void *prepare(uint64_t first) { cell = first; twin = first; return &cell; }\n\
         __attribute__((noinline)) uint64_t given(uint64_t x) { return x; }\n\
         __attribute__((destructor)) static void counted(void) { printf(\"%d checked, %d failed\\n\", checked, failed); }\n",
    );
    for (index, check) in checks.iter().enumerate() {
        let (result, differs) = match check.gives {
            Gives::Held => (", struct { uint64_t v0; } r", "r.v0 != e0 || "),
            Gives::Nothing => ("", ""),
            Gives::Exchanged => (
                ", uint64_t found_given, struct { uint8_t tag; } t",
                "found_given != e0 || t.tag != e1 || ",
            ),
        };
        let operands: String = ["a", "b"]
            .iter()
            .zip(&check.operands)
            .map(|(name, value)| format!("uint64_t {name} = {value}ULL; (void){name}; "))
            .collect();
        let _ = writeln!(
            c,
            "void check_{index}(int32_t number{result}) {{\n  \
             uint64_t e0 = 0, e1 = 0; (void)e0; (void)e1; {operands}\n  {code}\n  checked++;\n  \
             if ({differs}cell != twin) {{ failed++; printf(\"row {row:?}, case %d: cell %llx where C has %llx\\n\", \
             number, (unsigned long long)cell, (unsigned long long)twin); }}\n}}",
            code = check.c,
            row = check.row,
        );
    }
    c
}

/// What the cell held, of the result in a slot, and the tag of the
/// decision in a tuple: a variant crosses to no C symbol yet.
fn held_and_tag(written: &mut Written, slot: Slot) -> [Id<Node>; 2] {
    let result = written.copies.node(Node::Local(slot));
    let held = written.copies.node(Node::Field {
        value: result,
        field: 0,
    });
    let result = written.copies.node(Node::Local(slot));
    let decision = written.copies.node(Node::Field {
        value: result,
        field: 1,
    });
    [held, tag(written, decision)]
}

/// `main`, which fills the cell, calls each row on it and passes what it
/// gave to its check. `planted` gives an update the operation named in
/// place of its own.
fn program(checks: &[Check], planted: Option<(u32, u32)>) -> luminus_backend::code::Program {
    let mut written = Written::new();
    let symbol = |name: &str| Some(luminus_copies::Implementation::Symbol(name.into()));
    let prepare = written.declared(
        symbol("prepare"),
        Some(Prototype::new(
            vec![int(8, false)],
            None,
            Some(CType::Address),
        )),
    );
    let given = written.declared(
        symbol("given"),
        Some(Prototype::new(
            vec![int(8, false)],
            None,
            Some(int(8, false)),
        )),
    );
    let mut statements = Vec::new();
    for (index, check) in checks.iter().enumerate() {
        let keys: Vec<u32> = check.keys.iter().map(|&(place, _)| place).collect();
        let declared: Id<Declared> = written.keyed(row(check.row), Some(check.prototype()), &keys);
        let checked = match check.gives {
            Gives::Held => vec![int(4, true), CType::Record(vec![int(8, false)])],
            Gives::Nothing => vec![int(4, true)],
            Gives::Exchanged => vec![
                int(4, true),
                int(8, false),
                CType::Record(vec![int(1, false)]),
            ],
        };
        let checker = written.declared(
            symbol(&format!("check_{index}")),
            Some(Prototype::new(checked, None, None)),
        );
        let first = integer(&mut written, i128::from(check.first));
        statements.push((Some(Slot(0)), written.call(prepare, &[first])));
        // The arguments at the places of the binders: the address, the
        // operands, and the keys among them where they stand.
        let mut operands = Vec::new();
        if check.row != Row::Fence {
            operands.push(written.copies.node(Node::Local(Slot(0))));
        }
        for &operand in &check.operands {
            let value = integer(&mut written, i128::from(operand));
            operands.push(written.call(given, &[value]));
        }
        let mut arguments = Vec::new();
        let mut operands = operands.into_iter();
        let places = check
            .keys
            .iter()
            .map(|&(place, _)| place)
            .max()
            .map_or(0, |last| last + 1);
        let count = places.max(u32::try_from(check.operands.len() + 1).expect("few"));
        for place in 0..count {
            match check.keys.iter().find(|&&(at, _)| at == place) {
                Some(&(_, constructor)) => {
                    let constructor = match planted {
                        Some((own, instead))
                            if check.row == Row::AtomicUpdate
                                && place == 2
                                && constructor == own =>
                        {
                            instead
                        }
                        _ => constructor,
                    };
                    let fields = written.copies.list(&[]);
                    arguments.push(written.copies.node(Node::Constructed {
                        constructor,
                        fields,
                    }));
                }
                None => arguments.extend(operands.next()),
            }
        }
        arguments.push(written.erased());
        let call = written.call(declared, &arguments);
        let number = integer(&mut written, i128::try_from(index).expect("few checks"));
        match check.gives {
            Gives::Held => {
                statements.push((Some(Slot(1)), call));
                let result = written.copies.node(Node::Local(Slot(1)));
                statements.push((None, written.call(checker, &[number, result])));
            }
            Gives::Nothing => {
                statements.push((None, call));
                statements.push((None, written.call(checker, &[number])));
            }
            Gives::Exchanged => {
                statements.push((Some(Slot(2)), call));
                let [held, tag] = held_and_tag(&mut written, Slot(2));
                statements.push((None, written.call(checker, &[number, held, tag])));
            }
        }
    }
    written.framed(&statements, 3, None).expect("lowered")
}

#[test]
fn each_row_of_atomics_gives_and_leaves_what_c_does() {
    let checks = checks();
    let program = program(&checks, None);
    for printed in printed(
        "atomic_rows",
        &program,
        &c_checks(&checks),
        &["-O0", "-O2"],
        true,
    ) {
        assert_eq!(printed, format!("{} checked, 0 failed\n", checks.len()));
    }
}

/// An update run as another is seen: a sum as a difference.
#[test]
fn an_update_planted_wrong_is_seen() {
    let checks: Vec<Check> = checks()
        .into_iter()
        .filter(|check| check.row == Row::AtomicUpdate)
        .collect();
    let program = program(&checks, Some((0, 2)));
    for printed in printed(
        "atomic_rows_planted",
        &program,
        &c_checks(&checks),
        &["-O0"],
        false,
    ) {
        assert!(
            !printed.ends_with(" 0 failed\n"),
            "a sum run as a difference passed:\n{printed}"
        );
    }
}
