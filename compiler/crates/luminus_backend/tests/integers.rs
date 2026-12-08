//! Each row of `fixed_integers.lus` that is an instruction gives what C
//! gives, at each sign and width it takes: copies written by hand call
//! the row on the values at the edges of its type (0, 1, the width less
//! one, the highest signed value, the sign bit, every bit set), each
//! operand through a C function the optimizer cannot see into, and pass
//! the result whole to a C check that computes the same in plain C. A
//! value a row owes not to take (a sum past its type, a divisor of zero,
//! a count past the width, a conversion that does not fit) is not given.
//! A decision of a comparison is passed as its tag, taken apart by a
//! `match`, as a variant crosses to no C symbol yet; a checked form's
//! `Result` as its tag and the field of `.Ok`, which C computes with
//! `__builtin_add_overflow` and its kin, and exactly in 128 bits for a
//! conversion. A checked form is given every value at the edges.
//!
//! The text is built at `-O0` and at `-O2`, where a fact the row does
//! not hold would let LLVM change the answer. A row planted wrong is seen
//! to fail. What `clang` writes goes under `compiler/target/tmp`.
//!
//! The rows of `simd.lus` are checked the same way at each lane type, in
//! vectors of 128 and of 256 bits: each operand is one of six vectors of
//! a table C holds too (none set, the edges lane by lane from two
//! starts, counts below the width up and down, every bit set), and C
//! computes the answer lane by lane with the code of the integer check.
//! A vector of 16 bytes crosses whole; a wider one crosses to no C
//! (LUS6015), so the program makes its vectors from their lanes with the
//! rows of `splat` and `insert` and gives C each lane of its answer by
//! the row of `lane`, on two cases of each row.

mod clang;
mod integer_types;
mod values;
mod written;

use clang::printed;
use integer_types::{Type, types};
use luminus_copies::{CType, Declared, Node, Prototype, Row, Slot};
use luminus_structures::{Id, Map};
use std::fmt::Write as _;
use values::{decision, integer, tag};
use written::{Written, int, row};

/// The constructor of `Sign` and of `Width` a type is, by place.
fn keys(of: Type) -> [u32; 2] {
    [u32::from(of.signed), u32::from(of.bytes).trailing_zeros()]
}

/// What a row takes and what it is in C.
#[derive(Clone, Copy)]
enum Shape {
    /// Two operands of one type, one result of it.
    Binary,
    /// One operand, one result of its type.
    Unary,
    /// Unsigned operands, two of them and a bit for a carry, and two
    /// results.
    Wide { operands: usize },
    /// One operand, one result of another type.
    Convert,
    /// Two operands of one type, and a `Decision`, whose tag C is given.
    Decision,
    /// Operands of one type, two or one, and a `Result` of one field of
    /// the target's type, whose tag and field C is given.
    Checked { operands: usize },
}

/// A row, its shape, the proofs after its operands, and the C that sets
/// `e0` (and `e1`) from `a`, `b` and `c`, of type `T`, `U` the unsigned
/// type of its width, `W` its bits, and `R` the type of the result.
struct Instruction {
    row: Row,
    shape: Shape,
    proofs: usize,
    c: &'static str,
    owes: Owes,
}

const fn instruction(
    row: Row,
    shape: Shape,
    proofs: usize,
    c: &'static str,
    owes: Owes,
) -> Instruction {
    Instruction {
        row,
        shape,
        proofs,
        c,
        owes,
    }
}

const INSTRUCTIONS: &[Instruction] = &[
    instruction(Row::Sum, Shape::Binary, 2, "e0 = (T)(a + b);", sum_fits),
    instruction(
        Row::Difference,
        Shape::Binary,
        2,
        "e0 = (T)(a - b);",
        difference_fits,
    ),
    instruction(
        Row::Product,
        Shape::Binary,
        2,
        "e0 = (T)(a * b);",
        product_fits,
    ),
    instruction(Row::Quotient, Shape::Binary, 2, "e0 = (T)(a / b);", divides),
    instruction(
        Row::Remainder,
        Shape::Binary,
        2,
        "e0 = (T)(a % b);",
        divides,
    ),
    instruction(
        Row::Minimum,
        Shape::Binary,
        0,
        "e0 = a < b ? a : b;",
        nothing,
    ),
    instruction(
        Row::Maximum,
        Shape::Binary,
        0,
        "e0 = a < b ? b : a;",
        nothing,
    ),
    instruction(Row::And, Shape::Binary, 0, "e0 = (T)(a & b);", nothing),
    instruction(Row::Or, Shape::Binary, 0, "e0 = (T)(a | b);", nothing),
    instruction(Row::Xor, Shape::Binary, 0, "e0 = (T)(a ^ b);", nothing),
    instruction(
        Row::ShiftLeft,
        Shape::Binary,
        2,
        "e0 = (T)(U)((uint64_t)(U)a << b);",
        counts,
    ),
    instruction(
        Row::ShiftRight,
        Shape::Binary,
        2,
        "e0 = (T)(a >> b);",
        counts,
    ),
    instruction(
        Row::WrappingSum,
        Shape::Binary,
        0,
        "e0 = (T)(U)((uint64_t)(U)a + (uint64_t)(U)b);",
        nothing,
    ),
    instruction(
        Row::WrappingDifference,
        Shape::Binary,
        0,
        "e0 = (T)(U)((uint64_t)(U)a - (uint64_t)(U)b);",
        nothing,
    ),
    instruction(
        Row::WrappingProduct,
        Shape::Binary,
        0,
        "e0 = (T)(U)((uint64_t)(U)a * (uint64_t)(U)b);",
        nothing,
    ),
    instruction(
        Row::RotateLeft,
        Shape::Binary,
        0,
        "e0 = (T)rotated((U)a, (U)b % W, W);",
        nothing,
    ),
    instruction(
        Row::RotateRight,
        Shape::Binary,
        0,
        "e0 = (T)rotated((U)a, (W - (U)b % W) % W, W);",
        nothing,
    ),
    instruction(Row::Not, Shape::Unary, 0, "e0 = (T)~a;", nothing),
    instruction(
        Row::CountOnes,
        Shape::Unary,
        0,
        "e0 = (T)ones((U)a, W);",
        nothing,
    ),
    instruction(
        Row::CountLeadingZeros,
        Shape::Unary,
        0,
        "e0 = (T)leading((U)a, W);",
        nothing,
    ),
    instruction(
        Row::CountTrailingZeros,
        Shape::Unary,
        0,
        "e0 = (T)trailing((U)a, W);",
        nothing,
    ),
    instruction(
        Row::SwapBytes,
        Shape::Unary,
        0,
        "e0 = (T)swapped((U)a, W);",
        nothing,
    ),
    instruction(
        Row::ReverseBits,
        Shape::Unary,
        0,
        "e0 = (T)reversed((U)a, W);",
        nothing,
    ),
    instruction(
        Row::WideProduct,
        Shape::Wide { operands: 2 },
        0,
        "unsigned __int128 w = (unsigned __int128)a * b; e0 = (T)w; e1 = (T)(w >> W);",
        nothing,
    ),
    instruction(
        Row::SumWithCarry,
        Shape::Wide { operands: 3 },
        1,
        "unsigned __int128 w = (unsigned __int128)a + b + c; e0 = (T)w; e1 = (T)(w >> W);",
        a_bit,
    ),
    instruction(
        Row::DifferenceWithBorrow,
        Shape::Wide { operands: 3 },
        1,
        "__int128 w = (__int128)a - b - c; e0 = (T)w; e1 = (T)(w < 0);",
        a_bit,
    ),
    instruction(
        Row::DecideLess,
        Shape::Decision,
        0,
        "e0 = a < b ? 0 : 1;",
        nothing,
    ),
    instruction(
        Row::DecideLessOrEqual,
        Shape::Decision,
        0,
        "e0 = a <= b ? 0 : 1;",
        nothing,
    ),
    instruction(
        Row::DecideEqual,
        Shape::Decision,
        0,
        "e0 = a == b ? 0 : 1;",
        nothing,
    ),
    instruction(
        Row::DecideNotEqual,
        Shape::Decision,
        0,
        "e0 = a != b ? 0 : 1;",
        nothing,
    ),
    instruction(Row::Convert, Shape::Convert, 2, "e0 = (R)a;", fits_target),
    instruction(
        Row::CheckedSum,
        Shape::Checked { operands: 2 },
        0,
        "e0 = __builtin_add_overflow(a, b, &e1);",
        nothing,
    ),
    instruction(
        Row::CheckedDifference,
        Shape::Checked { operands: 2 },
        0,
        "e0 = __builtin_sub_overflow(a, b, &e1);",
        nothing,
    ),
    instruction(
        Row::CheckedProduct,
        Shape::Checked { operands: 2 },
        0,
        "e0 = __builtin_mul_overflow(a, b, &e1);",
        nothing,
    ),
    instruction(
        Row::CheckedQuotient,
        Shape::Checked { operands: 2 },
        0,
        "e0 = b == 0 || ((T)-1 < 0 && a == (T)((U)1 << (W - 1)) && b == (T)-1); if (!e0) e1 = (T)(a / b);",
        nothing,
    ),
    instruction(
        Row::CheckedRemainder,
        Shape::Checked { operands: 2 },
        0,
        "e0 = b == 0 || ((T)-1 < 0 && a == (T)((U)1 << (W - 1)) && b == (T)-1); if (!e0) e1 = (T)(a % b);",
        nothing,
    ),
    instruction(
        Row::CheckedShiftLeft,
        Shape::Checked { operands: 2 },
        0,
        "e0 = (U)b >= W; if (!e0) e1 = (T)(U)((uint64_t)(U)a << b);",
        nothing,
    ),
    instruction(
        Row::CheckedShiftRight,
        Shape::Checked { operands: 2 },
        0,
        "e0 = (U)b >= W; if (!e0) e1 = (T)(a >> b);",
        nothing,
    ),
    instruction(
        Row::CheckedConvert,
        Shape::Checked { operands: 1 },
        0,
        "e0 = (__int128)(R)a != (__int128)a; if (!e0) e1 = (R)a;",
        nothing,
    ),
    instruction(
        Row::WrappingConvert,
        Shape::Convert,
        0,
        "e0 = (R)a;",
        nothing,
    ),
];

/// What a row's declaration asks of its operands, `from` their type
/// and `to` that of its result.
type Owes = fn(from: Type, to: Type, operands: &[i128]) -> bool;

fn nothing(_: Type, _: Type, _: &[i128]) -> bool {
    true
}

fn sum_fits(from: Type, _: Type, operands: &[i128]) -> bool {
    from.holds(operands[0] + operands[1])
}

fn difference_fits(from: Type, _: Type, operands: &[i128]) -> bool {
    from.holds(operands[0] - operands[1])
}

fn product_fits(from: Type, _: Type, operands: &[i128]) -> bool {
    operands[0]
        .checked_mul(operands[1])
        .is_some_and(|product| from.holds(product))
}

fn divides(from: Type, _: Type, operands: &[i128]) -> bool {
    operands[1] != 0 && !(operands[0] == from.lowest() && operands[1] == -1)
}

fn counts(from: Type, _: Type, operands: &[i128]) -> bool {
    0 <= operands[1] && operands[1] < i128::from(from.bits())
}

fn a_bit(_: Type, _: Type, operands: &[i128]) -> bool {
    operands[2] <= 1
}

fn fits_target(_: Type, to: Type, operands: &[i128]) -> bool {
    to.holds(operands[0])
}

/// One check: a row at its types, the C function that checks it, and
/// the operands it is given.
struct Check {
    row: Row,
    from: Type,
    to: Type,
    shape: Shape,
    proofs: usize,
    c: &'static str,
    operands: Vec<Vec<i128>>,
}

impl Check {
    fn operand_count(&self) -> usize {
        match self.shape {
            Shape::Binary | Shape::Decision => 2,
            Shape::Unary | Shape::Convert => 1,
            Shape::Wide { operands } | Shape::Checked { operands } => operands,
        }
    }

    fn result_count(&self) -> usize {
        match self.shape {
            Shape::Wide { .. } | Shape::Checked { .. } => 2,
            Shape::Binary | Shape::Unary | Shape::Convert | Shape::Decision => 1,
        }
    }

    /// The result of the row: a tuple of its integers, a decision, or a
    /// result.
    fn result(&self) -> CType {
        match self.shape {
            Shape::Decision => decision(),
            Shape::Checked { .. } => result(self.to),
            Shape::Binary | Shape::Unary | Shape::Convert | Shape::Wide { .. } => {
                CType::Record(vec![self.to.c_type(); self.result_count()])
            }
        }
    }

    /// What its check is given of the result: the tag of a decision, in a
    /// tuple, and the tag of a result and its field, as a variant crosses
    /// to no C symbol yet.
    fn checked(&self) -> CType {
        match self.shape {
            Shape::Decision => CType::Record(vec![self.to.c_type()]),
            Shape::Checked { .. } => CType::Record(vec![int(1, false), self.to.c_type()]),
            Shape::Binary | Shape::Unary | Shape::Convert | Shape::Wide { .. } => self.result(),
        }
    }

    fn keys(&self) -> Vec<u32> {
        match self.shape {
            Shape::Binary | Shape::Unary | Shape::Decision => keys(self.from).to_vec(),
            Shape::Checked { operands: 2 } => keys(self.from).to_vec(),
            Shape::Wide { .. } => vec![keys(self.from)[1]],
            Shape::Convert | Shape::Checked { .. } => [keys(self.from), keys(self.to)].concat(),
        }
    }
}

/// Every operand list of `count` operands of the edges of a type.
fn every(edges: &[i128], count: usize) -> Vec<Vec<i128>> {
    let mut lists = vec![Vec::new()];
    for _ in 0..count {
        lists = lists
            .into_iter()
            .flat_map(|list| {
                edges.iter().map(move |&edge| {
                    let mut list = list.clone();
                    list.push(edge);
                    list
                })
            })
            .collect();
    }
    lists
}

fn checks() -> Vec<Check> {
    let mut checks = Vec::new();
    for instruction in INSTRUCTIONS {
        for from in types() {
            let targets = match instruction.shape {
                Shape::Convert => types().into_iter().filter(|&to| to != from).collect(),
                Shape::Checked { operands: 1 } => types(),
                Shape::Wide { .. } if from.signed => continue,
                Shape::Binary | Shape::Unary | Shape::Wide { .. } | Shape::Checked { .. } => {
                    vec![from]
                }
                Shape::Decision => vec![Type {
                    bytes: 1,
                    signed: false,
                }],
            };
            for to in targets {
                let mut check = Check {
                    row: instruction.row,
                    from,
                    to,
                    shape: instruction.shape,
                    proofs: instruction.proofs,
                    c: instruction.c,
                    operands: Vec::new(),
                };
                check.operands = every(&from.edges(), check.operand_count())
                    .into_iter()
                    .filter(|operands| (instruction.owes)(from, to, operands))
                    .collect();
                checks.push(check);
            }
        }
    }
    checks
}

/// The C that gives each operand and checks each result, and prints the
/// count of checks and of those that failed when the program ends.
fn c_checks(checks: &[Check]) -> String {
    let mut c = c_start();
    for (index, check) in checks.iter().enumerate() {
        let (t, r) = (check.from.c(), check.to.c());
        let fields: String = match check.shape {
            Shape::Checked { .. } => format!(" uint8_t v0; {r} v1;"),
            Shape::Binary
            | Shape::Unary
            | Shape::Wide { .. }
            | Shape::Convert
            | Shape::Decision => (0..check.result_count())
                .map(|field| format!(" {r} v{field};"))
                .collect(),
        };
        let _ = writeln!(c, "struct result_{index} {{{fields} }};");
        let names = ["a", "b", "c"];
        let parameters: String = names[..check.operand_count()]
            .iter()
            .map(|name| format!(", {t} {name}"))
            .collect();
        let differs = match check.shape {
            // The field of `.Error` is no value.
            Shape::Checked { .. } => "r.v0 != e0 || (e0 == 0 && r.v1 != e1)".to_owned(),
            Shape::Binary
            | Shape::Unary
            | Shape::Wide { .. }
            | Shape::Convert
            | Shape::Decision => (0..check.result_count())
                .map(|field| format!("r.v{field} != e{field}"))
                .collect::<Vec<_>>()
                .join(" || "),
        };
        let _ = writeln!(
            c,
            "void check_{index}(int32_t number{parameters}, struct result_{index} r) {{\n  \
             typedef {t} T; typedef uint{bits}_t U; typedef {r} R; enum {{ W = {bits} }};\n  \
             R e0 = 0, e1 = 0; (void)e1;\n  {code}\n  checked++;\n  \
             if ({differs}) {{ failed++; printf(\"row {row:?} of {t} to {r}, case %d: %lld, %lld where C gives %lld, %lld\\n\", \
             number, (long long)r.v0, (long long){second}, (long long)e0, (long long)e1); }}\n}}",
            bits = check.from.bits(),
            code = check.c,
            row = check.row,
            second = if check.result_count() == 2 {
                "r.v1"
            } else {
                "0"
            },
        );
    }
    c
}

/// The prelude, and a function C does not see through that gives back
/// a number of each type.
fn c_start() -> String {
    let mut c = String::from(PRELUDE);
    for from in types() {
        let t = from.c();
        let _ = writeln!(
            c,
            "__attribute__((noinline)) {t} given_{t}({t} x) {{ return x; }}"
        );
    }
    c
}

/// What the C of every check starts with: the counts and how C counts
/// bits, swaps bytes and rotates.
const PRELUDE: &str = "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n\
         static int checked, failed;\n\
         static uint64_t ones(uint64_t x, int w) { int n = 0; for (int i = 0; i < w; i++) n += (x >> i) & 1; return n; }\n\
         static uint64_t leading(uint64_t x, int w) { int n = 0; for (int i = w - 1; i >= 0 && !((x >> i) & 1); i--) n++; return n; }\n\
         static uint64_t trailing(uint64_t x, int w) { int n = 0; for (int i = 0; i < w && !((x >> i) & 1); i++) n++; return n; }\n\
         static uint64_t swapped(uint64_t x, int w) { uint64_t r = 0; for (int i = 0; i < w / 8; i++) r = (r << 8) | ((x >> (8 * i)) & 0xff); return r; }\n\
         static uint64_t reversed(uint64_t x, int w) { uint64_t r = 0; for (int i = 0; i < w; i++) r = (r << 1) | ((x >> i) & 1); return r; }\n\
         static uint64_t rotated(uint64_t x, uint64_t s, int w) { uint64_t mask = w == 64 ? ~0ull : (1ull << w) - 1; return s == 0 ? x : ((x << s) | (x >> (w - s))) & mask; }\n\
         __attribute__((destructor)) static void counted(void) { printf(\"%d checked, %d failed\\n\", checked, failed); }\n";

/// `main`, which calls each row of the checks on each of its operands
/// and passes the result to its check. `planted` gives a check the row
/// named in place of its own.
fn program(checks: &[Check], planted: Option<(Row, Row)>) -> luminus_backend::code::Program {
    let mut written = Written::new();
    let mut given: Map<Type, Id<Declared>> = Map::default();
    for from in types() {
        let symbol = format!("given_{}", from.c()).into_bytes();
        let prototype = Prototype::new(vec![from.c_type()], None, Some(from.c_type()));
        let declared = written.declared(
            Some(luminus_copies::Implementation::Symbol(symbol)),
            Some(prototype),
        );
        given.insert(from, declared);
    }
    let mut statements = Vec::new();
    let mut case = 0;
    for (index, check) in checks.iter().enumerate() {
        let parameters = vec![check.from.c_type(); check.operand_count()];
        let ran = match planted {
            Some((own, instead)) if own == check.row => instead,
            _ => check.row,
        };
        let keys: Vec<u32> = (0..check.keys().len())
            .map(|place| u32::try_from(place).expect("few keys"))
            .collect();
        let declared = written.keyed(
            row(ran),
            Some(Prototype::new(
                parameters.clone(),
                None,
                Some(check.result()),
            )),
            &keys,
        );
        let mut checker_parameters = vec![int(4, true)];
        checker_parameters.extend(parameters);
        checker_parameters.push(check.checked());
        let checker = written.declared(
            Some(luminus_copies::Implementation::Symbol(
                format!("check_{index}").into_bytes(),
            )),
            Some(Prototype::new(checker_parameters, None, None)),
        );
        let opaque = *given
            .get(&check.from)
            .expect("a given function of each type");
        for operands in &check.operands {
            let mut arguments: Vec<Id<Node>> = check
                .keys()
                .into_iter()
                .map(|constructor| {
                    let fields = written.copies.list(&[]);
                    written.copies.node(Node::Constructed {
                        constructor,
                        fields,
                    })
                })
                .collect();
            for &operand in operands {
                let value = integer(&mut written, operand);
                arguments.push(written.call(opaque, &[value]));
            }
            for _ in 0..check.proofs {
                arguments.push(written.erased());
            }
            statements.push((Some(Slot(0)), written.call(declared, &arguments)));
            let mut arguments = vec![integer(&mut written, case)];
            for &operand in operands {
                arguments.push(integer(&mut written, operand));
            }
            let made = written.copies.node(Node::Local(Slot(0)));
            arguments.push(match check.shape {
                Shape::Decision => tag(&mut written, made),
                Shape::Checked { .. } => tag_and_field(&mut written, made),
                Shape::Binary | Shape::Unary | Shape::Convert | Shape::Wide { .. } => made,
            });
            statements.push((None, written.call(checker, &arguments)));
            case += 1;
        }
    }
    written.framed(&statements, 2, None).expect("lowered")
}

/// The C type of a `Result` of a tuple of one integer and an error of no
/// byte, as the copies write it: its tag, a byte, then the integer at its
/// alignment.
fn result(of: Type) -> CType {
    let bytes = u64::from(of.bytes);
    CType::Variant {
        records: vec![
            CType::Record(vec![CType::Record(vec![of.c_type()])]),
            CType::Record(Vec::new()),
        ],
        size: 2 * bytes.max(1),
        align: bytes,
        tag: 1,
    }
}

/// The `Result` a node is, taken apart by a `match` into its tag, 0 for
/// `.Ok` and 1 for `.Error`, and the field of `.Ok`, zero for `.Error`.
fn tag_and_field(written: &mut Written, result: Id<Node>) -> Id<Node> {
    let field = written.copies.node(Node::Local(Slot(1)));
    let fields = written.copies.list(&[field]);
    let tag = integer(written, 0);
    let value = written.copies.node(Node::Local(Slot(1)));
    let parts = written.copies.list(&[tag, value]);
    let body = written.copies.node(Node::Tuple(parts));
    let ok = written.copies.node(Node::Arm {
        constructor: Some(0),
        fields,
        body,
    });
    let fields = written.copies.list(&[]);
    let tag = integer(written, 1);
    let value = integer(written, 0);
    let parts = written.copies.list(&[tag, value]);
    let body = written.copies.node(Node::Tuple(parts));
    let error = written.copies.node(Node::Arm {
        constructor: Some(1),
        fields,
        body,
    });
    let arms = written.copies.list(&[ok, error]);
    written.copies.node(Node::Match {
        scrutinee: result,
        arms,
    })
}

#[test]
fn every_row_of_fixed_integers_gives_what_c_gives_at_its_edges() {
    let checks = checks();
    let count: usize = checks.iter().map(|check| check.operands.len()).sum();
    let program = program(&checks, None);
    for printed in printed(
        "integers",
        &program,
        &c_checks(&checks),
        &["-O0", "-O2"],
        true,
    ) {
        assert_eq!(printed, format!("{count} checked, 0 failed\n"));
    }
}

/// A row run as another is seen: the check is not blind to a row. A
/// sum run as a difference, a checked sum as a checked product, which
/// differ in the result and in where it fits, and a checked quotient as
/// a checked remainder, which misses where it does.
#[test]
fn a_row_planted_wrong_is_seen() {
    for (own, instead) in [
        (Row::Sum, Row::Difference),
        (Row::CheckedSum, Row::CheckedProduct),
        (Row::CheckedQuotient, Row::CheckedRemainder),
    ] {
        let checks: Vec<Check> = checks()
            .into_iter()
            .filter(|check| check.row == own)
            .collect();
        let program = program(&checks, Some((own, instead)));
        for printed in printed("planted", &program, &c_checks(&checks), &["-O0"], false) {
            assert!(
                !printed.ends_with(" 0 failed\n"),
                "{own:?} run as {instead:?} passed:\n{printed}"
            );
        }
    }
}

/// `number` and `value` of `bytes.lus` keep the bits of each `u8`;
/// `address` of `memory.lus` is the number C reads of an address, and
/// its `==` and `!=` of two are C's.
#[test]
fn a_byte_keeps_its_number_and_an_address_gives_its_number() {
    let mut written = Written::new();
    let u8_type = int(1, false);
    let symbol = |name: &str| {
        Some(luminus_copies::Implementation::Symbol(
            name.as_bytes().to_vec(),
        ))
    };
    let given = written.declared(
        symbol("given_byte"),
        Some(Prototype::new(
            vec![u8_type.clone()],
            None,
            Some(u8_type.clone()),
        )),
    );
    let byte = written.declared(
        row(Row::ByteOfNumber),
        Some(Prototype::new(
            vec![u8_type.clone()],
            None,
            Some(CType::Byte),
        )),
    );
    let value = written.declared(
        row(Row::NumberOfByte),
        Some(Prototype::new(
            vec![CType::Byte],
            None,
            Some(u8_type.clone()),
        )),
    );
    let check_byte = written.declared(
        symbol("check_byte"),
        Some(Prototype::new(
            vec![u8_type.clone(), CType::Byte, u8_type],
            None,
            None,
        )),
    );
    let some_address = written.declared(
        symbol("some_address"),
        Some(Prototype::new(vec![], None, Some(CType::Address))),
    );
    let address = written.declared(
        row(Row::NumberOfAddress),
        Some(Prototype::new(
            vec![CType::Address],
            None,
            Some(int(8, false)),
        )),
    );
    let check_address = written.declared(
        symbol("check_address"),
        Some(Prototype::new(
            vec![CType::Address, int(8, false)],
            None,
            None,
        )),
    );
    let other_address = written.declared(
        symbol("other_address"),
        Some(Prototype::new(vec![], None, Some(CType::Address))),
    );
    let decided = [Row::DecideAddressEqual, Row::DecideAddressNotEqual].map(|ran| {
        written.declared(
            row(ran),
            Some(Prototype::new(
                vec![CType::Address; 2],
                None,
                Some(decision()),
            )),
        )
    });
    let check_decided = written.declared(
        symbol("check_decided"),
        Some(Prototype::new(
            vec![
                int(1, false),
                CType::Address,
                CType::Address,
                CType::Record(vec![int(1, false)]),
            ],
            None,
            None,
        )),
    );
    let mut statements = Vec::new();
    let local = |written: &mut Written, slot| written.copies.node(Node::Local(Slot(slot)));
    let edges = Type {
        bytes: 1,
        signed: false,
    }
    .edges();
    for &edge in &edges {
        let operand = integer(&mut written, edge);
        let operand = written.call(given, &[operand]);
        statements.push((Some(Slot(0)), written.call(byte, &[operand])));
        let held = local(&mut written, 0);
        statements.push((Some(Slot(1)), written.call(value, &[held])));
        let arguments = [
            integer(&mut written, edge),
            local(&mut written, 0),
            local(&mut written, 1),
        ];
        statements.push((None, written.call(check_byte, &arguments)));
    }
    statements.push((Some(Slot(2)), written.call(some_address, &[])));
    let held = local(&mut written, 2);
    statements.push((Some(Slot(3)), written.call(address, &[held])));
    let arguments = [local(&mut written, 2), local(&mut written, 3)];
    statements.push((None, written.call(check_address, &arguments)));
    statements.push((Some(Slot(4)), written.call(other_address, &[])));
    // Each decision of two addresses, of one and the same and of two.
    for (which, &declared) in decided.iter().enumerate() {
        for other in [2, 4] {
            let arguments = [local(&mut written, 2), local(&mut written, other)];
            statements.push((Some(Slot(5)), written.call(declared, &arguments)));
            let held = local(&mut written, 5);
            let arguments = [
                integer(&mut written, which as i128),
                local(&mut written, 2),
                local(&mut written, other),
                tag(&mut written, held),
            ];
            statements.push((None, written.call(check_decided, &arguments)));
        }
    }
    let program = written.framed(&statements, 6, None).expect("lowered");
    let c = "#include <stdint.h>\n#include <stdio.h>\n\
             static int checked, failed;\n\
             static int cell;\n\
             __attribute__((noinline)) uint8_t given_byte(uint8_t n) { return n; }\n\
             static int other;\n\
             __attribute__((noinline)) void *some_address(void) { return &cell; }\n\
             __attribute__((noinline)) void *other_address(void) { return &other; }\n\
             struct tag { uint8_t tag; };\n\
             void check_decided(uint8_t not_equal, void *a, void *b, struct tag t) { checked++; \
             if (t.tag != ((not_equal ? a != b : a == b) ? 0 : 1)) { failed++; printf(\"%u %p %p: %u\\n\", not_equal, a, b, t.tag); } }\n\
             void check_byte(uint8_t n, unsigned char byte, uint8_t value) { checked++; \
             if (byte != n || value != n) { failed++; printf(\"%u: %u, %u\\n\", n, byte, value); } }\n\
             void check_address(void *at, uint64_t number) { checked++; \
             if (number != (uint64_t)(uintptr_t)at) { failed++; printf(\"%p: %llx\\n\", at, (unsigned long long)number); } }\n\
             __attribute__((destructor)) static void counted(void) { printf(\"%d checked, %d failed\\n\", checked, failed); }\n";
    for printed in printed("scalars", &program, c, &["-O0", "-O2"], true) {
        assert_eq!(printed, format!("{} checked, 0 failed\n", edges.len() + 5));
    }
}

/// What an operation of `simd.lus` takes: a vector, by its place in the
/// table of vectors of its type; the index of a lane; or a lane.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Taken {
    Vector,
    Index,
    Lane,
}

/// A row on vectors of one type, what it takes and gives, the C that
/// sets `E`, the lanes of the vector it gives, or `e`, the lane, from the
/// lanes `A`, `B` and `C` of its vectors, `i` and `x`, and its cases.
struct Lanes {
    row: Row,
    of: Type,
    lanes: u32,
    taken: Vec<Taken>,
    gives_vector: bool,
    c: String,
    cases: Vec<Vec<i128>>,
    /// The indices of a shuffle, its last key and parameter.
    indices: Option<Vec<u32>>,
}

impl Lanes {
    fn vector(&self) -> CType {
        CType::Vector {
            lane_bytes: self.of.bytes,
            count: u64::from(self.lanes),
            signed: self.of.signed,
        }
    }

    fn c_vector(&self) -> String {
        format!("v_{}x{}", self.of.c(), self.lanes)
    }

    /// Whether its vectors are wider than a vector that crosses to C
    /// (LUS6015): the program then makes them from their lanes with the
    /// rows of `splat` and `insert`, and gives C each lane of a vector
    /// it gives by the row of `lane`.
    fn wide(&self) -> bool {
        u32::from(self.of.bytes) * self.lanes > 16
    }

    /// The checks C makes of its cases: one for each lane of a wide
    /// vector, else one.
    fn counted(&self) -> usize {
        let each = if self.wide() && self.gives_vector {
            self.lanes as usize
        } else {
            1
        };
        self.cases.len() * each
    }
}

/// The cases kept of a check: where the vectors are wide, the first and
/// the middle one. Each is checked lane by lane there, and the edges are
/// the narrow vectors' to check: a wide vector runs the same text.
fn kept(cases: Vec<Vec<i128>>, wide: bool) -> Vec<Vec<i128>> {
    if wide && cases.len() > 2 {
        let middle = cases.len() / 2;
        cases
            .into_iter()
            .enumerate()
            .filter(|&(place, _)| place == 0 || place == middle)
            .map(|(_, case)| case)
            .collect()
    } else {
        cases
    }
}

/// The vectors of a type each case names by its place: none set, the
/// edges of the type lane by lane from two starts, counts below the
/// width up and down, and every bit set.
fn vectors(of: Type, lanes: u32) -> Vec<Vec<i128>> {
    let edges = of.edges();
    let bits = i128::from(of.bits());
    (0..6)
        .map(|vector| {
            (0..lanes)
                .map(|lane| {
                    let lane = i128::from(lane);
                    let place =
                        |start: i128| edges[usize::try_from((lane + start) % 6).unwrap_or(0)];
                    match vector {
                        0 => 0,
                        1 => place(0),
                        2 => place(3),
                        3 => lane % bits,
                        4 => bits - 1 - lane % bits,
                        _ => edges[5],
                    }
                })
                .collect()
        })
        .collect()
}

/// Every check of the operations of `simd.lus`, at each lane type in
/// vectors of `bits`.
fn lanes_checks(bits: u32) -> Vec<Lanes> {
    let lane_wise = [
        Row::WrappingSum,
        Row::WrappingDifference,
        Row::WrappingProduct,
        Row::Minimum,
        Row::Maximum,
        Row::And,
        Row::Or,
        Row::Xor,
        Row::Not,
        Row::ShiftLeft,
        Row::ShiftRight,
        Row::RotateLeft,
        Row::RotateRight,
        Row::CountOnes,
        Row::CountLeadingZeros,
        Row::CountTrailingZeros,
        Row::SwapBytes,
        Row::ReverseBits,
    ];
    let mut checks = Vec::new();
    for of in types() {
        let lanes = bits / of.bits();
        let table = vectors(of, lanes);
        let check = |row, taken: Vec<Taken>, gives_vector, c: String, cases| Lanes {
            row,
            of,
            lanes,
            taken,
            gives_vector,
            c,
            cases: kept(cases, bits > 128),
            indices: None,
        };
        for row in lane_wise {
            let Some(instruction) = INSTRUCTIONS.iter().find(|found| found.row == row) else {
                continue;
            };
            let count = match instruction.shape {
                Shape::Binary | Shape::Decision => 2,
                Shape::Unary | Shape::Wide { .. } | Shape::Convert => 1,
                Shape::Checked { operands } => operands,
            };
            // A pair of vectors is given where every pair of lanes is.
            let cases = every(&(0..6).collect::<Vec<i128>>(), count)
                .into_iter()
                .filter(|places| {
                    (0..lanes as usize).all(|lane| {
                        let operands: Vec<i128> = places
                            .iter()
                            .map(|&place| table[usize::try_from(place).unwrap_or(0)][lane])
                            .collect();
                        (instruction.owes)(of, of, &operands)
                    })
                })
                .collect();
            let c = format!(
                "for (int l = 0; l < N; l++) {{ T a = A[l], b = B[l]; T e0 = 0, e1 = 0; (void)b; (void)e1; {} E[l] = e0; }}",
                instruction.c
            );
            checks.push(check(row, vec![Taken::Vector; count], true, c, cases));
        }
        let vectors: Vec<i128> = (0..6).collect();
        let lane_values = of.edges();
        let indices = [0, 1, i128::from(lanes) - 1];
        let inserted = [lane_values[1], lane_values[4]];
        checks.push(check(
            Row::Splat,
            vec![Taken::Lane],
            true,
            "for (int l = 0; l < N; l++) E[l] = x;".to_owned(),
            every(&lane_values, 1),
        ));
        // Lanes of both vectors, the second's first, each once at most.
        let mask: Vec<u32> = (0..lanes)
            .map(|lane| (lane * 3 + lanes) % (2 * lanes))
            .collect();
        let named: Vec<String> = mask.iter().map(u32::to_string).collect();
        checks.push(Lanes {
            indices: Some(mask),
            ..check(
                Row::Shuffle,
                vec![Taken::Vector; 2],
                true,
                format!(
                    "V a, b; memcpy(&a, A, sizeof a); memcpy(&b, B, sizeof b); V s = __builtin_shufflevector(a, b, {}); memcpy(E, &s, sizeof E);",
                    named.join(", ")
                ),
                every(&vectors, 2),
            )
        });
        checks.push(check(
            Row::Extract,
            vec![Taken::Vector, Taken::Index],
            false,
            "e = A[i];".to_owned(),
            vectors
                .iter()
                .flat_map(|&vector| indices.map(|index| vec![vector, index]))
                .collect(),
        ));
        checks.push(check(
            Row::Insert,
            vec![Taken::Vector, Taken::Index, Taken::Lane],
            true,
            "memcpy(E, A, sizeof E); E[i] = x;".to_owned(),
            vectors
                .iter()
                .flat_map(|&vector| {
                    indices
                        .iter()
                        .flat_map(move |&index| inserted.map(|lane| vec![vector, index, lane]))
                        .collect::<Vec<_>>()
                })
                .collect(),
        ));
        checks.push(check(
            Row::LanesLess,
            vec![Taken::Vector; 2],
            true,
            "for (int l = 0; l < N; l++) E[l] = A[l] < B[l] ? (T)~(U)0 : 0;".to_owned(),
            every(&vectors, 2),
        ));
        checks.push(check(
            Row::LanesEqual,
            vec![Taken::Vector; 2],
            true,
            "for (int l = 0; l < N; l++) E[l] = A[l] == B[l] ? (T)~(U)0 : 0;".to_owned(),
            every(&vectors, 2),
        ));
        checks.push(check(
            Row::Select,
            vec![Taken::Vector; 3],
            true,
            "for (int l = 0; l < N; l++) E[l] = ((U)A[l] >> (W - 1)) & 1 ? B[l] : C[l];".to_owned(),
            every(&vectors, 1)
                .into_iter()
                .map(|mask| [mask, vec![1, 2]].concat())
                .collect(),
        ));
        for (row, c) in [
            (
                Row::ReduceSum,
                "U s = 0; for (int l = 0; l < N; l++) s += (U)A[l]; e = (T)s;",
            ),
            (
                Row::ReduceAnd,
                "U s = (U)~(U)0; for (int l = 0; l < N; l++) s &= (U)A[l]; e = (T)s;",
            ),
            (
                Row::ReduceOr,
                "U s = 0; for (int l = 0; l < N; l++) s |= (U)A[l]; e = (T)s;",
            ),
            (
                Row::ReduceXor,
                "U s = 0; for (int l = 0; l < N; l++) s ^= (U)A[l]; e = (T)s;",
            ),
            (
                Row::ReduceMinimum,
                "e = A[0]; for (int l = 1; l < N; l++) e = A[l] < e ? A[l] : e;",
            ),
            (
                Row::ReduceMaximum,
                "e = A[0]; for (int l = 1; l < N; l++) e = A[l] > e ? A[l] : e;",
            ),
        ] {
            checks.push(check(
                row,
                vec![Taken::Vector],
                false,
                c.to_owned(),
                every(&vectors, 1),
            ));
        }
    }
    checks
}

/// The C that gives the vectors of each check and checks each result.
fn c_lanes(checks: &[Lanes]) -> String {
    let mut c = c_start();
    let mut declared: Map<(Type, u32), ()> = Map::default();
    for check in checks {
        if declared.insert((check.of, check.lanes), ()).is_some() {
            continue;
        }
        let given = if check.wide() {
            String::new()
        } else {
            let v = check.c_vector();
            format!(
                "__attribute__((noinline)) {v} given_{v}(int32_t which) {{ {v} made; memcpy(&made, table_{v}[which], sizeof made); return made; }}"
            )
        };
        let (t, v, n) = (check.of.c(), check.c_vector(), check.lanes);
        let rows: Vec<String> = vectors(check.of, n)
            .iter()
            .map(|vector| {
                let lanes: Vec<String> = vector
                    .iter()
                    .map(|&lane| {
                        format!(
                            "({t}){}ULL",
                            u64::try_from(lane.rem_euclid(1 << 64)).unwrap_or(0)
                        )
                    })
                    .collect();
                format!("{{ {} }}", lanes.join(", "))
            })
            .collect();
        let _ = writeln!(
            c,
            "typedef {t} {v} __attribute__((vector_size({bytes})));\n\
             static const {t} table_{v}[6][{n}] = {{ {rows} }};\n{given}",
            bytes = u32::from(check.of.bytes) * n,
            rows = rows.join(", "),
        );
    }
    for (index, check) in checks.iter().enumerate() {
        let (t, v, n) = (check.of.c(), check.c_vector(), check.lanes);
        let mut parameters = String::new();
        let mut taken = String::new();
        let mut vector = 0;
        for &kind in &check.taken {
            match kind {
                Taken::Vector => {
                    let name = ["A", "B", "C"][vector];
                    let _ = write!(parameters, ", int32_t {name}_place");
                    let _ = write!(taken, "{name} = table_{v}[{name}_place]; ");
                    vector += 1;
                }
                Taken::Index => parameters.push_str(", uint64_t i"),
                Taken::Lane => {
                    let _ = write!(parameters, ", {t} x");
                }
            }
        }
        let (result, compare, shown) = if check.wide() && check.gives_vector {
            parameters.push_str(", uint64_t lane");
            (
                t.clone(),
                "int differs = r.v0 != E[lane];",
                "(long long)r.v0, (long long)E[lane]",
            )
        } else if check.gives_vector {
            (
                v.clone(),
                "T got[N]; memcpy(got, &r.v0, sizeof got); int differs = memcmp(got, E, sizeof E) != 0;",
                "(long long)got[0], (long long)E[0]",
            )
        } else {
            (
                t.clone(),
                "int differs = r.v0 != e;",
                "(long long)r.v0, (long long)e",
            )
        };
        let _ = writeln!(
            c,
            "struct lanes_{index} {{ {result} v0; }};\n\
             void check_lanes_{index}(int32_t number{parameters}, struct lanes_{index} r) {{\n  \
             typedef {t} T; typedef {v} V; typedef uint{bits}_t U; enum {{ W = {bits}, N = {n} }};\n  \
             const T *A = table_{v}[0], *B = A, *C = A; {taken}(void)B; (void)C;\n  \
             T E[N]; T e = 0; (void)E; (void)e;\n  {{ {code} }}\n  {compare}\n  checked++;\n  \
             if (differs) {{ failed++; printf(\"row {row:?} of {v}, case %d: %lld where C gives %lld\\n\", number, {shown}); }}\n}}",
            bits = check.of.bits(),
            code = check.c,
            row = check.row,
        );
    }
    c
}

/// `main`, which calls each row of the checks on each of its cases and
/// passes the result to its check.
fn lanes_program(checks: &[Lanes], planted: Option<(Row, Row)>) -> luminus_backend::code::Program {
    let mut written = Written::new();
    let symbol = |name: String| Some(luminus_copies::Implementation::Symbol(name.into_bytes()));
    let mut given_lane: Map<Type, Id<Declared>> = Map::default();
    for of in types() {
        let prototype = Prototype::new(vec![of.c_type()], None, Some(of.c_type()));
        let declared = written.declared(symbol(format!("given_{}", of.c())), Some(prototype));
        given_lane.insert(of, declared);
    }
    let index_type = Type {
        bytes: 8,
        signed: false,
    };
    let given_index = *given_lane.get(&index_type).expect("a given u64");
    let mut given_vector: Map<(Type, u32), Id<Declared>> = Map::default();
    let mut wide: Map<(Type, u32), Wide> = Map::default();
    let mut statements = Vec::new();
    let mut case = 0;
    for (index, check) in checks.iter().enumerate() {
        let vector = check.vector();
        let lane = *given_lane.get(&check.of).expect("a given lane");
        if check.wide() && wide.get(&(check.of, check.lanes)).is_none() {
            let first = 1 + 6 * u32::try_from(wide.len()).expect("few slots");
            let made = Wide::made(
                &mut written,
                check,
                lane,
                given_index,
                first,
                &mut statements,
            );
            wide.insert((check.of, check.lanes), made);
        }
        let opaque = (!check.wide()).then(|| {
            *given_vector
                .entry((check.of, check.lanes))
                .or_insert_with(|| {
                    written.declared(
                        symbol(format!("given_{}", check.c_vector())),
                        Some(Prototype::new(
                            vec![int(4, true)],
                            None,
                            Some(vector.clone()),
                        )),
                    )
                })
        });
        let parameters: Vec<CType> = check
            .taken
            .iter()
            .map(|kind| match kind {
                Taken::Vector => vector.clone(),
                Taken::Index => index_type.c_type(),
                Taken::Lane => check.of.c_type(),
            })
            .collect();
        let gives = if check.gives_vector {
            vector.clone()
        } else {
            check.of.c_type()
        };
        let result = CType::Record(vec![gives]);
        let ran = match planted {
            Some((own, instead)) if own == check.row => instead,
            _ => check.row,
        };
        let declared = match &check.indices {
            // The indices are a key with bytes: a parameter too.
            Some(indices) => {
                let mut parameters = parameters;
                let count = u64::try_from(indices.len()).expect("few lanes");
                parameters.push(CType::Array(Box::new(int(4, false)), count));
                let binders: Vec<u32> = (1..).take(parameters.len()).collect();
                let last = u32::try_from(parameters.len()).expect("few parameters");
                written.typed(
                    row(ran),
                    Some(Prototype::new(parameters, None, Some(result.clone()))),
                    (&binders, &[0, last]),
                    &[],
                )
            }
            None => written.keyed(
                row(ran),
                Some(Prototype::new(parameters, None, Some(result.clone()))),
                &[0],
            ),
        };
        let mut checker_parameters = vec![int(4, true)];
        checker_parameters.extend(check.taken.iter().map(|kind| match kind {
            Taken::Vector => int(4, true),
            Taken::Index => index_type.c_type(),
            Taken::Lane => check.of.c_type(),
        }));
        let by_lane = check.wide() && check.gives_vector;
        if by_lane {
            checker_parameters.push(index_type.c_type());
            checker_parameters.push(CType::Record(vec![check.of.c_type()]));
        } else {
            checker_parameters.push(result);
        }
        let checker = written.declared(
            symbol(format!("check_lanes_{index}")),
            Some(Prototype::new(checker_parameters, None, None)),
        );
        let made = wide.get(&(check.of, check.lanes));
        for operands in &check.cases {
            let mut arguments = vec![key(&mut written)];
            for (&kind, &operand) in check.taken.iter().zip(operands) {
                let opaque = match (kind, made) {
                    (Taken::Vector, Some(made)) => {
                        let place = usize::try_from(operand).expect("a place");
                        arguments.push(written.copies.node(Node::Local(made.vectors[place])));
                        continue;
                    }
                    (Taken::Vector, None) => opaque.expect("a vector C gives"),
                    (Taken::Index, _) => given_index,
                    (Taken::Lane, _) => lane,
                };
                let value = integer(&mut written, operand);
                arguments.push(written.call(opaque, &[value]));
            }
            if let Some(indices) = &check.indices {
                let items: Vec<Id<Node>> = indices
                    .iter()
                    .map(|&index| integer(&mut written, i128::from(index)))
                    .collect();
                let items = written.copies.list(&items);
                arguments.push(written.copies.node(Node::Items(items)));
            }
            statements.push((Some(Slot(0)), written.call(declared, &arguments)));
            let mut arguments = vec![integer(&mut written, case)];
            for &operand in operands {
                arguments.push(integer(&mut written, operand));
            }
            let given = written.copies.node(Node::Local(Slot(0)));
            match made {
                Some(made) if by_lane => {
                    for place in 0..check.lanes {
                        let vector = given;
                        let at = integer(&mut written, i128::from(place));
                        let at = written.call(given_index, &[at]);
                        let read = key(&mut written);
                        let read = written.call(made.extract, &[read, vector, at]);
                        let mut arguments = arguments.clone();
                        arguments.push(integer(&mut written, i128::from(place)));
                        arguments.push(read);
                        statements.push((None, written.call(checker, &arguments)));
                    }
                }
                _ => {
                    arguments.push(given);
                    statements.push((None, written.call(checker, &arguments)));
                }
            }
            case += 1;
        }
    }
    let slots = 1 + u32::try_from(wide.len() * 6).expect("few slots");
    written.framed(&statements, slots, None).expect("lowered")
}

/// The key a row takes first: the empty record.
fn key(written: &mut Written) -> Id<Node> {
    let fields = written.copies.list(&[]);
    written.copies.node(Node::Constructed {
        constructor: 0,
        fields,
    })
}

/// The vectors of a wide type, made once from their lanes into slots,
/// and the row that reads a lane of one.
struct Wide {
    vectors: Vec<Slot>,
    extract: Id<Declared>,
}

impl Wide {
    fn made(
        written: &mut Written,
        check: &Lanes,
        lane: Id<Declared>,
        given_index: Id<Declared>,
        first: u32,
        statements: &mut Vec<(Option<Slot>, Id<Node>)>,
    ) -> Self {
        let vector = check.vector();
        let index = CType::Number {
            bytes: 8,
            signed: false,
        };
        let given = |c_type: CType| Some(CType::Record(vec![c_type]));
        let splat = written.keyed(
            row(Row::Splat),
            Some(Prototype::new(
                vec![check.of.c_type()],
                None,
                given(vector.clone()),
            )),
            &[0],
        );
        let insert = written.keyed(
            row(Row::Insert),
            Some(Prototype::new(
                vec![vector.clone(), index.clone(), check.of.c_type()],
                None,
                given(vector.clone()),
            )),
            &[0],
        );
        let extract = written.keyed(
            row(Row::Extract),
            Some(Prototype::new(
                vec![vector, index],
                None,
                given(check.of.c_type()),
            )),
            &[0],
        );
        let slots: Vec<Slot> = (0..6).map(|place| Slot(first + place)).collect();
        for (lanes, &slot) in vectors(check.of, check.lanes).iter().zip(&slots) {
            let opaque = |written: &mut Written, value: i128, given: Id<Declared>| {
                let value = integer(written, value);
                written.call(given, &[value])
            };
            let first = opaque(written, lanes[0], lane);
            let made_key = key(written);
            let mut made = written.call(splat, &[made_key, first]);
            for (place, &value) in lanes.iter().enumerate().skip(1) {
                let field = made;
                let at = opaque(written, i128::try_from(place).expect("a lane"), given_index);
                let value = opaque(written, value, lane);
                let made_key = key(written);
                made = written.call(insert, &[made_key, field, at, value]);
            }
            let field = made;
            statements.push((Some(slot), field));
        }
        Self {
            vectors: slots,
            extract,
        }
    }
}

/// Runs the checks of the operations of `simd.lus` on vectors of `bits`.
fn lanes_agree(bits: u32) {
    let checks = lanes_checks(bits);
    let count: usize = checks.iter().map(Lanes::counted).sum();
    let program = lanes_program(&checks, None);
    let name = format!("lanes_{bits}");
    for printed in printed(&name, &program, &c_lanes(&checks), &["-O0", "-O2"], true) {
        assert_eq!(printed, format!("{count} checked, 0 failed\n"));
    }
}

#[test]
fn every_lane_operation_of_simd_gives_what_c_gives_in_vectors_of_128_bits() {
    lanes_agree(128);
}

#[test]
fn every_lane_operation_of_simd_gives_what_c_gives_in_vectors_of_256_bits() {
    lanes_agree(256);
}

/// A reduction to the least lane run as one to the greatest is seen.
#[test]
fn a_lane_row_planted_wrong_is_seen() {
    let checks: Vec<Lanes> = lanes_checks(128)
        .into_iter()
        .filter(|check| check.row == Row::ReduceMinimum)
        .collect();
    let program = lanes_program(&checks, Some((Row::ReduceMinimum, Row::ReduceMaximum)));
    for printed in printed(
        "lanes_planted",
        &program,
        &c_lanes(&checks),
        &["-O0"],
        false,
    ) {
        assert!(
            !printed.ends_with(" 0 failed\n"),
            "a least lane run as the greatest passed:\n{printed}"
        );
    }
}
