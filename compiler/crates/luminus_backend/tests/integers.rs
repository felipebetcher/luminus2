//! Each row of `fixed_integers.lus` that is an instruction gives what C
//! gives, at each sign and width it takes: copies written by hand call
//! the row on the values at the edges of its type (0, 1, the width less
//! one, the highest signed value, the sign bit, every bit set), each
//! operand through a C function the optimizer cannot see into, and pass
//! the result whole to a C check that computes the same in plain C. A
//! value a row owes not to take (a sum past its type, a divisor of zero,
//! a count past the width, a conversion that does not fit) is not given.
//!
//! The text is built at `-O0` and at `-O2`, where a fact the row does
//! not hold would let LLVM change the answer. A row planted wrong is seen
//! to fail. What `clang` writes goes under `compiler/target/tmp`.

mod written;

use luminus_backend::llvm::llvm_text;
use luminus_backend::target::triple;
use luminus_copies::{CType, Declared, Node, Prototype, Row, Slot};
use luminus_structures::{Id, Map};
use luminus_target::Target;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use written::{Written, int, row};

/// An integer type of the library.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Type {
    bytes: u8,
    signed: bool,
}

impl Type {
    fn bits(self) -> u32 {
        u32::from(self.bytes) * 8
    }

    fn lowest(self) -> i128 {
        if self.signed {
            -(1 << (self.bits() - 1))
        } else {
            0
        }
    }

    fn highest(self) -> i128 {
        let bits = if self.signed {
            self.bits() - 1
        } else {
            self.bits()
        };
        (1 << bits) - 1
    }

    fn holds(self, value: i128) -> bool {
        self.lowest() <= value && value <= self.highest()
    }

    fn c(self) -> String {
        format!("{}int{}_t", if self.signed { "" } else { "u" }, self.bits())
    }

    fn c_type(self) -> CType {
        int(self.bytes, self.signed)
    }

    /// The constructor of `Sign` and of `Width` it is, by place.
    fn keys(self) -> [u32; 2] {
        [
            u32::from(self.signed),
            u32::from(self.bytes).trailing_zeros(),
        ]
    }

    /// The values at the edges of the type.
    fn edges(self) -> Vec<i128> {
        let bits = self.bits();
        let sign = 1i128 << (bits - 1);
        [0, 1, i128::from(bits) - 1, sign - 1, sign, (1 << bits) - 1]
            .into_iter()
            .map(|pattern| {
                if self.signed && pattern >= sign {
                    pattern - (1 << bits)
                } else {
                    pattern
                }
            })
            .collect()
    }
}

fn types() -> Vec<Type> {
    let mut types = Vec::new();
    for bytes in [1, 2, 4, 8] {
        for signed in [false, true] {
            types.push(Type { bytes, signed });
        }
    }
    types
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
}

/// A row, its shape, the proofs after its operands, and the C that sets
/// `e0` (and `e1`) from `a`, `b` and `c`, of type `T`, `U` the unsigned
/// type of its width, `W` its bits, and `R` the type of the result.
struct Instruction {
    row: Row,
    shape: Shape,
    proofs: usize,
    c: &'static str,
}

const fn instruction(row: Row, shape: Shape, proofs: usize, c: &'static str) -> Instruction {
    Instruction {
        row,
        shape,
        proofs,
        c,
    }
}

const INSTRUCTIONS: &[Instruction] = &[
    instruction(Row::Sum, Shape::Binary, 2, "e0 = (T)(a + b);"),
    instruction(Row::Difference, Shape::Binary, 2, "e0 = (T)(a - b);"),
    instruction(Row::Product, Shape::Binary, 2, "e0 = (T)(a * b);"),
    instruction(Row::Quotient, Shape::Binary, 2, "e0 = (T)(a / b);"),
    instruction(Row::Remainder, Shape::Binary, 2, "e0 = (T)(a % b);"),
    instruction(Row::Minimum, Shape::Binary, 0, "e0 = a < b ? a : b;"),
    instruction(Row::Maximum, Shape::Binary, 0, "e0 = a < b ? b : a;"),
    instruction(Row::And, Shape::Binary, 0, "e0 = (T)(a & b);"),
    instruction(Row::Or, Shape::Binary, 0, "e0 = (T)(a | b);"),
    instruction(Row::Xor, Shape::Binary, 0, "e0 = (T)(a ^ b);"),
    instruction(
        Row::ShiftLeft,
        Shape::Binary,
        2,
        "e0 = (T)(U)((uint64_t)(U)a << b);",
    ),
    instruction(Row::ShiftRight, Shape::Binary, 2, "e0 = (T)(a >> b);"),
    instruction(
        Row::WrappingSum,
        Shape::Binary,
        0,
        "e0 = (T)(U)((uint64_t)(U)a + (uint64_t)(U)b);",
    ),
    instruction(
        Row::WrappingDifference,
        Shape::Binary,
        0,
        "e0 = (T)(U)((uint64_t)(U)a - (uint64_t)(U)b);",
    ),
    instruction(
        Row::WrappingProduct,
        Shape::Binary,
        0,
        "e0 = (T)(U)((uint64_t)(U)a * (uint64_t)(U)b);",
    ),
    instruction(
        Row::RotateLeft,
        Shape::Binary,
        0,
        "e0 = (T)rotated((U)a, (U)b % W, W);",
    ),
    instruction(
        Row::RotateRight,
        Shape::Binary,
        0,
        "e0 = (T)rotated((U)a, (W - (U)b % W) % W, W);",
    ),
    instruction(Row::Not, Shape::Unary, 0, "e0 = (T)~a;"),
    instruction(Row::CountOnes, Shape::Unary, 0, "e0 = (T)ones((U)a, W);"),
    instruction(
        Row::CountLeadingZeros,
        Shape::Unary,
        0,
        "e0 = (T)leading((U)a, W);",
    ),
    instruction(
        Row::CountTrailingZeros,
        Shape::Unary,
        0,
        "e0 = (T)trailing((U)a, W);",
    ),
    instruction(Row::SwapBytes, Shape::Unary, 0, "e0 = (T)swapped((U)a, W);"),
    instruction(
        Row::ReverseBits,
        Shape::Unary,
        0,
        "e0 = (T)reversed((U)a, W);",
    ),
    instruction(
        Row::WideProduct,
        Shape::Wide { operands: 2 },
        0,
        "unsigned __int128 w = (unsigned __int128)a * b; e0 = (T)w; e1 = (T)(w >> W);",
    ),
    instruction(
        Row::SumWithCarry,
        Shape::Wide { operands: 3 },
        1,
        "unsigned __int128 w = (unsigned __int128)a + b + c; e0 = (T)w; e1 = (T)(w >> W);",
    ),
    instruction(
        Row::DifferenceWithBorrow,
        Shape::Wide { operands: 3 },
        1,
        "__int128 w = (__int128)a - b - c; e0 = (T)w; e1 = (T)(w < 0);",
    ),
    instruction(Row::Convert, Shape::Convert, 2, "e0 = (R)a;"),
    instruction(Row::WrappingConvert, Shape::Convert, 0, "e0 = (R)a;"),
];

/// Whether the row owes nothing these operands break: what its
/// declaration asks of them.
fn owes_nothing(row: Row, from: Type, to: Type, operands: &[i128]) -> bool {
    let (a, b) = (operands[0], operands.get(1).copied().unwrap_or(0));
    match row {
        Row::Sum => from.holds(a + b),
        Row::Difference => from.holds(a - b),
        Row::Product => a.checked_mul(b).is_some_and(|product| from.holds(product)),
        Row::Quotient | Row::Remainder => b != 0 && !(a == from.lowest() && b == -1),
        Row::ShiftLeft | Row::ShiftRight => 0 <= b && b < i128::from(from.bits()),
        Row::SumWithCarry | Row::DifferenceWithBorrow => operands[2] <= 1,
        Row::Convert => to.holds(a),
        Row::Puts
        | Row::Exit
        | Row::TextAddress
        | Row::Minimum
        | Row::Maximum
        | Row::And
        | Row::Or
        | Row::Xor
        | Row::WrappingSum
        | Row::WrappingDifference
        | Row::WrappingProduct
        | Row::Not
        | Row::CountOnes
        | Row::CountLeadingZeros
        | Row::CountTrailingZeros
        | Row::SwapBytes
        | Row::ReverseBits
        | Row::RotateLeft
        | Row::RotateRight
        | Row::WideProduct
        | Row::WrappingConvert
        | Row::ByteOfNumber
        | Row::NumberOfByte
        | Row::NumberOfAddress => true,
    }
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
            Shape::Binary => 2,
            Shape::Unary | Shape::Convert => 1,
            Shape::Wide { operands } => operands,
        }
    }

    fn result_count(&self) -> usize {
        match self.shape {
            Shape::Wide { .. } => 2,
            Shape::Binary | Shape::Unary | Shape::Convert => 1,
        }
    }

    fn result(&self) -> CType {
        CType::Record(vec![self.to.c_type(); self.result_count()])
    }

    fn keys(&self) -> Vec<u32> {
        match self.shape {
            Shape::Binary | Shape::Unary => self.from.keys().to_vec(),
            Shape::Wide { .. } => vec![self.from.keys()[1]],
            Shape::Convert => [self.from.keys(), self.to.keys()].concat(),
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
                Shape::Wide { .. } if from.signed => continue,
                Shape::Binary | Shape::Unary | Shape::Wide { .. } => vec![from],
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
                    .filter(|operands| owes_nothing(instruction.row, from, to, operands))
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
    let mut c = String::from(
        "#include <stdint.h>\n#include <stdio.h>\n\
         static int checked, failed;\n\
         static uint64_t ones(uint64_t x, int w) { int n = 0; for (int i = 0; i < w; i++) n += (x >> i) & 1; return n; }\n\
         static uint64_t leading(uint64_t x, int w) { int n = 0; for (int i = w - 1; i >= 0 && !((x >> i) & 1); i--) n++; return n; }\n\
         static uint64_t trailing(uint64_t x, int w) { int n = 0; for (int i = 0; i < w && !((x >> i) & 1); i++) n++; return n; }\n\
         static uint64_t swapped(uint64_t x, int w) { uint64_t r = 0; for (int i = 0; i < w / 8; i++) r = (r << 8) | ((x >> (8 * i)) & 0xff); return r; }\n\
         static uint64_t reversed(uint64_t x, int w) { uint64_t r = 0; for (int i = 0; i < w; i++) r = (r << 1) | ((x >> i) & 1); return r; }\n\
         static uint64_t rotated(uint64_t x, uint64_t s, int w) { uint64_t mask = w == 64 ? ~0ull : (1ull << w) - 1; return s == 0 ? x : ((x << s) | (x >> (w - s))) & mask; }\n\
         __attribute__((destructor)) static void counted(void) { printf(\"%d checked, %d failed\\n\", checked, failed); }\n",
    );
    for from in types() {
        let t = from.c();
        let _ = writeln!(
            c,
            "__attribute__((noinline)) {t} given_{t}({t} x) {{ return x; }}"
        );
    }
    for (index, check) in checks.iter().enumerate() {
        let (t, r) = (check.from.c(), check.to.c());
        let fields: String = (0..check.result_count())
            .map(|field| format!(" {r} v{field};"))
            .collect();
        let _ = writeln!(c, "struct result_{index} {{{fields} }};");
        let names = ["a", "b", "c"];
        let parameters: String = names[..check.operand_count()]
            .iter()
            .map(|name| format!(", {t} {name}"))
            .collect();
        let differs = (0..check.result_count())
            .map(|field| format!("r.v{field} != e{field}"))
            .collect::<Vec<_>>()
            .join(" || ");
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
    let _ = c;
    c
}

/// A number of the copies.
fn number(written: &mut Written, value: i128) -> Id<Node> {
    let magnitude = value.unsigned_abs();
    let words: Vec<u32> = [magnitude as u32, (magnitude >> 32) as u32]
        .into_iter()
        .take(if magnitude >> 32 == 0 { 1 } else { 2 })
        .collect();
    written.number(value < 0, &words)
}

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
        let declared = written.declared(
            row(ran),
            Some(Prototype::new(
                parameters.clone(),
                None,
                Some(check.result()),
            )),
        );
        let mut checker_parameters = vec![int(4, true)];
        checker_parameters.extend(parameters);
        checker_parameters.push(check.result());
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
                let value = number(&mut written, operand);
                arguments.push(written.call(opaque, &[value]));
            }
            for _ in 0..check.proofs {
                arguments.push(written.erased());
            }
            statements.push((Some(Slot(0)), written.call(declared, &arguments)));
            let mut arguments = vec![number(&mut written, case)];
            for &operand in operands {
                arguments.push(number(&mut written, operand));
            }
            arguments.push(written.copies.node(Node::Local(Slot(0))));
            statements.push((None, written.call(checker, &arguments)));
            case += 1;
        }
    }
    written.main(&statements, 1).expect("lowered")
}

/// What a program and its C print, `name` its files, on this machine
/// at each level of optimization; on every other target, where
/// `elsewhere`, its text is only built.
fn printed(
    name: &str,
    program: &luminus_backend::code::Program,
    c: &str,
    levels: &[&str],
    elsewhere: bool,
) -> Vec<String> {
    let folder = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let source = folder.join(format!("{name}.c"));
    std::fs::write(&source, c).expect("the C is written");
    let mut printed = Vec::new();
    for target in Target::ALL {
        let host = Target::host() == Some(target);
        if !host && !elsewhere {
            continue;
        }
        let emitted = folder.join(format!("{name}.{}.ll", target.name()));
        std::fs::write(&emitted, llvm_text(program, target).expect("emitted"))
            .expect("the text is written");
        for level in levels {
            let mut command = Command::new("clang");
            command
                .arg(format!("--target={}", triple(target)))
                .args([*level, "-Wno-override-module", "-x", "ir"])
                .arg(&emitted)
                .stdin(Stdio::null());
            let output = if host {
                command.args(["-x", "c", "-O0"]).arg(&source);
                folder.join(format!("{name}.{}{level}", target.name()))
            } else {
                command.arg("-c");
                folder.join(format!("{name}.{}{level}.o", target.name()))
            };
            let built = command.arg("-o").arg(&output).output().expect("clang runs");
            assert!(
                built.status.success(),
                "clang refused {name} for {} at {level}:\n{}",
                target.name(),
                String::from_utf8_lossy(&built.stderr)
            );
            if host {
                let ran = Command::new(&output).output().expect("the checks run");
                assert!(
                    ran.status.success(),
                    "the checks ended with {:?}",
                    ran.status
                );
                printed.push(String::from_utf8_lossy(&ran.stdout).into_owned());
            }
        }
    }
    printed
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

/// A sum run as a difference is seen: the check is not blind to a row.
#[test]
fn a_row_planted_wrong_is_seen() {
    let checks: Vec<Check> = checks()
        .into_iter()
        .filter(|check| check.row == Row::Sum)
        .collect();
    let program = program(&checks, Some((Row::Sum, Row::Difference)));
    for printed in printed("planted", &program, &c_checks(&checks), &["-O0"], false) {
        assert!(
            !printed.ends_with(" 0 failed\n"),
            "a sum run as a difference passed:\n{printed}"
        );
    }
}

/// `number` and `value` of `bytes.lus` keep the bits of each `u8`, and
/// `address` of `memory.lus` is the number C reads of an address.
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
    let mut statements = Vec::new();
    let local = |written: &mut Written, slot| written.copies.node(Node::Local(Slot(slot)));
    let edges = Type {
        bytes: 1,
        signed: false,
    }
    .edges();
    for &edge in &edges {
        let operand = number(&mut written, edge);
        let operand = written.call(given, &[operand]);
        statements.push((Some(Slot(0)), written.call(byte, &[operand])));
        let held = local(&mut written, 0);
        statements.push((Some(Slot(1)), written.call(value, &[held])));
        let arguments = [
            number(&mut written, edge),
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
    let program = written.main(&statements, 4).expect("lowered");
    let c = "#include <stdint.h>\n#include <stdio.h>\n\
             static int checked, failed;\n\
             static int cell;\n\
             __attribute__((noinline)) uint8_t given_byte(uint8_t n) { return n; }\n\
             __attribute__((noinline)) void *some_address(void) { return &cell; }\n\
             void check_byte(uint8_t n, unsigned char byte, uint8_t value) { checked++; \
             if (byte != n || value != n) { failed++; printf(\"%u: %u, %u\\n\", n, byte, value); } }\n\
             void check_address(void *at, uint64_t number) { checked++; \
             if (number != (uint64_t)(uintptr_t)at) { failed++; printf(\"%p: %llx\\n\", at, (unsigned long long)number); } }\n\
             __attribute__((destructor)) static void counted(void) { printf(\"%d checked, %d failed\\n\", checked, failed); }\n";
    for printed in printed("scalars", &program, c, &["-O0", "-O2"], true) {
        assert_eq!(printed, format!("{} checked, 0 failed\n", edges.len() + 1));
    }
}
