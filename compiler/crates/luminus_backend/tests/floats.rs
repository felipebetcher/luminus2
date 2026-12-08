//! Each row of `floats.lus` gives what C gives, at each precision: copies
//! written by hand call the row on floats made by `from_bits` of bits a C
//! function gives, which the optimizer cannot see into, and pass the
//! result whole to a C check. The floats are the edges of the format: both
//! zeros, one and its negation, the least and the greatest subnormal, the
//! least normal, the greatest finite, both infinities, a quiet NaN, a
//! negative NaN with a payload, a signalling NaN, a third, which rounds,
//! and integers past the digits of the format.
//!
//! A decision of the order, of the sign and of a class is taken apart by
//! a `match` into its tag, 0 for `.Yes`, which is compared with C's
//! comparison, `signbit`, `isnan`, `isinf` and `fpclassify`.
//!
//! The check compares bits. Where C gives a NaN, a row whose text gives
//! "any NaN" may give another NaN; a row that changes the sign bit and no
//! other, `to_bits` and the conversions to integers are compared bit for
//! bit always. The C is built with `-ffp-contract=off`, so it fuses no
//! product into a sum that the row's text does not, and the program at
//! `-O0` and at `-O2`. A sum planted as a difference, and a decision of
//! `<` as one of `<=`, are seen to fail.

mod clang;
mod integer_types;
mod values;
mod written;

use clang::printed;
use integer_types::{Type, types};
use luminus_copies::{CType, Declared, Implementation, Node, Prototype, Row, Slot};
use luminus_structures::{Id, Map};
use std::fmt::Write as _;
use values::{decision, integer, tag};
use written::{Written, int, row};

/// A scalar a row takes or gives.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Scalar {
    /// A float of these bytes.
    Float(u8),
    Integer(Type),
    /// A `Decision`, which crosses as its tag, a byte: 0 for `.Yes`.
    Decision,
}

impl Scalar {
    fn c(self) -> String {
        match self {
            Self::Float(4) => "float".to_owned(),
            Self::Float(_) => "double".to_owned(),
            Self::Integer(of) => of.c(),
            Self::Decision => "uint8_t".to_owned(),
        }
    }

    fn c_type(self) -> CType {
        match self {
            Self::Float(bytes) => CType::Float { bytes },
            Self::Integer(of) => of.c_type(),
            Self::Decision => decision(),
        }
    }

    /// What C is given of a value of it: the bits of a float, unsigned.
    fn given(self) -> Type {
        match self {
            Self::Float(bytes) => Type {
                bytes,
                signed: false,
            },
            Self::Integer(of) => of,
            Self::Decision => Type {
                bytes: 1,
                signed: false,
            },
        }
    }

    fn bits(self) -> u32 {
        self.given().bits()
    }

    /// The values at its edges: of a float, its bits.
    fn edges(self) -> Vec<i128> {
        match self {
            Self::Float(4) => [
                0x0000_0000,
                0x8000_0000,
                0x3f80_0000,
                0xbf80_0000,
                0x0000_0001,
                0x007f_ffff,
                0x0080_0000,
                0x7f7f_ffff,
                0x7f80_0000,
                0xff80_0000,
                0x7fc0_0000,
                0xffc0_0123,
                0x7f80_0001,
                0x3eaa_aaab,
                0x4b80_0001,
                0x4f00_0000_u32,
            ]
            .map(i128::from)
            .to_vec(),
            Self::Float(_) => [
                0x0000_0000_0000_0000,
                0x8000_0000_0000_0000,
                0x3ff0_0000_0000_0000,
                0xbff0_0000_0000_0000,
                0x0000_0000_0000_0001,
                0x000f_ffff_ffff_ffff,
                0x0010_0000_0000_0000,
                0x7fef_ffff_ffff_ffff,
                0x7ff0_0000_0000_0000,
                0xfff0_0000_0000_0000,
                0x7ff8_0000_0000_0000,
                0xfff8_0000_0000_0123,
                0x7ff0_0000_0000_0001,
                0x3fd5_5555_5555_5555,
                0x4340_0000_0000_0001,
                0x43e0_0000_0000_0000_u64,
            ]
            .map(i128::from)
            .to_vec(),
            // The edges of an integer, and the integers just past the
            // digits of each format, which round.
            Self::Integer(of) => {
                let mut edges = of.edges();
                for past in [(1 << 24) + 1, (1 << 53) + 1] {
                    for value in [past, -past] {
                        if of.holds(value) {
                            edges.push(value);
                        }
                    }
                }
                edges
            }
            Self::Decision => Vec::new(),
        }
    }

    /// The result a row of it gives: a float or an integer in a record
    /// of one field, as its declaration gives a tuple, and a decision
    /// whole.
    fn result(self) -> CType {
        match self {
            Self::Float(_) | Self::Integer(_) => CType::Record(vec![self.c_type()]),
            Self::Decision => self.c_type(),
        }
    }
}

const SINGLE: Scalar = Scalar::Float(4);
const DOUBLE: Scalar = Scalar::Float(8);

/// Whether a NaN C gives may be any NaN of the row.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Nan {
    Any,
    Bits,
}

/// A row at its types, the C that sets `e0` from `a`, `b` and `c` of
/// type `T` (`U` the unsigned type of its width, `W` its bits, `R` the
/// type of the result), and the operands it is given.
struct Check {
    row: Row,
    from: Scalar,
    to: Scalar,
    operands: usize,
    c: String,
    nan: Nan,
    cases: Vec<Vec<i128>>,
}

/// Every list of `count` values of `edges`.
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

fn check(row: Row, from: Scalar, to: Scalar, operands: usize, c: &str, nan: Nan) -> Check {
    let mut edges = from.edges();
    // The products of three are many: a fused product is given eight of
    // the edges, a NaN and an infinity among them.
    if operands == 3 {
        edges = [0, 1, 2, 3, 4, 8, 10, 13]
            .map(|place| edges[place])
            .to_vec();
    }
    Check {
        row,
        from,
        to,
        operands,
        c: c.to_owned(),
        nan,
        cases: every(&edges, operands),
    }
}

/// The C of a saturating conversion of a float to an integer type: zero
/// of a NaN, the ends of the range past them, and the value rounded
/// towards zero inside them.
fn saturated(to: Type) -> String {
    let bits = to.bits();
    let (highest, lowest, high, below) = if to.signed {
        (
            format!("{}LL", to.highest()),
            format!("(-{}LL - 1)", to.highest()),
            format!("0x1p{}", bits - 1),
            format!("a < -0x1p{}", bits - 1),
        )
    } else {
        (
            format!("{}ULL", to.highest()),
            "0".to_owned(),
            format!("0x1p{bits}"),
            "a <= -1.0".to_owned(),
        )
    };
    format!("e0 = a != a ? 0 : a >= {high} ? (R){highest} : {below} ? (R){lowest} : (R)a;")
}

fn checks() -> Vec<Check> {
    let mut checks = Vec::new();
    for precision in [SINGLE, DOUBLE] {
        let binary = |row, c| check(row, precision, precision, 2, c, Nan::Any);
        let decision = |row, c| check(row, precision, Scalar::Decision, 2, c, Nan::Bits);
        checks.push(decision(Row::DecideBefore, "e0 = a < b ? 0 : 1;"));
        checks.push(decision(Row::DecideBeforeOrSame, "e0 = a <= b ? 0 : 1;"));
        checks.push(decision(Row::DecideSame, "e0 = a == b ? 0 : 1;"));
        checks.push(decision(Row::DecideNotSame, "e0 = a != b ? 0 : 1;"));
        let class = |row, c| check(row, precision, Scalar::Decision, 1, c, Nan::Bits);
        checks.push(class(Row::IsNegative, "e0 = signbit(a) ? 0 : 1;"));
        checks.push(class(Row::IsNan, "e0 = isnan(a) ? 0 : 1;"));
        checks.push(class(Row::IsInfinite, "e0 = isinf(a) ? 0 : 1;"));
        checks.push(class(Row::IsZero, "e0 = fpclassify(a) == FP_ZERO ? 0 : 1;"));
        checks.push(class(
            Row::IsSubnormal,
            "e0 = fpclassify(a) == FP_SUBNORMAL ? 0 : 1;",
        ));
        checks.push(binary(Row::FloatSum, "e0 = a + b;"));
        checks.push(binary(Row::FloatDifference, "e0 = a - b;"));
        checks.push(binary(Row::FloatProduct, "e0 = a * b;"));
        checks.push(binary(Row::FloatQuotient, "e0 = a / b;"));
        checks.push(check(
            Row::CopySign,
            precision,
            precision,
            2,
            "U x = bits(&a), y = bits(&b); U s = (U)1 << (W - 1); x = (x & ~s) | (y & s); memcpy(&e0, &x, sizeof x);",
            Nan::Bits,
        ));
        checks.push(check(
            Row::FloatNegation,
            precision,
            precision,
            1,
            "U x = bits(&a) ^ ((U)1 << (W - 1)); memcpy(&e0, &x, sizeof x);",
            Nan::Bits,
        ));
        checks.push(check(
            Row::FloatAbsolute,
            precision,
            precision,
            1,
            "U x = bits(&a) & ~((U)1 << (W - 1)); memcpy(&e0, &x, sizeof x);",
            Nan::Bits,
        ));
        checks.push(check(
            Row::SquareRoot,
            precision,
            precision,
            1,
            "e0 = sqrt(a);",
            Nan::Any,
        ));
        checks.push(check(
            Row::FusedMultiplyAdd,
            precision,
            precision,
            3,
            "e0 = fma(a, b, c);",
            Nan::Any,
        ));
        let bits = Scalar::Integer(precision.given());
        checks.push(check(
            Row::BitsOfFloat,
            precision,
            bits,
            1,
            "e0 = bits(&a);",
            Nan::Bits,
        ));
        for to in types() {
            checks.push(check(
                Row::IntegerOfFloat,
                precision,
                Scalar::Integer(to),
                1,
                &saturated(to),
                Nan::Bits,
            ));
            checks.push(check(
                Row::FloatOfInteger,
                Scalar::Integer(to),
                precision,
                1,
                "e0 = (R)a;",
                Nan::Bits,
            ));
        }
    }
    checks.push(check(
        Row::FloatOfFloat,
        SINGLE,
        DOUBLE,
        1,
        "e0 = (R)a;",
        Nan::Any,
    ));
    checks.push(check(
        Row::FloatOfFloat,
        DOUBLE,
        SINGLE,
        1,
        "e0 = (R)a;",
        Nan::Any,
    ));
    checks
}

/// The C that checks each result, and prints the count of checks and of
/// those that failed when the program ends.
fn c_checks(checks: &[Check]) -> String {
    let mut c = String::from(
        "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n#include <tgmath.h>\n\
         static int checked, failed;\n\
         #define bits(at) ({ U x_; memcpy(&x_, (at), sizeof x_); x_; })\n\
         static unsigned long long raw(const void *at, int bytes) { unsigned long long x = 0; memcpy(&x, at, bytes); return x; }\n\
         __attribute__((destructor)) static void counted(void) { printf(\"%d checked, %d failed\\n\", checked, failed); }\n",
    );
    for given in [4, 8] {
        let t = format!("uint{}_t", given * 8);
        let _ = writeln!(
            c,
            "__attribute__((noinline)) {t} given_{t}({t} x) {{ return x; }}"
        );
    }
    for of in types() {
        if of.signed || of.bytes < 4 {
            let t = of.c();
            let _ = writeln!(
                c,
                "__attribute__((noinline)) {t} given_{t}({t} x) {{ return x; }}"
            );
        }
    }
    for (index, check) in checks.iter().enumerate() {
        let (t, r) = (check.from.c(), check.to.c());
        let given = check.from.given().c();
        let names = ["a", "b", "c"];
        let parameters: String = names[..check.operands]
            .iter()
            .map(|name| format!(", {given} {name}_given"))
            .collect();
        let taken: String = names[..check.operands]
            .iter()
            .map(|name| format!("T {name}; memcpy(&{name}, &{name}_given, sizeof {name}); "))
            .collect();
        let differs = match (check.to, check.nan) {
            (Scalar::Float(_), Nan::Any) => {
                "(e0 != e0 ? r.v0 == r.v0 : raw(&r.v0, sizeof e0) != raw(&e0, sizeof e0))"
            }
            _ => "raw(&r.v0, sizeof e0) != raw(&e0, sizeof e0)",
        };
        let _ = writeln!(
            c,
            "struct result_{index} {{ {r} v0; }};\n\
             void check_{index}(int32_t number{parameters}, struct result_{index} r) {{\n  \
             typedef {t} T; typedef uint{bits}_t U; typedef {r} R; enum {{ W = {bits} }};\n  \
             {taken}R e0;\n  {{ {code} }}\n  checked++;\n  \
             if ({differs}) {{ failed++; printf(\"row {row:?} of {t} to {r}, case %d: %llx where C gives %llx\\n\", \
             number, raw(&r.v0, sizeof e0), raw(&e0, sizeof e0)); }}\n}}",
            bits = check.from.bits(),
            code = check.c,
            row = check.row,
        );
    }
    c
}

/// `main`, which calls each row of the checks on each of its cases and
/// passes the result to its check. `planted` gives a check the row named
/// in place of its own.
fn program(checks: &[Check], planted: Option<(Row, Row)>) -> luminus_backend::code::Program {
    let mut written = Written::new();
    let symbol = |name: String| Some(Implementation::Symbol(name.into_bytes()));
    // The C function that gives each type its values, and the float of
    // the bits of each precision.
    let mut given: Map<Type, Id<Declared>> = Map::default();
    let mut from_bits: Map<u8, Id<Declared>> = Map::default();
    for check in checks {
        let of = check.from.given();
        if !given.contains_key(&of) {
            let prototype = Prototype::new(vec![of.c_type()], None, Some(of.c_type()));
            let declared = written.declared(symbol(format!("given_{}", of.c())), Some(prototype));
            given.insert(of, declared);
        }
        if let Scalar::Float(bytes) = check.from
            && !from_bits.contains_key(&bytes)
        {
            let prototype = Prototype::new(
                vec![of.c_type()],
                None,
                Some(CType::Record(vec![CType::Float { bytes }])),
            );
            from_bits.insert(
                bytes,
                written.declared(row(Row::FloatOfBits), Some(prototype)),
            );
        }
    }
    let mut statements = Vec::new();
    let mut case = 0;
    for (index, check) in checks.iter().enumerate() {
        let ran = match planted {
            Some((own, instead)) if own == check.row => instead,
            _ => check.row,
        };
        let parameters = vec![check.from.c_type(); check.operands];
        let result = check.to.result();
        let declared = written.keyed(
            row(ran),
            Some(Prototype::new(parameters, None, Some(result.clone()))),
            &[0],
        );
        let mut checker_parameters = vec![int(4, true)];
        checker_parameters.extend(vec![check.from.given().c_type(); check.operands]);
        checker_parameters.push(match check.to {
            // A variant crosses to no C symbol yet: its tag does, taken
            // apart by a `match`.
            Scalar::Decision => CType::Record(vec![int(1, false)]),
            Scalar::Float(_) | Scalar::Integer(_) => result,
        });
        let checker = written.declared(
            symbol(format!("check_{index}")),
            Some(Prototype::new(checker_parameters, None, None)),
        );
        let opaque = *given.get(&check.from.given()).expect("a given function");
        for operands in &check.cases {
            // The keys lead, as in the declarations: one is enough to be
            // left out.
            let fields = written.copies.list(&[]);
            let key = written.copies.node(Node::Constructed {
                constructor: 0,
                fields,
            });
            let mut arguments = vec![key];
            for &operand in operands {
                let value = integer(&mut written, operand);
                let value = written.call(opaque, &[value]);
                arguments.push(match check.from {
                    Scalar::Float(bytes) => {
                        let made = *from_bits.get(&bytes).expect("a from_bits");
                        written.call(made, &[value])
                    }
                    Scalar::Integer(_) | Scalar::Decision => value,
                });
            }
            statements.push((Some(Slot(0)), written.call(declared, &arguments)));
            let mut arguments = vec![integer(&mut written, case)];
            for &operand in operands {
                arguments.push(integer(&mut written, operand));
            }
            let made = written.copies.node(Node::Local(Slot(0)));
            arguments.push(match check.to {
                Scalar::Decision => tag(&mut written, made),
                Scalar::Float(_) | Scalar::Integer(_) => made,
            });
            statements.push((None, written.call(checker, &arguments)));
            case += 1;
        }
    }
    written.framed(&statements, 1, None).expect("lowered")
}

#[test]
fn every_row_of_floats_gives_what_c_gives_at_the_edges_of_each_format() {
    let checks = checks();
    let count: usize = checks.iter().map(|check| check.cases.len()).sum();
    let program = program(&checks, None);
    let c = c_checks(&checks);
    for printed in printed("floats", &program, &c, &["-O0", "-O2"], true) {
        assert_eq!(printed, format!("{count} checked, 0 failed\n"));
    }
}

/// A row run as another is seen: the check is not blind to a row. A sum
/// run as a difference, a decision of `<` run as one of `<=`, which
/// differ only where the floats are the same, as -0.0 and +0.0 are, and
/// a zero taken for a subnormal.
#[test]
fn a_float_row_planted_wrong_is_seen() {
    for (own, instead) in [
        (Row::FloatSum, Row::FloatDifference),
        (Row::DecideBefore, Row::DecideBeforeOrSame),
        (Row::IsZero, Row::IsSubnormal),
    ] {
        let checks: Vec<Check> = checks()
            .into_iter()
            .filter(|check| check.row == own)
            .collect();
        let program = program(&checks, Some((own, instead)));
        let c = c_checks(&checks);
        for printed in printed("floats_planted", &program, &c, &["-O0"], false) {
            assert!(
                !printed.ends_with(" 0 failed\n"),
                "{own:?} run as {instead:?} passed:\n{printed}"
            );
        }
    }
}
