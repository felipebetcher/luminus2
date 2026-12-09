//! Every C prototype crosses as `clang` says, on each target. The
//! prototypes are generated, not taken from the library: each scalar
//! alone, as a parameter and as the result; structs of one to five fields
//! that mix them, nested, with arrays, packed fields and vectors; runs of
//! one type around 16 bytes and around four members of one float type;
//! variants of each shape; a struct after the registers run out; a
//! result through `sret` among them; and calls after `...`.
//!
//! The same prototypes are written as C and compiled by `clang -S
//! -emit-llvm` for each target, and each `declare` line the emitter
//! writes is compared with `clang`'s as the ABI reads it
//! (`c_prototypes`).
//!
//! Then each call runs, on this machine, both ways: C makers give every argument,
//! the emitter's code passes it whole to the C function, which checks
//! each field, and passes its leaves one by one to a C checker of
//! scalars, so a leaf the code put at a wrong offset cannot cancel out
//! between the store and the load. And C calls an entry of the same
//! prototype through its code address, as it calls a function value
//! (`language/compilation.md`, Values): the entry checks each argument
//! whole and by its leaves, and gives back the maker's result, which C
//! checks. On the other target the same text is
//! compiled. A variant crosses as its slots, its leaves in the code
//! form, so a leaf checker of one is given the slots. Each maker sets
//! every tag to the number of a member, and a checker of a value whole
//! reads the tag and the scalars of the member it says, the only ones a
//! value of that member holds: where slots of two members share a byte,
//! the code form writes only the member's. A value past `MOST_LEAVES`
//! is held, one leaf that is the address of its block, and so is one
//! that holds a variant of no tag whose members share a byte; its
//! checker of leaves takes that address and reads each scalar through
//! it.
//!
//! What `clang` writes goes under `compiler/target/tmp`.

mod c_prototypes;

use c_prototypes::{CWriter, c_prelude, parted, size_align};
use luminus_backend::code::{
    BlockWriter, Convention, Declared, FunctionBuilder, FunctionFacts, MOST_LEAVES, MachineType,
    Precision, Program, ScalarFacts, Symbol, Width, define,
};
use luminus_backend::llvm::llvm_text;
use luminus_backend::target::triple;
use luminus_copies::{CType, Prototype};
use luminus_structures::Id;
use luminus_target::Target;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn number(bytes: u8, signed: bool) -> CType {
    CType::Number { bytes, signed }
}

fn vector(lane_bytes: u8, count: u64) -> CType {
    CType::Vector {
        lane_bytes,
        count,
        signed: false,
    }
}

const F32: CType = CType::Float { bytes: 4 };
const F64: CType = CType::Float { bytes: 8 };

/// Every scalar that crosses.
fn scalars() -> Vec<CType> {
    let mut scalars = Vec::new();
    for bytes in [1, 2, 4, 8] {
        scalars.push(number(bytes, false));
        scalars.push(number(bytes, true));
    }
    scalars.extend([CType::Byte, F32, F64, CType::Address]);
    scalars.extend([vector(4, 2), vector(4, 4), vector(1, 16), vector(2, 4)]);
    scalars
}

/// A variant of these records: the tag of `tag` bytes at offset 0 and
/// the records after it where `tag` is not 0, else the records at 0.
fn variant(records: Vec<CType>, tag: u8) -> CType {
    let laid: Vec<(u64, u64)> = records.iter().map(size_align).collect();
    let largest = laid.iter().map(|laid| laid.1).max().unwrap_or(1);
    let tag_bytes = u64::from(tag);
    let start = tag_bytes.div_ceil(largest) * largest;
    let align = largest.max(tag_bytes.max(1));
    let end = start + laid.iter().map(|laid| laid.0).max().unwrap_or(0);
    CType::Variant {
        records,
        size: end.div_ceil(align) * align,
        align,
        tag,
    }
}

/// A generator of numbers, the same on every run.
struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % bound as u64) as usize
    }
}

/// A field of a generated struct: a scalar, an array of one, a nested
/// struct, or a packed scalar.
fn field(random: &mut Random, depth: u32) -> CType {
    let scalars = scalars();
    let scalar = scalars[random.below(scalars.len())].clone();
    match random.below(10) {
        0 | 1 => CType::Array(Box::new(scalar), 1 + random.below(5) as u64),
        2 if depth < 2 => record(random, depth + 1),
        3 => CType::Unaligned(Box::new(scalar)),
        _ => scalar,
    }
}

fn record(random: &mut Random, depth: u32) -> CType {
    let count = 1 + random.below(5);
    CType::Record((0..count).map(|_| field(random, depth)).collect())
}

fn same(c_type: &CType, count: u64) -> CType {
    CType::Record(vec![c_type.clone(); count as usize])
}

/// A prototype of no `...` whose result is the type and whose one
/// parameter is it too.
fn both(c_type: CType) -> Prototype {
    Prototype::new(vec![c_type.clone()], None, Some(c_type))
}

/// The prototypes compared.
fn prototypes() -> Vec<Prototype> {
    let mut prototypes = Vec::new();
    let scalars = scalars();
    for scalar in &scalars {
        prototypes.push(both(scalar.clone()));
        prototypes.push(Prototype::new(
            vec![CType::Unaligned(Box::new(scalar.clone()))],
            None,
            None,
        ));
    }
    // Two fields of every pair of scalars.
    for first in &scalars {
        for second in &scalars {
            prototypes.push(both(CType::Record(vec![first.clone(), second.clone()])));
        }
    }
    // Runs of one type around 16 bytes and around four members.
    let runs = [
        (CType::Byte, 24),
        (number(2, false), 12),
        (number(4, true), 6),
        (number(8, false), 4),
        (F32, 6),
        (F64, 5),
        (vector(4, 2), 5),
        (vector(4, 4), 5),
        (CType::Address, 3),
    ];
    for (c_type, most) in &runs {
        for count in 1..=*most {
            prototypes.push(both(same(c_type, count)));
            prototypes.push(both(CType::Record(vec![CType::Array(
                Box::new(c_type.clone()),
                count,
            )])));
        }
    }
    // Nested and mixed by hand: what each rule decides at its edge.
    let hand = [
        CType::Record(vec![same(&F32, 2), F32]),
        CType::Record(vec![same(&F64, 1), same(&F64, 1), same(&F64, 2)]),
        CType::Record(vec![same(&F32, 2), same(&F32, 2), F32]),
        CType::Record(vec![F32, F64]),
        CType::Record(vec![F32, number(4, false)]),
        CType::Record(vec![number(4, false), F32, F64]),
        CType::Record(vec![F32, number(4, false), F64]),
        CType::Record(vec![F64, F32]),
        CType::Record(vec![F64, F32, F32]),
        CType::Record(vec![number(4, false), number(8, false)]),
        CType::Record(vec![number(1, false), number(2, true), number(8, true)]),
        CType::Record(vec![CType::Address, number(4, false)]),
        CType::Record(vec![number(4, false), CType::Address]),
        CType::Record(vec![vector(4, 2), F32]),
        CType::Record(vec![vector(4, 2), vector(4, 2)]),
        CType::Record(vec![vector(4, 4), number(1, false)]),
        CType::Record(vec![
            number(1, false),
            CType::Unaligned(Box::new(number(4, false))),
        ]),
        CType::Record(vec![
            number(4, false),
            CType::Unaligned(Box::new(number(4, false))),
        ]),
        CType::Record(vec![
            CType::Unaligned(Box::new(F32)),
            CType::Unaligned(Box::new(F32)),
        ]),
        CType::Record(vec![
            CType::Byte,
            CType::Unaligned(Box::new(F64)),
            number(2, false),
        ]),
        CType::Record(vec![
            number(1, false),
            CType::Unaligned(Box::new(same(&number(4, false), 2))),
        ]),
        CType::Record(vec![CType::Array(Box::new(same(&F32, 2)), 2)]),
        CType::Record(vec![CType::Array(
            Box::new(CType::Array(Box::new(number(2, false)), 3)),
            2,
        )]),
    ];
    for c_type in hand {
        prototypes.push(both(c_type));
    }
    // Variants of each shape.
    let records = [
        vec![same(&number(4, false), 1), same(&F32, 2)],
        vec![same(&F64, 1), CType::Record(vec![])],
        vec![same(&F32, 2), same(&F32, 1)],
        vec![CType::Record(vec![CType::Address]), CType::Record(vec![])],
        vec![
            same(&number(1, false), 3),
            CType::Record(vec![number(8, false), number(4, false)]),
        ],
        vec![same(&vector(4, 4), 1), same(&number(8, false), 2)],
        vec![
            same(&number(2, false), 1),
            CType::Record(vec![number(4, false), F32]),
        ],
        vec![same(&number(4, false), 1), same(&number(8, false), 1)],
        vec![
            same(&number(8, false), 1),
            CType::Record(vec![number(8, false), number(4, false)]),
        ],
        vec![same(&CType::Address, 1), same(&number(8, false), 2)],
    ];
    for records in records {
        for tag in [0, 1, 2, 4, 8] {
            prototypes.push(both(variant(records.clone(), tag)));
        }
    }
    // Variants inside others whose slots share bytes: in a member of a
    // variant with a tag, and as the cells of an array in a struct.
    let shared = variant(vec![same(&number(4, false), 1), same(&F32, 1)], 1);
    let untagged = variant(
        vec![same(&number(4, false), 1), same(&number(8, false), 1)],
        0,
    );
    for inner in [shared, untagged] {
        prototypes.push(both(variant(
            vec![
                CType::Record(vec![number(2, false), inner.clone()]),
                same(&F64, 1),
            ],
            1,
        )));
        prototypes.push(both(CType::Record(vec![
            number(1, false),
            CType::Array(Box::new(inner), 3),
        ])));
    }
    // Values past the leaves a value holds: a struct and a tagged variant
    // as both, a struct as a parameter among scalars and as the result.
    let big = CType::Record(vec![
        number(1, false),
        CType::Array(Box::new(F64), MOST_LEAVES as u64),
        number(4, true),
    ]);
    prototypes.push(both(big.clone()));
    prototypes.push(both(variant(
        vec![big.clone(), same(&number(1, false), 1)],
        4,
    )));
    prototypes.push(Prototype::new(
        vec![number(4, false), big.clone(), F32],
        None,
        Some(number(8, false)),
    ));
    prototypes.push(Prototype::new(vec![F64], None, Some(big)));
    // Generated structs.
    let mut random = Random(0x9E37_79B9_7F4A_7C15);
    for _ in 0..400 {
        prototypes.push(both(record(&mut random, 0)));
    }
    // A struct after the integer or float registers run out, and a
    // result through `sret` taking one.
    let after = [
        same(&number(1, false), 3),
        same(&number(4, false), 2),
        CType::Record(vec![number(8, false), number(8, false)]),
        CType::Record(vec![F64, number(8, false)]),
        same(&F64, 2),
        same(&F32, 3),
        CType::Record(vec![
            number(1, false),
            CType::Unaligned(Box::new(number(4, false))),
        ]),
        same(&number(8, false), 3),
    ];
    for leading in [CType::Address, F64] {
        for count in 0..=9 {
            for (place, last) in after.iter().enumerate() {
                let mut parameters = vec![leading.clone(); count];
                parameters.push(last.clone());
                parameters.push(number(4, false));
                let result = (place % 2 == 1).then(|| same(&number(8, false), 3));
                prototypes.push(Prototype::new(parameters, None, result));
            }
        }
    }
    // Calls after `...`, of what C does not promote there (LUS6013):
    // the declaration is of the named parameters.
    let promoted = |c_type: &&CType| {
        matches!(c_type, CType::Byte | CType::Float { bytes: 4 })
            || matches!(c_type, CType::Number { bytes, .. } if *bytes < 4)
    };
    for extra in scalars
        .iter()
        .filter(|c_type| !promoted(c_type))
        .chain(after.iter())
    {
        prototypes.push(Prototype::new(
            vec![CType::Address, extra.clone()],
            Some(1),
            Some(number(4, true)),
        ));
    }
    prototypes
}

/// The scalars of a value of a C type, each with its path in C and the
/// condition in C under which the value `e` holds it: a variant's are its
/// slots, the tag, then the scalars of its members with one for each
/// offset and machine type, as the lowering lays a variant
/// (`lower/laid.rs`), held where any member of the slot is.
fn leaves(c_type: &CType, path: &str, out: &mut Vec<(CType, String, String)>) {
    out.extend(
        placed(c_type, path, 0)
            .into_iter()
            .map(|placed| (placed.c_type, placed.path, placed.held)),
    );
}

/// Whether a value of the type is held: past `MOST_LEAVES` leaves, each
/// slot of a variant once, or holding a variant of no tag whose members
/// share a byte.
fn held(c_type: &CType) -> bool {
    let mut scalars = Vec::new();
    leaves(c_type, "", &mut scalars);
    scalars.len() > MOST_LEAVES || shares_untagged(c_type)
}

/// The leaves of a value of the type in the code form: its scalars, or
/// the address of its block where it is held.
fn code_leaves(c_type: &CType) -> Vec<MachineType> {
    if held(c_type) {
        return vec![MachineType::Address];
    }
    let mut scalars = Vec::new();
    leaves(c_type, "", &mut scalars);
    scalars.iter().map(|(leaf, _, _)| machine(leaf)).collect()
}

/// The tag a maker of prototype `k` writes at a path, of a variant of
/// `count` members.
fn told(k: usize, path: &str, count: usize) -> usize {
    (k + path.len()) % count
}

/// A slot of a value of a C type.
struct Placed {
    c_type: CType,
    path: String,
    offset: u64,
    /// The condition in C under which `e` holds it.
    held: String,
    /// Whether a member that holds it is the one the maker of prototype
    /// `k` tells.
    live: bool,
}

/// The slots of a value of a C type at a path, made by the maker of
/// prototype `k`.
fn placed(c_type: &CType, path: &str, k: usize) -> Vec<Placed> {
    let mut out = Vec::new();
    place(c_type, (path, 0), ("1", true, k), &mut out);
    out
}

/// The slots of a C type with their paths, their offsets from `at` and
/// their conditions inside `held`, where `live` says whether the maker
/// of prototype `k` writes the member around.
fn place(
    c_type: &CType,
    (path, at): (&str, u64),
    (held, live, k): (&str, bool, usize),
    out: &mut Vec<Placed>,
) {
    let inside = (held, live, k);
    match c_type {
        CType::Unaligned(inner) => place(inner, (path, at), inside, out),
        CType::Array(element, count) => {
            let size = size_align(element).0;
            for index in 0..*count {
                let cell = format!("{path}[{index}]");
                place(element, (&cell, at + index * size), inside, out);
            }
        }
        CType::Record(fields) => {
            let mut end = 0_u64;
            for (index, field) in fields.iter().enumerate() {
                let (size, align) = size_align(field);
                let offset = end.div_ceil(align) * align;
                let field_path = format!("{path}.f{index}");
                place(field, (&field_path, at + offset), inside, out);
                end = offset + size;
            }
        }
        CType::Variant { records, tag, .. } => {
            let tag_type = number(*tag, false);
            let tag = u64::from(*tag);
            let members = if tag > 0 {
                out.push(Placed {
                    c_type: tag_type,
                    path: format!("{path}.tag"),
                    offset: at,
                    held: held.to_owned(),
                    live,
                });
                format!("{path}.u")
            } else {
                path.to_owned()
            };
            let largest = records
                .iter()
                .map(|record| size_align(record).1)
                .max()
                .unwrap_or(1);
            let start = at + tag.div_ceil(largest) * largest;
            let mut seen: Vec<((u64, MachineType), usize)> = Vec::new();
            for (index, record) in records.iter().enumerate() {
                let tag_path = format!("{path}.tag");
                let (member, member_live) = if tag > 0 {
                    (
                        format!("{held} && e{tag_path} == {index}"),
                        live && told(k, &tag_path, records.len()) == index,
                    )
                } else {
                    (held.to_owned(), live)
                };
                let mut slots = Vec::new();
                let member_path = format!("{members}.m{index}");
                place(
                    record,
                    (&member_path, start),
                    (&member, member_live, k),
                    &mut slots,
                );
                for slot in slots {
                    let key = (slot.offset, machine(&slot.c_type));
                    match seen.iter().find(|(kept, _)| *kept == key) {
                        Some(&(_, at)) => {
                            let kept = &mut out[at];
                            kept.held = format!("({}) || ({})", kept.held, slot.held);
                            kept.live |= slot.live;
                        }
                        None => {
                            seen.push((key, out.len()));
                            out.push(slot);
                        }
                    }
                }
            }
        }
        CType::Number { .. }
        | CType::Byte
        | CType::Float { .. }
        | CType::Vector { .. }
        | CType::Address => out.push(Placed {
            c_type: c_type.clone(),
            path: path.to_owned(),
            offset: at,
            held: held.to_owned(),
            live,
        }),
    }
}

/// Whether each slot of a value made by the maker of prototype `k` is
/// one the code form replaces before it crosses: a slot that shares a
/// byte with another, of no member the maker tells, which the code form
/// must not write.
fn junked(c_type: &CType, k: usize) -> Vec<bool> {
    let slots = placed(c_type, "", k);
    let span = |slot: &Placed| (slot.offset, slot.offset + size_align(&slot.c_type).0);
    slots
        .iter()
        .enumerate()
        .map(|(place, slot)| {
            let (start, end) = span(slot);
            !slot.live
                && slots.iter().enumerate().any(|(other, kept)| {
                    let (from, to) = span(kept);
                    other != place && from < end && start < to
                })
        })
        .collect()
}

/// The tag of each variant of a C type, by its path, with the count of
/// its members.
fn tags(c_type: &CType, path: &str, out: &mut Vec<(String, usize)>) {
    match c_type {
        CType::Unaligned(inner) => tags(inner, path, out),
        CType::Array(element, count) => {
            for index in 0..*count {
                tags(element, &format!("{path}[{index}]"), out);
            }
        }
        CType::Record(fields) => {
            for (index, field) in fields.iter().enumerate() {
                tags(field, &format!("{path}.f{index}"), out);
            }
        }
        CType::Variant { records, tag, .. } => {
            let members = if *tag > 0 {
                out.push((format!("{path}.tag"), records.len()));
                format!("{path}.u")
            } else {
                path.to_owned()
            };
            for (index, record) in records.iter().enumerate() {
                tags(record, &format!("{members}.m{index}"), out);
            }
        }
        CType::Number { .. }
        | CType::Byte
        | CType::Float { .. }
        | CType::Vector { .. }
        | CType::Address => {}
    }
}

/// Whether a variant of no tag in the type has two members whose slots
/// share a byte, which the code form holds as its bytes.
fn shares_untagged(c_type: &CType) -> bool {
    match c_type {
        CType::Unaligned(inner) | CType::Array(inner, _) => shares_untagged(inner),
        CType::Record(fields) => fields.iter().any(shares_untagged),
        CType::Variant { records, tag, .. } => {
            records.iter().any(shares_untagged) || (*tag == 0 && shares_bytes(c_type))
        }
        CType::Number { .. }
        | CType::Byte
        | CType::Float { .. }
        | CType::Vector { .. }
        | CType::Address => false,
    }
}

/// The machine type of a scalar C type.
fn machine(scalar: &CType) -> MachineType {
    let width = |bytes| match bytes {
        1 => Width::Bits8,
        2 => Width::Bits16,
        4 => Width::Bits32,
        _ => Width::Bits64,
    };
    match scalar {
        CType::Number { bytes, .. } => MachineType::Integer(width(*bytes)),
        CType::Byte => MachineType::Byte,
        CType::Float { bytes: 4 } => MachineType::Float(Precision::Single),
        CType::Float { .. } => MachineType::Float(Precision::Double),
        CType::Vector {
            lane_bytes, count, ..
        } => MachineType::Vector {
            lane: width(*lane_bytes),
            lanes: u32::try_from(*count).unwrap_or(u32::MAX),
        },
        CType::Address
        | CType::Array(..)
        | CType::Unaligned(_)
        | CType::Record(_)
        | CType::Variant { .. } => MachineType::Address,
    }
}

/// Whether two slots of a variant in the type share a byte, which C
/// reads as one union and the code form holds as two values.
fn shares_bytes(c_type: &CType) -> bool {
    let mut spans: Vec<(u64, u64)> = placed(c_type, "", 0)
        .iter()
        .map(|slot| (slot.offset, slot.offset + size_align(&slot.c_type).0))
        .collect();
    spans.sort_unstable();
    spans.windows(2).any(|pair| pair[0].1 > pair[1].0)
}

/// The C of the calls: for prototype `k`, a maker `m{k}_{j}` of each
/// parameter and `m{k}_r` of the result, filling each byte; `f{k}`, which
/// checks each argument against its maker and gives the result's; and
/// for each value a checker of it whole, `c{k}_{j}`, and of its leaves,
/// `l{k}_{j}`, which set `bad[k]`.
fn c_calls(called: &[(usize, &Prototype)], target: Target) -> String {
    let mut writer = CWriter::new();
    let mut functions = String::new();
    for &(k, prototype) in called {
        let mut values: Vec<(String, &CType)> = prototype
            .parameters()
            .iter()
            .enumerate()
            .map(|(j, c_type)| (j.to_string(), c_type))
            .collect();
        if let Some(result) = prototype.result() {
            values.push(("r".to_owned(), result));
        }
        for (j, c_type) in &values {
            let name = writer.type_name(c_type);
            // Each tag says the member `told` gives.
            let mut variants = Vec::new();
            tags(c_type, "", &mut variants);
            let written: String = variants
                .iter()
                .map(|(path, count)| format!("x{path} = {}; ", told(k, path, *count)))
                .collect();
            let _ = writeln!(
                functions,
                "{name} m{k}_{j}(void) {{ {name} x; unsigned char *b = (unsigned char *)&x; \
                 for (unsigned i = 0; i < sizeof x; i++) b[i] = (unsigned char)({k} * 31 + {} * 17 + i * 7 + 1); {written}return x; }}",
                j.len() * 3 + j.parse::<usize>().unwrap_or(0)
            );
            // A junk of each slot the code form replaces.
            if !held(c_type) {
                let slots = placed(c_type, "", k);
                for (place, junk) in junked(c_type, k).into_iter().enumerate() {
                    if junk {
                        let scalar = writer.type_name(&slots[place].c_type);
                        let _ = writeln!(
                            functions,
                            "{scalar} z{k}_{j}_{place}(void) {{ {scalar} v; memset(&v, 0xA5, sizeof v); return v; }}"
                        );
                    }
                }
            }
            let mut scalars = Vec::new();
            leaves(c_type, "", &mut scalars);
            let checks: String = scalars
                .iter()
                .map(|(_, path, held)| {
                    format!(
                        "if (({held}) && memcmp(&x{path}, &e{path}, sizeof x{path})) bad[{k}] = 1; "
                    )
                })
                .collect();
            let _ = writeln!(
                functions,
                "void c{k}_{j}({name} x) {{ {name} e = m{k}_{j}(); {checks}}}"
            );
            let (parameters, checks): (Vec<String>, String) = if held(c_type) {
                let checks = scalars
                    .iter()
                    .map(|(_, path, _)| {
                        format!("if (memcmp(&(*x){path}, &e{path}, sizeof e{path})) bad[{k}] = 1; ")
                    })
                    .collect();
                (vec![format!("const {name} *x")], checks)
            } else {
                let parameters = scalars
                    .iter()
                    .enumerate()
                    .map(|(place, (scalar, _, _))| format!("{} l{place}", writer.type_name(scalar)))
                    .collect();
                let checks = scalars
                    .iter()
                    .enumerate()
                    .map(|(place, (_, path, _))| {
                        format!("if (memcmp(&l{place}, &e{path}, sizeof l{place})) bad[{k}] = 1; ")
                    })
                    .collect();
                (parameters, checks)
            };
            let _ = writeln!(
                functions,
                "void l{k}_{j}({}) {{ {name} e = m{k}_{j}(); {checks}}}",
                parameters.join(", ")
            );
        }
        let named = prototype.variadic().unwrap_or(prototype.parameters().len());
        let mut parameters: Vec<String> = prototype.parameters()[..named]
            .iter()
            .enumerate()
            .map(|(j, c_type)| format!("{} a{j}", writer.type_name(c_type)))
            .collect();
        let mut body = String::new();
        for j in 0..named {
            let _ = write!(body, "c{k}_{j}(a{j}); ");
        }
        if prototype.variadic().is_some() {
            parameters.push("...".to_owned());
            let _ = write!(body, "va_list list; va_start(list, a{}); ", named - 1);
            for (j, c_type) in prototype.parameters().iter().enumerate().skip(named) {
                let name = writer.type_name(c_type);
                let _ = write!(body, "c{k}_{j}(va_arg(list, {name})); ");
            }
            body.push_str("va_end(list); ");
        }
        let result = match prototype.result() {
            Some(result) => {
                let _ = write!(body, "return m{k}_r(); ");
                writer.type_name(result)
            }
            None => "void".to_owned(),
        };
        let _ = writeln!(
            functions,
            "{result} f{k}({}) {{ {body}}}",
            parameters.join(", ")
        );
        if prototype.variadic().is_none() {
            let types: Vec<String> = prototype
                .parameters()
                .iter()
                .map(|c_type| writer.type_name(c_type))
                .collect();
            let made: Vec<String> = (0..types.len()).map(|j| format!("m{k}_{j}()")).collect();
            let call = format!(
                "(({result} (*)({}))p{k}())({})",
                types.join(", "),
                made.join(", ")
            );
            let checked = if prototype.result().is_some() {
                format!("c{k}_r({call});")
            } else {
                format!("{call};")
            };
            let _ = writeln!(
                functions,
                "void *p{k}(void);\nvoid u{k}(void) {{ {checked} }}"
            );
        }
    }
    let tests: String = called
        .iter()
        .map(|&(k, prototype)| {
            let entry = if prototype.variadic().is_none() {
                format!("u{k}(); if (bad[{k}]) {{ printf(\"g{k}\\n\"); failed++; }}\n")
            } else {
                String::new()
            };
            format!("t{k}(); if (bad[{k}]) {{ printf(\"f{k}\\n\"); failed++; }}\n{entry}")
        })
        .collect();
    let declared: String = called
        .iter()
        .map(|&(k, _)| format!("void t{k}(void);\n"))
        .collect();
    format!(
        "#include <stdarg.h>\n#include <stdio.h>\n#include <string.h>\n{}\n\
         int bad[{}];\n{}{functions}{declared}int main(void) {{ int failed = 0;\n{tests}return failed; }}\n",
        c_prelude(target),
        called.last().map_or(0, |&(k, _)| k + 1),
        writer.prelude
    )
}

/// For each prototype called, `t{k}`, a C entry that makes each argument
/// by its maker, checks its leaves, calls `f{k}` with them, and checks
/// the result whole and by its leaves.
fn calls(called: &[(usize, &Prototype)]) -> Program {
    let mut program = Program::new();
    for &(k, prototype) in called {
        let mut values: Vec<(String, &CType)> = prototype
            .parameters()
            .iter()
            .enumerate()
            .map(|(j, c_type)| (j.to_string(), c_type))
            .collect();
        if let Some(result) = prototype.result() {
            values.push(("r".to_owned(), result));
        }
        let mut symbols = BTreeMap::new();
        let mut junks = BTreeMap::new();
        for (j, c_type) in &values {
            let mut scalars = Vec::new();
            leaves(c_type, "", &mut scalars);
            let junk: Vec<Option<Id<Symbol>>> = if held(c_type) {
                Vec::new()
            } else {
                junked(c_type, k)
                    .into_iter()
                    .zip(&scalars)
                    .enumerate()
                    .map(|(place, (junk, (scalar, _, _)))| {
                        junk.then(|| {
                            let made = Prototype::new(Vec::new(), None, Some(scalar.clone()));
                            program.symbol(format!("z{k}_{j}_{place}").as_bytes(), made)
                        })
                    })
                    .collect()
            };
            junks.insert(j.clone(), junk);
            let maker = Prototype::new(Vec::new(), None, Some((*c_type).clone()));
            let whole = Prototype::new(vec![(*c_type).clone()], None, None);
            let scalars = if held(c_type) {
                vec![CType::Address]
            } else {
                scalars.into_iter().map(|leaf| leaf.0).collect()
            };
            let by_leaves = Prototype::new(scalars, None, None);
            symbols.insert(
                j.clone(),
                (
                    program.symbol(format!("m{k}_{j}").as_bytes(), maker),
                    program.symbol(format!("c{k}_{j}").as_bytes(), whole),
                    program.symbol(format!("l{k}_{j}").as_bytes(), by_leaves),
                ),
            );
        }
        let called_symbol = program.symbol(format!("f{k}").as_bytes(), prototype.clone());
        let test = program.declare(Declared {
            name: format!("t{k}"),
            parameters: Vec::new(),
            results: Vec::new(),
            convention: Convention::Symbol,
            facts: FunctionFacts::default(),
            c_type: None,
        });
        let (mut builder, entry) = FunctionBuilder::new(&mut program, test).expect("declared");
        let mut writer = builder.open(entry);
        // A held result is given in the block passed first.
        let made = |writer: &mut BlockWriter<'_, '_>, symbol, c_type: &CType, given: &[_]| {
            if held(c_type) {
                let (size, align) = size_align(c_type);
                let block = writer.slot(size, u32::try_from(align).expect("an alignment"));
                let _ = writer.call_symbol(symbol, &[&[block], given].concat());
                vec![block]
            } else {
                writer.call_symbol(symbol, given).iter().collect()
            }
        };
        let mut arguments = Vec::new();
        for (j, c_type) in prototype.parameters().iter().enumerate() {
            let (maker, _, by_leaves) = symbols[&j.to_string()];
            let made = made(&mut writer, maker, c_type, &[]);
            let _ = writer.call_symbol(by_leaves, &made);
            arguments.extend(replaced(made, &junks[&j.to_string()], |symbol| {
                writer
                    .call_symbol(symbol, &[])
                    .iter()
                    .next()
                    .expect("a junk")
            }));
        }
        let result = match prototype.result() {
            Some(c_type) => made(&mut writer, called_symbol, c_type, &arguments),
            None => writer
                .call_symbol(called_symbol, &arguments)
                .iter()
                .collect(),
        };
        if let Some(&(_, whole, by_leaves)) = symbols.get("r") {
            let _ = writer.call_symbol(whole, &result);
            let _ = writer.call_symbol(by_leaves, &result);
        }
        writer.give(&[]);
        let body = builder.finish().expect("every block written");
        define(&mut program, test, body).expect("verified");
        if prototype.variadic().is_none() {
            called_entry(&mut program, (k, prototype), (&symbols, &junks));
        }
    }
    program
}

/// The C functions of one value: its maker, and its checkers whole and
/// by its leaves.
type Checkers = (Id<Symbol>, Id<Symbol>, Id<Symbol>);

/// Of each value, the C function that gives a junk of each slot the code
/// form replaces (`junked`).
type Junks = BTreeMap<String, Vec<Option<Id<Symbol>>>>;

/// The leaves of a value, each slot of a member the value does not hold
/// that shares a byte with another replaced by a junk, which a store of
/// the value must not write.
fn replaced<Leaf>(
    mut leaves: Vec<Leaf>,
    junks: &[Option<Id<Symbol>>],
    mut junk: impl FnMut(Id<Symbol>) -> Leaf,
) -> Vec<Leaf> {
    for (leaf, symbol) in leaves.iter_mut().zip(junks) {
        if let Some(symbol) = symbol {
            *leaf = junk(*symbol);
        }
    }
    leaves
}

/// `g{k}`, an entry C calls by its code address at the prototype, which
/// checks each argument whole and by its leaves and gives back the
/// maker's result; and `p{k}`, which gives that address to C.
fn called_entry(
    program: &mut Program,
    (k, prototype): (usize, &Prototype),
    (symbols, junks): (&BTreeMap<String, Checkers>, &Junks),
) {
    let c_type = program.c_type(prototype.clone());
    // A held result is given in the block C passes first.
    let block = prototype.result().is_some_and(held);
    let parameters = block
        .then_some(MachineType::Address)
        .into_iter()
        .chain(prototype.parameters().iter().flat_map(code_leaves))
        .map(|machine_type| (machine_type, ScalarFacts::default()))
        .collect();
    let results = prototype
        .result()
        .filter(|_| !block)
        .map(code_leaves)
        .unwrap_or_default();
    let called = program.declare(Declared {
        name: format!("g{k}"),
        parameters,
        results,
        convention: Convention::C,
        facts: FunctionFacts::default(),
        c_type: Some(c_type),
    });
    let (mut builder, start) = FunctionBuilder::new(program, called).expect("declared");
    let mut writer = builder.open(start);
    let given: Vec<_> = writer.parameters().iter().collect();
    let mut taken = usize::from(block);
    for (j, c_type) in prototype.parameters().iter().enumerate() {
        let count = code_leaves(c_type).len();
        let (_, whole, by_leaves) = symbols[&j.to_string()];
        let leaves = given[taken..taken + count].to_vec();
        let _ = writer.call_symbol(by_leaves, &leaves);
        let leaves = replaced(leaves, &junks[&j.to_string()], |symbol| {
            writer
                .call_symbol(symbol, &[])
                .iter()
                .next()
                .expect("a junk")
        });
        let _ = writer.call_symbol(whole, &leaves);
        taken += count;
    }
    let result: Vec<_> = match symbols.get("r") {
        Some(&(maker, _, _)) if block => {
            let _ = writer.call_symbol(maker, &given[..1]);
            Vec::new()
        }
        Some(&(maker, _, _)) => {
            let made = writer.call_symbol(maker, &[]).iter().collect();
            replaced(made, &junks["r"], |symbol| {
                writer
                    .call_symbol(symbol, &[])
                    .iter()
                    .next()
                    .expect("a junk")
            })
        }
        None => Vec::new(),
    };
    writer.give(&result);
    let body = builder.finish().expect("every block written");
    define(program, called, body).expect("verified");
    let address = program.declare(Declared {
        name: format!("p{k}"),
        parameters: Vec::new(),
        results: vec![MachineType::Code],
        convention: Convention::Symbol,
        facts: FunctionFacts::default(),
        c_type: None,
    });
    let (mut builder, start) = FunctionBuilder::new(program, address).expect("declared");
    let mut writer = builder.open(start);
    let code = writer.function_address(called);
    writer.give(&[code]);
    let body = builder.finish().expect("every block written");
    define(program, address, body).expect("verified");
}

#[test]
fn every_generated_prototype_crosses_as_clang_declares_it() {
    let prototypes = prototypes();
    let folder = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let (compared, parted) = parted(&prototypes, &folder, "c_abi");
    assert_eq!(compared, prototypes.len() * Target::ALL.len());
    assert!(
        parted.is_empty(),
        "{} of {compared} declarations part from clang's:\n{}",
        parted.len(),
        parted.join("\n")
    );
}

#[test]
fn every_call_passes_each_value_where_c_reads_it() {
    let prototypes = prototypes();
    let called: Vec<(usize, &Prototype)> = prototypes.iter().enumerate().collect();
    let program = calls(&called);
    let folder = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    for target in Target::ALL {
        let text =
            llvm_text(&program, target, luminus_backend::llvm::Facts::Written).expect("emitted");
        let emitted = folder.join(format!("calls.{}.ll", target.name()));
        std::fs::write(&emitted, &text).expect("the text is written");
        let mut command = Command::new("clang");
        command
            .arg(format!("--target={}", triple(target)))
            .args(["-O2", "-Wno-override-module", "-x", "ir"])
            .arg(&emitted)
            .stdin(Stdio::null());
        let host = Target::host() == Some(target);
        let output = if host {
            let source = folder.join(format!("calls.{}.c", target.name()));
            std::fs::write(&source, c_calls(&called, target)).expect("the C is written");
            command
                .args(["-x", "c", "-O0", "-Wno-address-of-packed-member"])
                .arg(&source);
            folder.join(format!("calls.{}", target.name()))
        } else {
            command.arg("-c");
            folder.join(format!("calls.{}.o", target.name()))
        };
        let ran = command.arg("-o").arg(&output).output().expect("clang runs");
        assert!(
            ran.status.success(),
            "clang refused the calls for {}:\n{}",
            target.name(),
            String::from_utf8_lossy(&ran.stderr)
        );
        if host {
            let ran = Command::new(&output).output().expect("the calls run");
            assert!(
                ran.status.success(),
                "{} calls of {} part from C:\n{}",
                ran.status.code().unwrap_or(-1),
                called.len(),
                String::from_utf8_lossy(&ran.stdout)
            );
        }
    }
}
