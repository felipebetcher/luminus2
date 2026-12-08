//! The layouts of the rules are those of C (`language/compilation.md`,
//! Layout): a record is laid out as a C struct of the target. The types
//! here are generated, records of the scalars C names, of arrays, of
//! records before them, of `Unaligned` records and of fields held at
//! `ghost`; each is a binder of a function `main` names, so a build lays
//! it out. The offsets, sizes and alignments `luminus dump copies` writes
//! are asserted in C, and `clang` checks them for each target.
//!
//! A vector crosses to C at 16 bytes alone (LUS6015), so it is the one
//! vector here. What `clang` and the program read goes under
//! `compiler/target/tmp`.

use luminus_backend::target::triple;
use luminus_target::Target;
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};

/// How many types are generated.
const TYPES: usize = 240;
/// How many binders each function that lays them out has.
const BINDERS: usize = 24;

/// A scalar: its name in Luminus and in C.
const SCALARS: [(&str, &str); 13] = [
    ("u8", "unsigned char"),
    ("u16", "unsigned short"),
    ("u32", "unsigned int"),
    ("u64", "unsigned long long"),
    ("i8", "signed char"),
    ("i16", "short"),
    ("i32", "int"),
    ("i64", "long long"),
    ("f32", "float"),
    ("f64", "double"),
    ("Pointer(u8)", "void *"),
    ("u32x4", "vector_u32x4"),
    ("i8x16", "vector_i8x16"),
];

/// A field of a generated type.
enum Field {
    Scalar(usize),
    Record(usize),
    Array(Box<Field>, u64),
    Unaligned(usize),
    Ghost,
}

/// The numbers of the generator, xorshift64: the same on every run.
struct Numbers(u64);

impl Numbers {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % bound as u64) as usize
    }
}

/// The type of a field in Luminus and in C, with the bound of an array
/// written after the C name.
fn written(field: &Field) -> (String, String, String) {
    match field {
        Field::Scalar(scalar) => (
            SCALARS[*scalar].0.to_owned(),
            SCALARS[*scalar].1.to_owned(),
            String::new(),
        ),
        Field::Record(record) => (
            format!("T{record}"),
            format!("struct T{record}"),
            String::new(),
        ),
        Field::Unaligned(record) => (
            format!("Unaligned(T{record})"),
            format!("struct P{record}"),
            String::new(),
        ),
        Field::Array(element, count) => {
            let (luminus, c, bounds) = written(element);
            (
                format!("Array({luminus}, {count})"),
                c,
                format!("[{count}]{bounds}"),
            )
        }
        Field::Ghost => ("ghost u64".to_owned(), String::new(), String::new()),
    }
}

fn generated() -> Vec<Vec<Field>> {
    let mut numbers = Numbers(0x9E37_79B9_7F4A_7C15);
    let mut types: Vec<Vec<Field>> = Vec::with_capacity(TYPES);
    for index in 0..TYPES {
        let count = 1 + numbers.below(6);
        let mut fields = Vec::with_capacity(count);
        let mut with_bytes = false;
        for _ in 0..count {
            let earlier = |numbers: &mut Numbers| numbers.below(index.max(1));
            let field = match numbers.below(10) {
                0..=4 => Field::Scalar(numbers.below(SCALARS.len())),
                5 if index > 0 => Field::Record(earlier(&mut numbers)),
                6 if index > 0 => Field::Unaligned(earlier(&mut numbers)),
                7 if index > 0 => Field::Array(
                    Box::new(Field::Record(earlier(&mut numbers))),
                    1 + numbers.below(3) as u64,
                ),
                7 | 8 => Field::Array(
                    Box::new(Field::Scalar(numbers.below(SCALARS.len()))),
                    1 + numbers.below(4) as u64,
                ),
                9 => Field::Ghost,
                _ => Field::Scalar(numbers.below(SCALARS.len())),
            };
            with_bytes |= !matches!(field, Field::Ghost);
            fields.push(field);
        }
        // C has no struct with no member.
        if !with_bytes {
            fields.push(Field::Scalar(numbers.below(SCALARS.len())));
        }
        types.push(fields);
    }
    types
}

/// A record of the dump: each field's offset, none for one with no byte,
/// its size and its alignment.
struct Record {
    offsets: Vec<Option<u64>>,
    size: u64,
    align: u64,
}

/// The record a `layout #n: record (...)` line writes.
fn record(line: &str) -> Option<Record> {
    let rest = line.split_once(": record (")?.1;
    let (fields, tail) = rest.rsplit_once("), ")?;
    let (size, align) = tail.split_once(" bytes at ")?;
    let offsets = fields
        .split(", ")
        .filter(|field| !field.is_empty())
        .map(|field| {
            field
                .split_once(" at ")
                .and_then(|(_, offset)| offset.parse().ok())
        })
        .collect();
    Some(Record {
        offsets,
        size: size.parse().ok()?,
        align: align.parse().ok()?,
    })
}

#[test]
fn layouts_are_those_of_clang_for_each_target() {
    let types = generated();
    let mut program = String::from(
        "(Effects, puts) = std.effects;\n(Pointer) = std.memory;\n(Unaligned) = std.bytes;\n\
         (f32, f64) = std.floats;\n(u32x4, i8x16) = std.simd;\n",
    );
    for (index, fields) in types.iter().enumerate() {
        let fields: Vec<String> = fields
            .iter()
            .enumerate()
            .map(|(number, field)| format!("f{number}: {}", written(field).0))
            .collect();
        writeln!(program, "T{index} = type {{ ({}) }};", fields.join(", ")).expect("text");
    }
    let functions = TYPES.div_ceil(BINDERS);
    for function in 0..functions {
        let binders: Vec<String> = (function * BINDERS..TYPES.min((function + 1) * BINDERS))
            .map(|index| format!("v{index}: T{index}"))
            .collect();
        writeln!(
            program,
            "probe{function} = function ({}) -> u8 {{ 0 }};",
            binders.join(", ")
        )
        .expect("text");
    }
    program.push_str("main = function (effects: Effects(.Nil)) -> (effects: Effects(_) = _) {\n");
    for function in 0..functions {
        writeln!(program, "    p{function} = probe{function};").expect("text");
    }
    program.push_str("    puts(text = \"laid out\");\n};\n");
    let folder = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("layouts");
    std::fs::create_dir_all(&folder).expect("a folder");
    let path = folder.join("probes.lus");
    std::fs::write(&path, &program).expect("written");
    let library = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../library");
    let dumped = Command::new(env!("CARGO_BIN_EXE_luminus"))
        .args(["dump", "copies", "--root"])
        .arg(format!("std={library}"))
        .arg(&path)
        .output()
        .expect("luminus runs");
    let dump = String::from_utf8_lossy(&dumped.stdout).into_owned();
    assert!(
        dumped.status.success(),
        "{dump}{}",
        String::from_utf8_lossy(&dumped.stderr)
    );
    // The layout of each binder of each function, in order.
    let lines: Vec<&str> = dump.lines().collect();
    let layout_line = |id: &str| {
        lines
            .iter()
            .find(|line| line.starts_with(&format!("layout {id}: ")))
            .copied()
    };
    let mut laid = Vec::with_capacity(TYPES);
    for function in 0..functions {
        let header = lines
            .iter()
            .find(|line| {
                line.starts_with("copy #") && line.contains(&format!(" probe{function}: "))
            })
            .expect("each function walked");
        let frame =
            &header[header.find('[').expect("a frame") + 1..header.find(']').expect("a frame")];
        for id in frame.split(", ") {
            let line = layout_line(id).unwrap_or_else(|| panic!("no layout {id} in {dump}"));
            laid.push(record(line).unwrap_or_else(|| panic!("no record: {line}")));
        }
    }
    assert_eq!(laid.len(), TYPES, "{dump}");
    // The C program: each struct, the packed one around it that is its
    // `Unaligned`, and an assertion of each number the rules gave.
    let mut c = String::from(
        "typedef unsigned int vector_u32x4 __attribute__((vector_size(16)));\n\
         typedef signed char vector_i8x16 __attribute__((vector_size(16)));\n",
    );
    let mut cases = 0;
    for (index, (fields, laid)) in types.iter().zip(&laid).enumerate() {
        writeln!(c, "struct T{index} {{").expect("text");
        for (number, field) in fields.iter().enumerate() {
            if !matches!(field, Field::Ghost) {
                let (_, name, bounds) = written(field);
                writeln!(c, "  {name} f{number}{bounds};").expect("text");
            }
        }
        writeln!(c, "}};").expect("text");
        writeln!(
            c,
            "struct __attribute__((packed)) P{index} {{ struct T{index} inner; }};"
        )
        .expect("text");
        let mut assert = |condition: String, case: String| {
            writeln!(c, "_Static_assert({condition}, \"T{index} {case}\");").expect("text");
            cases += 1;
        };
        assert(
            format!("sizeof(struct T{index}) == {}", laid.size),
            "size".to_owned(),
        );
        assert(
            format!("_Alignof(struct T{index}) == {}", laid.align),
            "align".to_owned(),
        );
        assert_eq!(laid.offsets.len(), fields.len(), "T{index}");
        for (number, (field, offset)) in fields.iter().zip(&laid.offsets).enumerate() {
            match (field, offset) {
                (Field::Ghost, None) => {}
                (Field::Ghost, Some(_)) | (_, None) => panic!("T{index}.f{number}: {offset:?}"),
                (_, Some(offset)) => assert(
                    format!("__builtin_offsetof(struct T{index}, f{number}) == {offset}"),
                    format!("f{number}"),
                ),
            }
        }
    }
    std::fs::write(folder.join("probes.c"), &c).expect("written");
    let mut parted = Vec::new();
    for target in Target::ALL {
        let mut command = Command::new("clang")
            .arg(format!("--target={}", triple(target)))
            .args([
                "-std=c11",
                "-fsyntax-only",
                "-ferror-limit=0",
                "-x",
                "c",
                "-",
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .spawn()
            .expect("clang runs");
        command
            .stdin
            .take()
            .expect("an input")
            .write_all(c.as_bytes())
            .expect("written");
        let finished = command.wait_with_output().expect("clang ends");
        let said = String::from_utf8_lossy(&finished.stderr);
        for line in said
            .lines()
            .filter(|line| line.contains("static assertion failed"))
        {
            parted.push(format!("{}: {line}", target.name()));
        }
        assert!(
            finished.status.success() || !parted.is_empty(),
            "{}: {said}",
            target.name()
        );
    }
    let shown: Vec<String> = parted
        .iter()
        .map(|part| {
            // `clang` writes the message last, after `': `.
            let named = part
                .rsplit("': ")
                .next()
                .and_then(|case| case.split(' ').next())
                .and_then(|name| name.strip_prefix('T'))
                .and_then(|index| index.parse::<usize>().ok());
            match named {
                Some(index) => format!("{part}\n  {}", program_line(&program, index)),
                None => part.clone(),
            }
        })
        .collect();
    assert!(
        parted.is_empty(),
        "{} of {cases} cases for each target part:\n{}",
        parted.len(),
        shown.join("\n")
    );
    eprintln!("{cases} cases for each of {} targets", Target::ALL.len());
}

/// The declaration of `T{index}` in the program.
fn program_line(program: &str, index: usize) -> &str {
    let start = format!("T{index} = ");
    program
        .lines()
        .find(|line| line.starts_with(&start))
        .unwrap_or("")
}
