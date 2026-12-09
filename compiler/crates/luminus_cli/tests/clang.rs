//! `clang` reads every construct the emitter writes: each program here is
//! functions the builder writes by hand, verified, written as LLVM text
//! and compiled by `clang` for each target. The first function of each is
//! a C entry, so that `-O2` keeps every function it reaches and `clang`
//! makes the code of each. A C entry that calls `puts`
//! with a string of the data is linked and run on this machine.
//!
//! What `clang` writes goes under `compiler/target/tmp`.

use luminus_backend::code::{
    Comparison, Convention, Cycle, Declared, Function, FunctionBuilder, FunctionFacts, MachineType,
    Program, Range, ScalarFacts, Width, define,
};
use luminus_backend::llvm::llvm_text;
use luminus_cli::{Linked, Output, clang};
use luminus_copies::{CType, Prototype};
use luminus_structures::Id;
use luminus_target::Target;
use std::path::PathBuf;

const WORD: MachineType = MachineType::Integer(Width::Bits64);
const INT: MachineType = MachineType::Integer(Width::Bits32);

fn declare(
    program: &mut Program,
    name: &str,
    parameters: &[(MachineType, ScalarFacts)],
    results: &[MachineType],
    convention: Convention,
) -> Id<Function> {
    program.declare(Declared {
        name: name.to_owned(),
        parameters: parameters.to_vec(),
        results: results.to_vec(),
        convention,
        facts: FunctionFacts::default(),
        c_type: None,
    })
}

fn plain(machine_type: MachineType) -> (MachineType, ScalarFacts) {
    (machine_type, ScalarFacts::default())
}

/// A branch on a comparison to two blocks and their join, whose
/// parameter is a `phi`, from a parameter with a range and `noundef`.
fn branch_and_join(program: &mut Program) {
    let bounded = ScalarFacts {
        defined: true,
        range: Some(Range { low: 0, high: 100 }),
    };
    let least = declare(
        program,
        "least",
        &[(WORD, bounded), plain(WORD)],
        &[WORD],
        Convention::Symbol,
    );
    let (mut builder, entry) = FunctionBuilder::new(program, least).expect("declared");
    let mut writer = builder.open(entry);
    let [a, b] = [0, 1].map(|place| writer.parameters().get(place).expect("a parameter"));
    let join = writer.reserve(&[WORD]);
    let left = writer.reserve(&[]);
    let right = writer.reserve(&[]);
    let below = writer.compare(Comparison::Less { signed: false }, a, b);
    let join_block = join.block();
    writer.branch(below, (left.block(), &[]), (right.block(), &[]));
    builder.open(left).jump(join_block, &[a]);
    builder.open(right).jump(join_block, &[b]);
    let writer = builder.open(join);
    let result = writer.parameters().get(0).expect("one parameter");
    writer.give(&[result]);
    let body = builder.finish().expect("every block written");
    define(program, least, body).expect("verified");
}

/// Each comparison, of integers and of addresses, and a constant of each
/// width in place.
fn comparisons(program: &mut Program) {
    let compare = declare(
        program,
        "compare",
        &[plain(INT), plain(MachineType::Address)],
        &[],
        Convention::Symbol,
    );
    let (mut builder, entry) = FunctionBuilder::new(program, compare).expect("declared");
    let mut writer = builder.open(entry);
    let [a, address] = [0, 1].map(|place| writer.parameters().get(place).expect("a parameter"));
    let b = writer.constant(INT, u64::from(u32::MAX));
    for comparison in [
        Comparison::Equal,
        Comparison::NotEqual,
        Comparison::Less { signed: true },
        Comparison::Less { signed: false },
        Comparison::LessOrEqual { signed: true },
        Comparison::LessOrEqual { signed: false },
    ] {
        let _ = writer.compare(comparison, a, b);
    }
    let _ = writer.compare(Comparison::Equal, address, address);
    for (width, highest) in [(Width::Bits8, 0xFF), (Width::Bits16, 0xFFFF)] {
        let narrow = writer.constant(MachineType::Integer(width), highest);
        let _ = writer.compare(Comparison::Equal, narrow, narrow);
    }
    writer.give(&[]);
    let body = builder.finish().expect("every block written");
    define(program, compare, body).expect("verified");
}

/// Two functions of one cycle that call each other in tail position, and
/// a call of one from outside the cycle.
fn cycle_of_tail_calls(program: &mut Program) {
    let cycle = Convention::Cycle(Cycle(0));
    let even = declare(program, "even", &[plain(WORD), plain(WORD)], &[WORD], cycle);
    let odd = declare(program, "odd", &[plain(WORD), plain(WORD)], &[WORD], cycle);
    let outside = declare(
        program,
        "outside",
        &[plain(WORD)],
        &[WORD],
        Convention::Symbol,
    );
    for (function, other) in [(even, odd), (odd, even)] {
        let (mut builder, entry) = FunctionBuilder::new(program, function).expect("declared");
        let mut writer = builder.open(entry);
        let [n, m] = [0, 1].map(|place| writer.parameters().get(place).expect("a parameter"));
        let done = writer.reserve(&[]);
        let more = writer.reserve(&[]);
        let equal = writer.compare(Comparison::Equal, n, m);
        writer.branch(equal, (done.block(), &[]), (more.block(), &[]));
        builder.open(done).give(&[n]);
        let mut writer = builder.open(more);
        let results = writer.call(other, &[m, n]);
        let given: Vec<_> = results.iter().collect();
        writer.give(&given);
        let body = builder.finish().expect("every block written");
        define(program, function, body).expect("verified");
    }
    let (mut builder, entry) = FunctionBuilder::new(program, outside).expect("declared");
    let mut writer = builder.open(entry);
    let n = writer.parameters().get(0).expect("a parameter");
    let zero = writer.constant(WORD, 0);
    let results = writer.call(even, &[n, zero]);
    let given: Vec<_> = results.iter().collect();
    writer.give(&given);
    let body = builder.finish().expect("every block written");
    define(program, outside, body).expect("verified");
}

/// A function that gives two results, and a call that takes them apart;
/// a function that gives none, and a call of it.
fn several_results_and_none(program: &mut Program) {
    let swap = declare(
        program,
        "swap",
        &[plain(WORD), plain(WORD)],
        &[WORD, WORD],
        Convention::Internal,
    );
    let nothing = declare(program, "nothing", &[], &[], Convention::Internal);
    let first = declare(
        program,
        "first",
        &[plain(WORD), plain(WORD)],
        &[WORD],
        Convention::Symbol,
    );
    let (mut builder, entry) = FunctionBuilder::new(program, swap).expect("declared");
    let writer = builder.open(entry);
    let [a, b] = [0, 1].map(|place| writer.parameters().get(place).expect("a parameter"));
    writer.give(&[b, a]);
    let body = builder.finish().expect("every block written");
    define(program, swap, body).expect("verified");
    let (mut builder, entry) = FunctionBuilder::new(program, nothing).expect("declared");
    builder.open(entry).give(&[]);
    let body = builder.finish().expect("every block written");
    define(program, nothing, body).expect("verified");
    let (mut builder, entry) = FunctionBuilder::new(program, first).expect("declared");
    let mut writer = builder.open(entry);
    let [a, b] = [0, 1].map(|place| writer.parameters().get(place).expect("a parameter"));
    let _ = writer.call(nothing, &[]);
    let swapped = writer.call(swap, &[a, b]);
    writer.give(&[swapped.get(0).expect("two results")]);
    let body = builder.finish().expect("every block written");
    define(program, first, body).expect("verified");
}

/// A path the rules proved empty, and an address that is never null.
fn unreachable_and_never_null(program: &mut Program) {
    let never_null = ScalarFacts {
        defined: true,
        range: Some(Range {
            low: 1,
            high: u64::MAX,
        }),
    };
    let checked = declare(
        program,
        "checked",
        &[
            (MachineType::Address, never_null),
            plain(MachineType::Address),
        ],
        &[MachineType::Address],
        Convention::Symbol,
    );
    let (mut builder, entry) = FunctionBuilder::new(program, checked).expect("declared");
    let mut writer = builder.open(entry);
    let [at, other] = [0, 1].map(|place| writer.parameters().get(place).expect("a parameter"));
    let same = writer.reserve(&[]);
    let empty = writer.reserve(&[]);
    let equal = writer.compare(Comparison::Equal, at, other);
    writer.branch(equal, (same.block(), &[]), (empty.block(), &[]));
    builder.open(same).give(&[at]);
    builder.open(empty).unreachable();
    let body = builder.finish().expect("every block written");
    define(program, checked, body).expect("verified");
}

/// `main`, a C entry, that calls `puts` with a string of the data and
/// gives 0.
fn says_hello(program: &mut Program) {
    let int = CType::Number {
        bytes: 4,
        signed: true,
    };
    let puts = program.symbol(
        b"puts",
        Prototype::new(vec![CType::Address], None, Some(int)),
    );
    let hello = program.data(b"hello\0", 1);
    let main = declare(program, "main", &[], &[INT], Convention::Symbol);
    let (mut builder, entry) = FunctionBuilder::new(program, main).expect("declared");
    let mut writer = builder.open(entry);
    let text = writer.data_address(hello);
    let _ = writer.call_symbol(puts, &[text]);
    let zero = writer.constant(INT, 0);
    writer.give(&[zero]);
    let body = builder.finish().expect("every block written");
    define(program, main, body).expect("verified");
}

/// A construct: its name and what writes it into a program.
type Construct = (&'static str, fn(&mut Program));

const CONSTRUCTS: [Construct; 6] = [
    ("branch_and_join", branch_and_join),
    ("comparisons", comparisons),
    ("cycle_of_tail_calls", cycle_of_tail_calls),
    ("several_results_and_none", several_results_and_none),
    ("unreachable_and_never_null", unreachable_and_never_null),
    ("says_hello", says_hello),
];

fn written(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name)
}

#[test]
fn clang_reads_each_construct_for_each_target() {
    let mut read = 0;
    for (name, write) in CONSTRUCTS {
        let mut program = Program::new();
        write(&mut program);
        for target in Target::ALL {
            let text = llvm_text(&program, target, luminus_backend::llvm::Facts::Written)
                .expect("emitted");
            let object = written(&format!("{name}.{}.o", target.name()));
            if let Err(failed) = clang(&text, target, (Output::Object, &object), &Linked::default())
            {
                panic!("{name} for {}: {failed}\n{text}", target.name());
            }
            read += 1;
        }
    }
    assert_eq!(read, CONSTRUCTS.len() * Target::ALL.len());
}

#[test]
fn a_c_entry_that_calls_puts_runs_and_prints_its_line() {
    let Some(target) = Target::host() else {
        return;
    };
    let mut program = Program::new();
    says_hello(&mut program);
    let text = llvm_text(&program, target, luminus_backend::llvm::Facts::Written).expect("emitted");
    let path = written("says_hello");
    if let Err(failed) = clang(&text, target, (Output::Program, &path), &Linked::default()) {
        panic!("{failed}\n{text}");
    }
    let ran = std::process::Command::new(&path)
        .output()
        .expect("the program runs");
    assert!(ran.status.success());
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "hello\n");
}
