//! Each atomic access of the code form at each order its instruction
//! admits (`atomic.lus`, `LoadOrder`, `StoreOrder`, `FailureOrder`) is
//! the instruction clang writes for the same access in C11 at that
//! order, on arm64: functions of the code form and their twins in C
//! built at -O2, and the instructions of each that touch memory or order
//! it (`ld`, `st`, `cas`, `swp`, `dmb`) the same, one by one. A read
//! whose order does not acquire is the C at `acquire`, and one that
//! writes at `.Release` the C at `acq_rel` (`llvm/atomics.rs`), so that
//! it passes no later store (`language/compilation.md`, Atomics). A twin
//! planted at another order is seen to differ.
//!
//! Each function also runs against its twin on a cell, at -O0 and at
//! -O2: what it gives and what it leaves in the cell are C's. What
//! `clang` writes goes under `compiler/target/tmp`.

mod clang;

use clang::printed;
use luminus_backend::code::{
    Convention, Declared, FunctionBuilder, FunctionFacts, MachineType, Order, Program, ScalarFacts,
    Update, Width, define,
};
use luminus_backend::llvm::llvm_text;
use luminus_target::Target;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};

const WORD: MachineType = MachineType::Integer(Width::Bits64);

const ORDERS: [Order; 5] = [
    Order::Relaxed,
    Order::Acquire,
    Order::Release,
    Order::AcquireRelease,
    Order::Sequential,
];

const UPDATES: [Update; 4] = [Update::Add, Update::Subtract, Update::Or, Update::And];

/// An atomic access and the orders it is written at.
#[derive(Clone, Copy)]
enum Access {
    Load(Order),
    Store(Order),
    Update(Update, Order),
    /// A compare and exchange, and whether the function gives whether
    /// the cell held what was expected, in place of what it held.
    Exchange {
        success: Order,
        failure: Order,
        held: bool,
    },
    Fence(Order),
}

fn order_name(order: Order) -> &'static str {
    match order {
        Order::Relaxed => "relaxed",
        Order::Acquire => "acquire",
        Order::Release => "release",
        Order::AcquireRelease => "acquire_release",
        Order::Sequential => "sequential",
    }
}

fn update_name(update: Update) -> &'static str {
    match update {
        Update::Add => "add",
        Update::Subtract => "sub",
        Update::Or => "or",
        Update::And => "and",
    }
}

/// The C11 order of an order where nothing is read.
fn c_order(order: Order) -> &'static str {
    match order {
        Order::Relaxed => "__ATOMIC_RELAXED",
        Order::Acquire => "__ATOMIC_ACQUIRE",
        Order::Release => "__ATOMIC_RELEASE",
        Order::AcquireRelease => "__ATOMIC_ACQ_REL",
        Order::Sequential => "__ATOMIC_SEQ_CST",
    }
}

/// The C11 order of an order where a value is read: one that acquires.
fn c_read_order(order: Order) -> &'static str {
    match order {
        Order::Relaxed | Order::Acquire => "__ATOMIC_ACQUIRE",
        Order::Release | Order::AcquireRelease => "__ATOMIC_ACQ_REL",
        Order::Sequential => "__ATOMIC_SEQ_CST",
    }
}

impl Access {
    fn name(self) -> String {
        match self {
            Self::Load(order) => format!("load_{}", order_name(order)),
            Self::Store(order) => format!("store_{}", order_name(order)),
            Self::Update(update, order) => {
                format!("update_{}_{}", update_name(update), order_name(order))
            }
            Self::Exchange {
                success,
                failure,
                held,
            } => format!(
                "exchange_{}_{}{}",
                order_name(success),
                order_name(failure),
                if held { "_held" } else { "" }
            ),
            Self::Fence(order) => format!("fence_{}", order_name(order)),
        }
    }

    /// The parameters after the address, none for a fence, and whether
    /// it gives a value.
    fn shape(self) -> (usize, bool) {
        match self {
            Self::Load(_) => (0, true),
            Self::Store(_) => (1, false),
            Self::Update(..) => (1, true),
            Self::Exchange { .. } => (2, true),
            Self::Fence(_) => (0, false),
        }
    }

    /// The C twin, `c_` and its name, at `read` where a value is read
    /// and `plain` where none is.
    fn c(self, read: fn(Order) -> &'static str, plain: fn(Order) -> &'static str) -> String {
        let name = self.name();
        match self {
            Self::Load(order) => format!(
                "word c_{name}(word *at) {{ return __atomic_load_n(at, {}); }}\n",
                read(order)
            ),
            Self::Store(order) => format!(
                "void c_{name}(word *at, word value) {{ __atomic_store_n(at, value, {}); }}\n",
                plain(order)
            ),
            Self::Update(update, order) => format!(
                "word c_{name}(word *at, word by) {{ return __atomic_fetch_{}(at, by, {}); }}\n",
                update_name(update),
                read(order)
            ),
            Self::Exchange {
                success,
                failure,
                held,
            } => format!(
                "word c_{name}(word *at, word expected, word desired) {{ \
                 int held = __atomic_compare_exchange_n(at, &expected, desired, 0, {}, {}); \
                 return {}; }}\n",
                read(success),
                read(failure),
                if held { "held" } else { "expected" }
            ),
            Self::Fence(order) => format!(
                "void c_{name}(void) {{ __atomic_thread_fence({}); }}\n",
                plain(order)
            ),
        }
    }
}

/// Every access at every order its instruction admits.
fn accesses() -> Vec<Access> {
    let mut accesses = Vec::new();
    for order in ORDERS {
        if !matches!(order, Order::Release | Order::AcquireRelease) {
            accesses.push(Access::Load(order));
        }
        if !matches!(order, Order::Acquire | Order::AcquireRelease) {
            accesses.push(Access::Store(order));
        }
        for update in UPDATES {
            accesses.push(Access::Update(update, order));
        }
        for failure in [Order::Relaxed, Order::Acquire, Order::Sequential] {
            for held in [false, true] {
                accesses.push(Access::Exchange {
                    success: order,
                    failure,
                    held,
                });
            }
        }
        if order != Order::Relaxed {
            accesses.push(Access::Fence(order));
        }
    }
    accesses
}

/// The program of the accesses, each a function C calls.
fn program(accesses: &[Access]) -> Program {
    let mut program = Program::new();
    for &access in accesses {
        let (after, gives) = access.shape();
        let mut parameters = Vec::new();
        if !matches!(access, Access::Fence(_)) {
            parameters.push((MachineType::Address, ScalarFacts::default()));
        }
        parameters.extend((0..after).map(|_| (WORD, ScalarFacts::default())));
        let function = program.declare(Declared {
            name: access.name(),
            parameters,
            results: if gives { vec![WORD] } else { Vec::new() },
            convention: Convention::Symbol,
            facts: FunctionFacts::default(),
            c_type: None,
        });
        let (mut builder, entry) = FunctionBuilder::new(&mut program, function).expect("declared");
        let mut writer = builder.open(entry);
        let given = writer.parameters();
        let parameter = |place| given.get(place).expect("a parameter");
        match access {
            Access::Load(order) => {
                let value = writer.atomic_load(parameter(0), WORD, order);
                writer.give(&[value]);
            }
            Access::Store(order) => {
                writer.atomic_store(parameter(0), parameter(1), order);
                writer.give(&[]);
            }
            Access::Update(update, order) => {
                let value = writer.atomic_update(update, parameter(0), parameter(1), order);
                writer.give(&[value]);
            }
            Access::Exchange {
                success,
                failure,
                held,
            } => {
                let results = writer.compare_exchange(
                    parameter(0),
                    parameter(1),
                    parameter(2),
                    success,
                    failure,
                );
                let found = results.get(0).expect("what the cell held");
                let condition = results.get(1).expect("whether it held what was expected");
                if held {
                    let yes = writer.reserve(&[]);
                    let no = writer.reserve(&[]);
                    let (yes_block, no_block) = (yes.block(), no.block());
                    writer.branch(condition, (yes_block, &[]), (no_block, &[]));
                    let mut writer = builder.open(yes);
                    let one = writer.constant(WORD, 1);
                    writer.give(&[one]);
                    let mut writer = builder.open(no);
                    let zero = writer.constant(WORD, 0);
                    writer.give(&[zero]);
                } else {
                    writer.give(&[found]);
                }
            }
            Access::Fence(order) => {
                writer.fence(order);
                writer.give(&[]);
            }
        }
        let body = builder.finish().expect("every block written");
        define(&mut program, function, body).expect("the verifier admits it");
    }
    program
}

/// The C beside the program: the type of a word, and each twin.
fn c_twins(accesses: &[Access], read: fn(Order) -> &'static str) -> String {
    let mut c = String::from("typedef unsigned long long word;\n");
    for access in accesses {
        c.push_str(&access.c(read, c_order));
    }
    c
}

/// The instructions of each function of an arm64 assembly that touch
/// memory or order it, by the function's name.
fn ordering_instructions(assembly: &str) -> Vec<(String, Vec<String>)> {
    let mut functions: Vec<(String, Vec<String>)> = Vec::new();
    for line in assembly.lines() {
        if let Some(label) = line.strip_prefix('_')
            && let Some((name, _)) = label.split_once(':')
        {
            functions.push((name.to_owned(), Vec::new()));
            continue;
        }
        let Some(instruction) = line.strip_prefix('\t') else {
            continue;
        };
        let mnemonic = instruction.split_whitespace().next().unwrap_or_default();
        let ordering = ["ld", "st", "cas", "swp", "dmb"]
            .iter()
            .any(|start| mnemonic.starts_with(start));
        if ordering && let Some((_, instructions)) = functions.last_mut() {
            instructions.push(instruction.split_whitespace().collect::<Vec<_>>().join(" "));
        }
    }
    functions
}

/// The arm64 assembly clang writes at -O2 of a file, of LLVM's text
/// where `ir`, else of C.
fn assembly(name: &str, source: &str, ir: bool) -> String {
    let folder = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let path = folder.join(format!("{name}.{}", if ir { "ll" } else { "c" }));
    std::fs::write(&path, source).expect("the source is written");
    let built = Command::new("clang")
        .arg(format!(
            "--target={}",
            luminus_backend::target::triple(Target::Arm64Apple)
        ))
        .args(["-O2", "-S", "-Wno-override-module", "-x"])
        .arg(if ir { "ir" } else { "c" })
        .arg(&path)
        .args(["-o", "-"])
        .stdin(Stdio::null())
        .output()
        .expect("clang runs");
    assert!(
        built.status.success(),
        "clang refused {name}:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    String::from_utf8_lossy(&built.stdout).into_owned()
}

/// Each access's instructions against its twin's, at `read` for the C
/// of a read: the names of those that differ.
fn differing(name: &str, read: fn(Order) -> &'static str) -> Vec<String> {
    let accesses = accesses();
    let program = program(&accesses);
    let text = llvm_text(
        &program,
        Target::Arm64Apple,
        luminus_backend::llvm::Facts::Written,
    )
    .expect("emitted");
    let ours = ordering_instructions(&assembly(&format!("{name}.program"), &text, true));
    let theirs = ordering_instructions(&assembly(
        &format!("{name}.c"),
        &c_twins(&accesses, read),
        false,
    ));
    let mut differing = Vec::new();
    for access in &accesses {
        let name = access.name();
        let of = |functions: &[(String, Vec<String>)], wanted: &str| {
            functions
                .iter()
                .find(|(function, _)| function == wanted)
                .map(|(_, instructions)| instructions.clone())
                .unwrap_or_else(|| panic!("no function {wanted} in the assembly"))
        };
        let (mine, twin) = (of(&ours, &name), of(&theirs, &format!("c_{name}")));
        assert!(
            !mine.is_empty(),
            "{name} touches no memory and orders nothing"
        );
        if mine != twin {
            differing.push(format!("{name}: {mine:?} against C's {twin:?}"));
        }
    }
    differing
}

#[test]
fn each_access_at_each_order_is_the_instruction_clang_writes_on_arm64() {
    let differing = differing("atomics", c_read_order);
    assert!(differing.is_empty(), "{}", differing.join("\n"));
}

#[test]
fn a_twin_planted_at_the_order_of_c_is_seen_to_differ() {
    // A read that does not acquire is written at `acquire`: its twin at
    // C's own order, `ldr` for `ldapr`, differs.
    let differing = differing("atomics_planted", c_order);
    assert!(
        differing
            .iter()
            .any(|line| line.starts_with("load_relaxed:")),
        "{}",
        differing.join("\n")
    );
}

#[test]
fn each_access_gives_and_leaves_what_c_does() {
    let accesses = accesses();
    let program = program(&accesses);
    let mut c = c_twins(&accesses, c_read_order);
    for access in &accesses {
        let name = access.name();
        let (after, gives) = access.shape();
        let result = if gives { "word " } else { "void " };
        let parameters = match (access, after) {
            (Access::Fence(_), _) => "void".to_owned(),
            (_, 0) => "word *".to_owned(),
            (_, after) => format!("word *{}", ", word".repeat(after)),
        };
        let _ = writeln!(c, "{result}{name}({parameters});");
    }
    c.push_str(
        "#include <stdio.h>\n#include <stdlib.h>\n\
         static word mine, theirs;\n\
         static const word values[] = {0, 1, 0x7fffffffffffffffULL, 0x8000000000000000ULL,\n\
         0xf0f0f0f0f0f0f0f0ULL, 0xffffffffffffffffULL};\n\
         #define COUNT (sizeof values / sizeof values[0])\n\
         static void same(const char *name, word a, word b) {\n\
         if (a != b) { printf(\"%s: %llx against C's %llx\\n\", name, a, b); exit(1); } }\n\
         int main(void) {\n\
         for (unsigned i = 0; i < COUNT; i++) for (unsigned j = 0; j < COUNT; j++) {\n\
         word held = values[i], by = values[j];\n",
    );
    for access in &accesses {
        let name = access.name();
        let both = |call: &str| {
            format!(
                "mine = held; theirs = held;\n\
                 {{ {} }}\n\
                 same(\"{name}, the cell\", mine, theirs);\n",
                call
            )
        };
        let call = match access {
            Access::Load(_) => format!("same(\"{name}\", {name}(&mine), c_{name}(&theirs));"),
            Access::Store(_) => format!("{name}(&mine, by); c_{name}(&theirs, by);"),
            Access::Update(..) => {
                format!("same(\"{name}\", {name}(&mine, by), c_{name}(&theirs, by));")
            }
            Access::Exchange { .. } => {
                format!("same(\"{name}\", {name}(&mine, by, ~held), c_{name}(&theirs, by, ~held));")
            }
            Access::Fence(_) => format!("{name}(); c_{name}();"),
        };
        c.push_str(&both(&call));
    }
    c.push_str("}\nprintf(\"every access agrees\\n\");\nreturn 0;\n}\n");
    for output in printed("atomics_run", &program, &c, &["-O0", "-O2"], true) {
        assert_eq!(output, "every access agrees\n");
    }
}
