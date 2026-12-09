//! The command line: a budget of the run is set by `--budget NAME=N`
//! (`language/errors.md`, Limits), and a wrong one is a wrong use; `dump
//! core` writes each definition as the core holds it (Terms); `--fix`
//! applies the fixes in rounds to the files the paths name (Fixes); a
//! run is for its target, which `std.target` names (`language/
//! library.md`, The target), and has no root `--root` does not give;
//! `build` checks its file as the root module of a build (`language/
//! library.md`, `main`) and makes its program, `run` runs it, `dump
//! copies` writes the copies it runs (`language/compilation.md`,
//! Instances) and `dump code` the program they lower to; a form the
//! lowering does not write yet is LUS9004 (`language/errors.md`).

use std::path::{Path, PathBuf};

/// Runs `luminus check` over a program of `tests/` with the root `std`
/// at `library/` and the options given: its exit status and what it
/// wrote.
fn check(options: &[&str], program: &str) -> (u8, String) {
    run(&["check"], options, program)
}

/// Runs a command of `luminus` over a program of `tests/`, as `check`.
fn run(command: &[&str], options: &[&str], program: &str) -> (u8, String) {
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests");
    let mut arguments: Vec<String> = command.iter().map(|word| (*word).to_owned()).collect();
    arguments.push("--root".to_owned());
    arguments.push(format!("std={}", tests.join("../library").display()));
    arguments.extend(options.iter().map(|option| (*option).to_owned()));
    arguments.push(tests.join(program).display().to_string());
    let (mut output, mut errors) = (Vec::new(), Vec::new());
    let status = luminus_cli::run(&arguments, &mut output, &mut errors);
    let written = String::from_utf8(output).expect("the output is text")
        + &String::from_utf8(errors).expect("the errors are text");
    (status, written)
}

/// A program of `tests/externals` run with the C file beside it, which
/// gives its status.
fn run_with_c(program: &str) -> (u8, String) {
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests");
    let c_file = tests.join(format!("{program}.c"));
    run(
        &["run"],
        &[&c_file.display().to_string()],
        &format!("{program}.lus"),
    )
}

#[test]
fn a_budget_of_the_run_is_set_by_the_command() {
    let program = "elaboration/budgets.lus";
    // By default the budget of splits is passed once, as the program
    // marks.
    let (status, written) = check(&[], program);
    assert_eq!(status, 1, "{written}");
    assert_eq!(written.matches("error[LUS9002]").count(), 1, "{written}");
    // A larger one checks the definition.
    let (status, written) = check(&["--budget", "splits=65"], program);
    assert_eq!(status, 0, "{written}");
    // A smaller one is passed by the definition marked `budget(2)` too.
    let (status, written) = check(&["--budget", "splits=32"], program);
    assert_eq!(status, 1, "{written}");
    assert_eq!(written.matches("error[LUS9002]").count(), 2, "{written}");
}

#[test]
fn a_budget_with_no_name_or_no_number_is_a_wrong_use() {
    for budget in ["split=1", "splits", "splits=-1", "=3"] {
        let (status, written) = check(&["--budget", budget], "elaboration/budgets.lus");
        assert_eq!(status, 2, "{budget}: {written}");
    }
}

#[test]
fn dump_core_writes_every_call_by_its_name_and_every_constructor_with_its_type() {
    let (status, written) = run(&["dump", "core"], &[], "elaboration/messages_core.lus");
    assert_eq!(status, 0, "{written}");
    // A constructor with its type and its parameters before the dot, and
    // an operator as the call of its function.
    assert!(
        written.contains("Pair(Natural, Flag).Make(m, "),
        "{written}"
    );
    assert!(written.contains("natural_sum(n, 1)"), "{written}");
    let (status, _) = run(&["dump"], &[], "elaboration/messages_core.lus");
    assert_eq!(status, 2);
}

/// Runs the command with exactly the arguments given: its exit status and
/// what it wrote.
fn command(arguments: &[String]) -> (u8, String) {
    let (mut output, mut errors) = (Vec::new(), Vec::new());
    let status = luminus_cli::run(arguments, &mut output, &mut errors);
    let written = String::from_utf8(output).expect("the output is text")
        + &String::from_utf8(errors).expect("the errors are text");
    (status, written)
}

/// A folder of its own for a test, made new.
fn folder(name: &str) -> PathBuf {
    let folder =
        std::env::temp_dir().join(format!("luminus-command-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(folder.join("app")).expect("the folder is made");
    folder
}

/// A call whose entries have no names, where the callee runs: LUS2059,
/// whose fix names them.
const UNNAMED: &str = "minimum = function (a: u64, b: u64) -> u64 { a };\n\
                       unnamed = function (x: u64, y: u64) -> u64 { minimum(x, y) };\n";

#[test]
fn fix_writes_the_files_the_paths_name_and_no_other() {
    let folder = folder("fix");
    let main = folder.join("main.lus");
    let reached = folder.join("app/reached.lus");
    std::fs::write(
        &reached,
        format!(
            "public {}",
            UNNAMED.replace("\nunnamed", "\npublic unnamed")
        ),
    )
    .unwrap();
    // `again` has a fix in its own file; `uses` rests on `unnamed`, so
    // the error of the file it reaches is said, with a fix there.
    std::fs::write(
        &main,
        "(minimum, unnamed) = app.reached;\n\
         again = function (x: u64, y: u64) -> u64 { minimum(x, y) };\n\
         uses = function (x: u64) -> u64 { unnamed(x = x, y = x) };\n",
    )
    .unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../library");
    let arguments = |fix: bool| {
        let mut arguments = vec!["check".to_owned()];
        for (name, directory) in [("std", library.clone()), ("app", folder.join("app"))] {
            arguments.push("--root".to_owned());
            arguments.push(format!("{name}={}", directory.display()));
        }
        if fix {
            arguments.push("--fix".to_owned());
        }
        arguments.push(main.display().to_string());
        arguments
    };
    let (status, written) = command(&arguments(true));
    let fixed = std::fs::read_to_string(&main).unwrap();
    let left = std::fs::read_to_string(&reached).unwrap();
    // The file of the path is fixed and checks; the file it only reaches
    // is not written, and its error is said where the definition rests
    // on it.
    assert!(
        fixed.contains("minimum(a = x, b = y)"),
        "{fixed}\n{written}"
    );
    assert!(left.contains("minimum(x, y)"), "{left}");
    assert_eq!(status, 1, "{written}");
    assert!(written.contains("reached.lus:2"), "{written}");
    assert!(!written.contains("main.lus:2"), "{written}");
    // What was written checks as it was said.
    let (again, said) = command(&arguments(false));
    assert_eq!(again, 1, "{said}");
    assert!(said.contains("reached.lus:2"), "{said}");
    assert!(!said.contains("main.lus:2"), "{said}");
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn fix_stops_at_its_budget_of_rounds() {
    let folder = folder("rounds");
    let main = folder.join("main.lus");
    std::fs::write(&main, UNNAMED).unwrap();
    let (status, written) = run(
        &["check"],
        &["--fix", "--budget", "rounds=0"],
        &main.display().to_string(),
    );
    assert_eq!(status, 1, "{written}");
    assert!(written.contains("budget of 0 rounds"), "{written}");
    assert_eq!(std::fs::read_to_string(&main).unwrap(), UNNAMED);
    let (status, _) = run(&["dump", "core"], &["--fix"], &main.display().to_string());
    assert_eq!(status, 2);
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn a_run_is_for_its_target_and_std_target_names_it() {
    let folder = folder("target");
    let main = folder.join("main.lus");
    std::fs::write(
        &main,
        "(Target, target) = std.target;\n\
         linux = function () -> Equal(target, .X86_64Linux) { .Reflexivity };\n",
    )
    .unwrap();
    // A `target.lus` under the root `std` is not read.
    let std = folder.join("std");
    std::fs::create_dir_all(&std).unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../library");
    for entry in std::fs::read_dir(library).unwrap() {
        let path = entry.unwrap().path();
        std::fs::copy(&path, std.join(path.file_name().unwrap())).unwrap();
    }
    std::fs::write(std.join("target.lus"), "public target = 0;\n").unwrap();
    let main = main.display().to_string();
    let root = format!("std={}", std.display());
    for (target, expected) in [("x86_64-linux", 0), ("arm64-apple", 1)] {
        let arguments = ["check", "--root", &root, "--target", target, &main];
        let arguments: Vec<String> = arguments.iter().map(|word| (*word).to_owned()).collect();
        let (status, written) = command(&arguments);
        assert_eq!(status, expected, "{target}: {written}");
    }
    let (status, written) = command(&[
        "check".to_owned(),
        "--target".to_owned(),
        "vax".to_owned(),
        main,
    ]);
    assert_eq!(status, 2, "{written}");
    let _ = std::fs::remove_dir_all(&folder);
}

/// Runs a command of `luminus` over `program`, written as `main.lus` in a
/// folder of its own, with a root `std` that is `library/` with the
/// attribute of one role taken out: its exit status and what it wrote.
/// So a form that reads that role meets a run that plays it not.
fn without_role(name: &str, command_name: &str, role: &str, program: &str) -> (u8, String) {
    let folder = folder(name);
    let std = folder.join("std");
    std::fs::create_dir_all(&std).unwrap();
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../library");
    let (alone, first) = (format!("#[role({role})]\n"), format!("#[role({role}), "));
    for entry in std::fs::read_dir(library).unwrap() {
        let path = entry.unwrap().path();
        let text = std::fs::read_to_string(&path).unwrap();
        let text = text.replace(&alone, "").replace(&first, "#[");
        std::fs::write(std.join(path.file_name().unwrap()), text).unwrap();
    }
    let main = folder.join("main.lus");
    std::fs::write(&main, program).unwrap();
    let mut arguments = vec![
        command_name.to_owned(),
        "--root".to_owned(),
        format!("std={}", std.display()),
    ];
    if command_name == "build" {
        arguments.extend(["-o".to_owned(), folder.join("main").display().to_string()]);
    }
    arguments.push(main.display().to_string());
    let found = command(&arguments);
    let _ = std::fs::remove_dir_all(&folder);
    found
}

/// A form that needs a role no declaration of the run plays is LUS1004 at
/// the form (library.md, Roles): here three open requests at one token,
/// which take halves, over a `std` whose `part_half` plays no role.
#[test]
fn a_form_needs_a_role_no_declaration_plays() {
    let (status, written) = without_role(
        "half",
        "check",
        "part_half",
        "(Pointer, Access, Part) = std.memory;\n\
         external consume: function (T: Type = _, at: Pointer(T), \
         content: ghost Content(T) = _, part: Part = _, \
         access: Access(at, content, part = part) = _);\n\
         keeps_third = function (\n\
         \x20   T: Type = _,\n\
         \x20   a: Pointer(T), b: Pointer(T), c: Pointer(T),\n\
         \x20   x: ghost Content(T) = _, y: ghost Content(T) = _, z: ghost Content(T) = _,\n\
         \x20   p: Part = _, q: Part = _, r: Part = _,\n\
         \x20   first: Access(a, x, part = p) = _, second: Access(b, y, part = q) = _, \
         third: Access(c, z, part = r) = _,\n\
         ) -> (first, second) {\n\
         \x20   consume(at = c);\n\
         };\n\
         three_quarters = function (at: Pointer(u64), v: ghost u64, h: Access(at, v)) \
         -> (h: Access(at, v, part = 3/4)) {\n\
         \x20   keeps_third(a = at, b = at, c = at);\n\
         };\n",
    );
    assert_eq!(status, 1, "{written}");
    assert!(written.contains("LUS1004"), "{written}");
    assert!(written.contains("main.lus:13:5"), "{written}");
    assert!(!written.contains("LUS9003"), "{written}");
}

/// The measure of a part that goes down by no list reads the fuel
/// (values.md, How it ends): a loop, a function in a body and a cycle of
/// definitions are LUS1004 where the run plays no
/// `every_natural_is_accessible`, and not LUS5005 or LUS5001.
#[test]
fn a_measure_needs_the_fuel() {
    let (status, written) = without_role(
        "fuel",
        "check",
        "every_natural_is_accessible",
        "halving = function (n: Natural) -> Natural {\n\
         \x20   match n { .Zero { .Zero } .Successor(p) { self(half(n)) } }\n\
         };\n\
         by_two = function (n: u64) -> u64 {\n\
         \x20   count: u64 = n;\n\
         \x20   loop again {\n\
         \x20       .Yes = 1 < count else { .No { count } };\n\
         \x20       mutable count = count - 2;\n\
         \x20       again()\n\
         \x20   }\n\
         };\n",
    );
    assert_eq!(status, 1, "{written}");
    assert_eq!(written.matches("error[LUS1004]").count(), 2, "{written}");
    assert!(written.contains("main.lus:2:47"), "{written}");
    assert!(written.contains("main.lus:6:5"), "{written}");
    assert!(!written.contains("LUS5005"), "{written}");
    assert!(!written.contains("LUS5001"), "{written}");
}

/// A proof of `Valid` reads the size of the type (proofs.md, `Valid`):
/// where the run plays no `size_of` it is LUS1004 at the hole, and not
/// LUS3005, which would say the layout is not known.
#[test]
fn a_proof_of_bytes_needs_the_size() {
    let (status, written) = without_role(
        "size",
        "check",
        "size_of",
        "(Valid, numbers) = std.bytes;\n\
         seven: Valid(u8, contents(numbers([7]))) = _;\n",
    );
    assert_eq!(status, 1, "{written}");
    assert!(written.contains("LUS1004"), "{written}");
    assert!(written.contains("main.lus:2:44"), "{written}");
    assert!(!written.contains("LUS3005"), "{written}");
}

/// The `Mask` of the first thread is in scope in `main` (library.md,
/// `main`): a build whose run plays no `Mask` is LUS1004 at `main`, and
/// not a `main` entered under nothing.
#[test]
fn the_entry_of_main_needs_its_roles() {
    let (status, written) = without_role(
        "entry",
        "build",
        "Mask",
        "(Effects) = std.effects;\n\
         main = function (effects: Effects(.Nil)) -> (effects: Effects(_) = _) { };\n",
    );
    assert_eq!(status, 1, "{written}");
    assert!(written.contains("LUS1004"), "{written}");
    assert!(written.contains("main.lus:2:8"), "{written}");
}

#[test]
fn a_run_has_no_root_its_command_does_not_give() {
    let folder = folder("roots");
    let main = folder.join("main.lus");
    // The prelude is a module of the root `std`, which this run lacks.
    std::fs::write(
        &main,
        "same = function (n: u64) -> Equal(n, n) { .Reflexivity };\n",
    )
    .unwrap();
    let (status, written) = command(&["check".to_owned(), main.display().to_string()]);
    assert_eq!(status, 1, "{written}");
    assert!(written.contains("LUS1004"), "{written}");
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn dump_core_writes_a_branch_by_its_constructor_a_field_by_its_name_and_the_lowest_sort() {
    let folder = folder("dump");
    let main = folder.join("main.lus");
    std::fs::write(
        &main,
        "Shade = free type { Light, Dark };\n\
         Pair = free type { (first: u64, second: u64) };\n\
         make = function (n: u64) -> Pair { .(first = n, second = n) };\n\
         pick = function (s: Shade) -> u64 { match s { .Light { 1 } .Dark { 2 } } };\n\
         of_call = function (n: u64) -> u64 { make(n).second };\n\
         flat = function (T: lowest tracked Type, x: T) -> T { x };\n",
    )
    .unwrap();
    let (status, written) = run(&["dump", "core"], &[], &main.display().to_string());
    assert_eq!(status, 0, "{written}");
    assert!(
        written.contains(".Light() { 1 } .Dark() { 2 }"),
        "{written}"
    );
    assert!(written.contains("make(n).second"), "{written}");
    assert!(written.contains("T: lowest tracked Type"), "{written}");
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn build_checks_its_file_as_the_root_of_a_build() {
    // Each of these asks, in `main`, for a token a build enters it under:
    // the `Mask` of the first thread, or the access to a static cell. As
    // the root of a build each checks, as the runner checks it, and stops
    // only where the lowering does not write a form yet.
    for example in [
        "arc_shared",
        "counter",
        "flag",
        "halves",
        "mutex_counter",
        "register",
        "seq_cell",
    ] {
        let program = format!("../examples/{example}.lus");
        let (_, written) = run(&["dump", "code"], &[], &program);
        let errors = written.matches("error[").count();
        assert_eq!(
            errors,
            written.matches("error[LUS9004]").count(),
            "{example}: {written}"
        );
        let (status, written) = check(&[], &program);
        assert_eq!(status, 1, "{example}: {written}");
        assert!(written.contains("error[LUS4018]"), "{example}: {written}");
    }
}

#[test]
fn check_reads_no_file_as_the_root_of_a_build() {
    // The root module is the file named to `build` or `run`
    // (`language/compilation.md`, Symbols), and `main` is that of the
    // root module (`language/library.md`, `main`). A file named to
    // `check` is a module: its `main` is a function entered under its
    // own binders, and a call there that asks the `Mask` or the
    // `Obligations` of the first thread finds none. As the root of a
    // build the same file checks.
    let program = "concurrency/main_holds.lus";
    let (status, written) = check(&[], program);
    assert_eq!(status, 1, "{written}");
    assert_eq!(written.matches("error[").count(), 1, "{written}");
    assert!(written.contains("error[LUS4018]"), "{written}");
    assert!(written.contains("main_holds.lus:16:5"), "{written}");
    let (_, written) = run(&["dump", "code"], &[], program);
    assert_eq!(written.matches("error[").count(), 0, "{written}");
}

#[test]
fn build_takes_one_file_and_no_fix() {
    let program = "../examples/hello.lus";
    let (status, written) = run(&["build"], &["--fix"], program);
    assert_eq!(status, 2, "{written}");
    let (status, written) = run(&["build"], &["../examples/counter.lus"], program);
    assert_eq!(status, 2, "{written}");
    let (status, written) = run(&["build"], &[], "../examples");
    assert_eq!(status, 2, "{written}");
}

/// A file under the folder of temporary files of the tests.
fn temporary(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name)
}

#[test]
fn dump_code_writes_main_as_the_c_entry_and_its_two_calls_of_puts() {
    let (status, written) = run(&["dump", "code"], &[], "../examples/hello.lus");
    assert_eq!(status, 0, "{written}");
    assert!(
        written.starts_with("symbol puts(address) -> (i32)\n"),
        "{written}"
    );
    assert!(
        written.contains("function main() -> (i32) symbol {"),
        "{written}"
    );
    assert_eq!(written.matches("call symbol puts").count(), 2, "{written}");
}

#[test]
fn build_makes_the_program_or_writes_its_llvm_text() {
    let text = temporary("hello.ll");
    let path = text.display().to_string();
    let (status, written) = run(
        &["build"],
        &["--emit-ir", "-o", &path],
        "../examples/hello.lus",
    );
    assert_eq!(status, 0, "{written}");
    let text = std::fs::read_to_string(&text).expect("the text is written");
    assert!(text.contains("define i32 @\"main\"()"), "{text}");
    assert!(text.contains("c\"hello\\00\""), "{text}");
    let Some(host) = luminus_target::Target::host() else {
        return;
    };
    let program = temporary("hello");
    let path = program.display().to_string();
    let (status, written) = run(
        &["build"],
        &["--target", host.name(), "-o", &path],
        "../examples/hello.lus",
    );
    assert_eq!(status, 0, "{written}");
    let ran = std::process::Command::new(&program)
        .output()
        .expect("it runs");
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "hello\nworld\n");
}

#[test]
fn no_attributes_writes_none_of_the_facts() {
    let written_of = |program: &str, options: &[&str], name: &str| {
        let text = temporary(name);
        let path = text.display().to_string();
        let mut given = vec!["--emit-ir", "-o", path.as_str()];
        given.extend_from_slice(options);
        let (status, written) = run(&["build"], &given, program);
        assert_eq!(status, 0, "{written}");
        std::fs::read_to_string(&text).expect("the text is written")
    };
    let written_with =
        |options: &[&str], name: &str| written_of("../examples/widths.lus", options, name);
    let facts = written_with(&[], "widths_facts.ll");
    assert!(facts.contains(" nounwind"), "{facts}");
    let bare = written_with(&["--no-attributes"], "widths_bare.ll");
    for name in [
        " nounwind",
        " nuw",
        " nsw",
        " inbounds",
        " noundef",
        " range(",
    ] {
        assert!(!bare.contains(name), "{name} in {bare}");
    }
    let (status, _) = run(&["check"], &["--no-attributes"], "../examples/widths.lus");
    assert_ne!(status, 0);
    // What a proof in scope says is assumed, and with no facts it is not.
    let proofs = "computation/a_proof_in_scope_holds_where_it_runs.lus";
    let assumed = written_of(proofs, &[], "proofs_facts.ll");
    assert!(
        assumed.contains("  call void @llvm.assume(i1 %"),
        "{assumed}"
    );
    let bare = written_of(proofs, &["--no-attributes"], "proofs_bare.ll");
    assert!(!bare.contains("@llvm.assume("), "{bare}");
}

#[test]
fn every_way_out_of_a_block_of_alloca_restores_the_stack() {
    let text = temporary("alloca_restored.ll");
    let path = text.display().to_string();
    let (status, written) = run(
        &["build"],
        &["--emit-ir", "-o", path.as_str()],
        "../tests/memory/alloca_restored_on_every_way_out_runs.lus",
    );
    assert_eq!(status, 0, "{written}");
    let ir = std::fs::read_to_string(&text).expect("the text is written");
    // The turn and the `break` each leave the loop's body: each sets the
    // stack pointer back, then jumps. The program runs either way, since
    // LLVM may drop cells nothing reads, so the text is what shows it.
    let lines: Vec<&str> = ir.lines().collect();
    let restored: Vec<&str> = lines
        .windows(2)
        .filter(|pair| pair[0].contains("call void @llvm.stackrestore.p0"))
        .map(|pair| pair[1])
        .collect();
    assert_eq!(restored.len(), 2, "{ir}");
    assert!(
        restored.iter().all(|next| next.starts_with("  br label")),
        "{ir}"
    );
}

#[test]
fn what_is_erased_is_no_code() {
    let text = temporary("erased.ll");
    let path = text.display().to_string();
    let (status, written) = run(
        &["build"],
        &["--emit-ir", "-o", path.as_str()],
        "../tests/computation/what_is_erased_is_no_code.lus",
    );
    assert_eq!(status, 0, "{written}");
    let ir = std::fs::read_to_string(&text).expect("the text is written");
    // `main` and `twice`, whose proof is no parameter; `nothing` gives no
    // byte and reaches no `external`, so it is no code.
    let defined: Vec<&str> = ir
        .lines()
        .filter(|line| line.starts_with("define"))
        .collect();
    assert_eq!(defined.len(), 2, "{ir}");
    assert!(defined[1].ends_with("(i64 %v0) nounwind {"), "{ir}");
}

#[test]
fn a_call_while_a_cell_lives_is_no_tail_call() {
    let text = temporary("cell_live.ll");
    let path = text.display().to_string();
    let (status, written) = run(
        &["build"],
        &["--emit-ir", "-o", path.as_str()],
        "../tests/memory/a_call_while_a_cell_lives_uses_the_stack.lus",
    );
    assert_eq!(status, 0, "{written}");
    let ir = std::fs::read_to_string(&text).expect("the text is written");
    // `deeper` calls itself with its own cell, which lives past the call:
    // a call. `past` calls itself after the block of its cell has ended:
    // a jump. A `musttail` of the first would free the cell its callee
    // reads.
    assert_eq!(ir.matches("musttail call").count(), 1, "{ir}");
}

#[test]
fn a_held_value_crosses_a_tail_call_in_the_callers_blocks() {
    let text = temporary("held_cycle.ll");
    let path = text.display().to_string();
    let (status, written) = run(
        &["build"],
        &["--emit-ir", "-o", path.as_str()],
        "../tests/termination/a_cycle_of_tail_calls_passes_held_values.lus",
    );
    assert_eq!(status, 0, "{written}");
    let ir = std::fs::read_to_string(&text).expect("the text is written");
    let tail_calls: Vec<&str> = ir
        .lines()
        .filter(|line| line.contains("musttail call"))
        .collect();
    assert_eq!(tail_calls.len(), 3, "{ir}");
    // Each that gives a held value passes on the block its own caller
    // gives the result in.
    for line in tail_calls
        .iter()
        .filter(|line| line.contains("tailcc void"))
    {
        assert!(line.contains("sret([40016 x i8]) align 8 %v0,"), "{line}");
    }
    // `walked` passes its own argument at its own place, which needs no
    // copy; `traded` and `traded_bound` pass their two in each other's
    // places, each copied first into a slot of its frame.
    let own = |line: &&&str| line.contains("byval([40016 x i8]) align 8 %v2)");
    assert_eq!(tail_calls.iter().filter(own).count(), 1, "{ir}");
    for traded in tail_calls
        .iter()
        .filter(|line| line.matches("byval").count() == 2)
    {
        assert!(
            !traded.contains("align 8 %v2,") && !traded.contains("align 8 %v3)"),
            "{traded}"
        );
    }
}

#[test]
fn a_held_field_is_made_in_its_place_with_no_copy() {
    let text = temporary("held_in_place.ll");
    let path = text.display().to_string();
    let (status, written) = run(
        &["build"],
        &["--emit-ir", "-o", path.as_str()],
        "../tests/computation/a_held_field_is_made_in_its_place.lus",
    );
    assert_eq!(status, 0, "{written}");
    let ir = std::fs::read_to_string(&text).expect("the text is written");
    // `pair`, `chosen` and `bound` give a `Pair` back: the first two make
    // each field in its place, by a construction, a call or the arms of
    // a match; `bound` copies the one value it bound into its two fields.
    let mut copies: Vec<usize> = ir
        .split("\ndefine ")
        .filter(|function| {
            function
                .lines()
                .next()
                .is_some_and(|head| head.contains("sret([80008 x i8])"))
        })
        .map(|function| function.matches("call void @llvm.memcpy").count())
        .collect();
    copies.sort_unstable();
    assert_eq!(copies, [0, 0, 2], "{ir}");
}

#[test]
fn a_parameter_given_back_in_place_is_not_copied() {
    let program = "../tests/computation/a_parameter_given_back_in_place.lus";
    let text = temporary("given_back_in_place.ll");
    let path = text.display().to_string();
    let (status, written) = run(&["build"], &["--emit-ir", "-o", path.as_str()], program);
    assert_eq!(status, 0, "{written}");
    let ir = std::fs::read_to_string(&text).expect("the text is written");
    // Each copy by its name, as `dump copies` heads it: `copy #3 told: ...`.
    let (status, dumped) = run(&["dump", "copies"], &[], program);
    assert_eq!(status, 0, "{dumped}");
    let copies = |name: &str| {
        let head = dumped
            .lines()
            .find(|line| line.starts_with("copy #") && line.contains(&format!(" {name}: ")))
            .unwrap_or_else(|| panic!("no copy of {name}:\n{dumped}"));
        let number = head["copy #".len()..].split(' ').next().unwrap_or_default();
        let defined = format!("@\"copy.{number}\"(");
        ir.split("\ndefine ")
            .find(|function| {
                function
                    .lines()
                    .next()
                    .is_some_and(|line| line.contains(&defined))
            })
            .unwrap_or_else(|| panic!("no function of {name}:\n{ir}"))
            .matches("call void @llvm.memcpy")
            .count()
    };
    // `told` and `named` give their parameter back in place, and `main`
    // makes the argument of `told` in its place: it copies only `first`,
    // the result of `told`, into the place `named` gives it back in. One
    // end of `either` gives a new value, so its parameter is copied into
    // the result at the other end, and the cells into the new value.
    assert_eq!(
        [copies("told"), copies("named"), copies("either")],
        [0, 0, 2],
        "{ir}"
    );
    let main = ir
        .split("\ndefine ")
        .find(|function| function.starts_with("i32 @\"main\""))
        .expect("main is defined");
    assert_eq!(main.matches("call void @llvm.memcpy").count(), 1, "{ir}");
}

#[test]
fn a_held_constant_is_its_address_in_read_only_data() {
    let text = temporary("held_constant.ll");
    let path = text.display().to_string();
    let (status, written) = run(
        &["build"],
        &["--emit-ir", "-o", path.as_str()],
        "../tests/constants/a_held_constant_is_its_address_in_read_only_data.lus",
    );
    assert_eq!(status, 0, "{written}");
    let ir = std::fs::read_to_string(&text).expect("the text is written");
    // The table is laid once, and each mention in `main` passes its
    // address with no copy and no store.
    let laid = ir
        .lines()
        .filter(|line| line.contains("private unnamed_addr constant [33808 x i8]"))
        .count();
    assert_eq!(laid, 1, "{ir}");
    let main = ir
        .split("\ndefine ")
        .find(|function| function.contains("@\"main\""))
        .expect("main is defined");
    assert!(
        !main.contains("memcpy") && !main.contains("store "),
        "{main}"
    );
}

#[test]
fn a_call_bound_and_then_matched_continues_in_place() {
    let text = temporary("bound_matched.ll");
    let path = text.display().to_string();
    let (status, written) = run(
        &["build"],
        &["--emit-ir", "-o", path.as_str()],
        "../tests/computation/a_call_bound_and_then_matched_runs.lus",
    );
    assert_eq!(status, 0, "{written}");
    let ir = std::fs::read_to_string(&text).expect("the text is written");
    // Past `main`, the one call left is `after`'s, whose other field is
    // read after the match: every other result matched is the callee's
    // body in place.
    let functions = ir.split("\ndefine internal").skip(1);
    let calls: usize = functions
        .map(|function| function.matches("call fastcc").count())
        .sum();
    assert_eq!(calls, 1, "{ir}");
}

#[test]
fn run_prints_what_the_program_prints_and_gives_its_status() {
    if luminus_target::Target::host().is_none() {
        return;
    }
    let (status, written) = run(&["run"], &[], "../examples/hello.lus");
    assert_eq!((status, written.as_str()), (0, "hello\nworld\n"));
}

#[test]
fn run_takes_no_other_target_and_no_output() {
    let other = match luminus_target::Target::host() {
        Some(luminus_target::Target::Arm64Apple) => "x86_64-linux",
        _ => "arm64-apple",
    };
    let program = "../examples/hello.lus";
    let (status, written) = run(&["run"], &["--target", other], program);
    assert_eq!(status, 2, "{written}");
    let (status, written) = run(&["run"], &["-o", "hello"], program);
    assert_eq!(status, 2, "{written}");
    let (status, written) = run(&["dump", "code"], &["--emit-ir"], program);
    assert_eq!(status, 2, "{written}");
}

#[test]
fn c_calls_each_symbol_of_the_root_module_by_its_name() {
    // The C file linked beside the program calls `twice` and its alias
    // `doubled` by their names: 20 * 2 + 1 * 2.
    let (status, written) = run_with_c("externals/a_symbol_of_the_root_module_is_called_from_c");
    assert_eq!(status, 42, "{written}");
}

#[test]
fn a_held_value_crosses_to_c() {
    // `swapped_in_c` takes and gives a struct of 5002 words, and C calls
    // `made` and `ends`, which give and take one: (10 + 11) is made in C
    // into 21 + 22 - 1.
    let (status, written) = run_with_c("externals/a_held_value_crosses_to_c");
    assert_eq!(status, 42, "{written}");
}

#[test]
fn a_held_value_is_read_from_a_device_and_written_to_one() {
    // `filled` writes `SCREEN` in C, the program reads it and writes it
    // back with its ends swapped, and `checked` gives 22 + 20 where every
    // cell is as C wrote it.
    let program = "externals/a_held_value_is_read_from_a_device_and_written_to_one";
    let (status, written) = run_with_c(program);
    assert_eq!(status, 42, "{written}");
    // Each leaf is one access at its width, the cells a loop of one: a
    // volatile load of the head, of a cell and of the tail, and a store
    // of each, and no copy of the device's bytes as a block.
    let text = temporary("device.ll");
    let path = text.display().to_string();
    let (status, written) = run(
        &["build"],
        &["--emit-ir", "-o", path.as_str()],
        &format!("../tests/{program}.lus"),
    );
    assert_eq!(status, 0, "{written}");
    let ir = std::fs::read_to_string(&text).expect("the text is written");
    let main = ir
        .split("\ndefine ")
        .find(|function| function.starts_with("i32 @\"main\""))
        .expect("main is defined");
    assert_eq!(main.matches("load volatile i64").count(), 3, "{main}");
    assert_eq!(main.matches("store volatile i64").count(), 3, "{main}");
    let copied = |line: &str| line.contains("llvm.memcpy") && line.contains("@\"SCREEN\"");
    assert!(!main.lines().any(copied), "{main}");
}

#[test]
fn a_variant_whose_members_share_bytes_crosses_to_c() {
    // `Either` crosses to `take` and `flipped`, its `u32` and its `f32`
    // in the same bytes beside its tag: 40, and 1.0 doubled in C.
    let program = "externals/a_variant_whose_members_share_bytes_crosses";
    let (status, written) = run_with_c(program);
    assert_eq!(status, 42, "{written}");
}

#[test]
fn a_value_of_no_tag_crosses_to_c_as_its_bytes() {
    // A union of a `u32` and a `u64` crosses to C and back, through a
    // function value and to entries C calls: 10 + 10 + 10 + 6 + 6.
    let program = "externals/a_value_of_no_tag_crosses_to_c_as_its_bytes";
    let (status, written) = run_with_c(program);
    assert_eq!(status, 42, "{written}");
}

#[test]
fn a_variant_of_the_niche_shape_crosses_through_function_values() {
    // `Option(Span)`, whose C union is that of a variant of no tag, given
    // by a function written in a body to the program and to C, and given
    // by C to one: 3 + 0 + 10 + 10 + 7 + 12.
    let program = "externals/a_function_written_in_a_body_gives_a_variant_of_the_niche_shape";
    let (status, written) = run_with_c(program);
    assert_eq!(status, 42, "{written}");
}

#[test]
fn a_variant_of_no_tag_whose_members_share_no_byte_crosses_through_function_values() {
    // `Maybe`, of no tag, whose C union is that of `Option(Span)`, in the
    // same places: 3 + 1 + 10 + 0 + 21 + 7.
    let program =
        "externals/a_variant_of_no_tag_whose_members_share_no_byte_crosses_through_function_values";
    let (status, written) = run_with_c(program);
    assert_eq!(status, 42, "{written}");
}

#[test]
fn variants_inside_a_record_cross_through_function_values() {
    // A record of an `Option(Span)` and a `Maybe(.Right)` in the same
    // places: 3 + 6 + 10 + 10 + 10 + 3.
    let program = "externals/variants_inside_a_record_cross_through_function_values";
    let (status, written) = run_with_c(program);
    assert_eq!(status, 42, "{written}");
}

#[test]
fn a_form_the_lowering_does_not_write_yet_is_lus9004() {
    // A table of read-only data holds code addresses, which its bytes
    // hold only with a relocation (row B.10 of the plan).
    let path = temporary("table_of_code.ll").display().to_string();
    let program = "constants/the_address_of_a_table_of_function_values.lus";
    let (status, written) = run(&["build"], &["--emit-ir", "-o", &path], program);
    assert_eq!(status, 1, "{written}");
    assert!(written.contains("error[LUS9004]"), "{written}");
}

#[test]
fn dump_copies_writes_main_with_only_what_runs() {
    // `puts(text = "hello");` runs, a call of a declared function whose
    // token and access are erased; its string is the address of its
    // bytes, a key computed.
    let (status, written) = run(&["dump", "copies"], &[], "../examples/hello.lus");
    assert_eq!(status, 0, "{written}");
    let expected = "copy #0 main: 0 slots, of which 0 binders, [] -> _
  puts#0(_, _, std.memory.text_address#1([104, 101, 108, 108, 111]), _, _, _);
  puts#0(_, _, std.memory.text_address#1([119, 111, 114, 108, 100]), _, _, _);
  _
";
    assert!(written.contains(expected), "{written}");
    assert!(!written.contains("unwritten"), "{written}");
    // How each declared function runs is handed beside the copies.
    assert!(
        written.contains("declared #0 puts: (Address) -> void, the row Puts\n"),
        "{written}"
    );
    let (status, written) = run(
        &["dump", "copies"],
        &["../examples/counter.lus"],
        "../examples/hello.lus",
    );
    assert_eq!(status, 2, "{written}");
}

#[test]
fn dump_copies_writes_a_value_opened_in_no_slot() {
    // `(to = wide) = convert(...)` opens the result of a call, which is
    // bound to a slot of its own and read by its field.
    let (status, written) = run(&["dump", "copies"], &[], "../examples/widths.lus");
    assert_eq!(status, 0, "{written}");
    assert!(!written.contains("unwritten"), "{written}");
    assert!(written.contains("$2 = $1.0;"), "{written}");
}

#[test]
fn dump_copies_assumes_what_a_proof_in_scope_says() {
    // A proof holds where it comes into scope, of the numbers it names
    // that run: a binder's bound at the entry, the facts of the fields
    // of a record opened, a loop's bound at its join, and a proof bound
    // in a sequence. A symbol's binders are given from outside, and
    // nothing is assumed of them.
    let (status, written) = run(
        &["dump", "copies"],
        &[],
        "computation/a_proof_in_scope_holds_where_it_runs.lus",
    );
    assert_eq!(status, 0, "{written}");
    let copy = |name: &str| {
        let start = written
            .find(&format!(" {name}: "))
            .unwrap_or_else(|| panic!("no copy {name}: {written}"));
        let rest = &written[start..];
        let end = rest[1..].find("\ncopy #").map_or(rest.len(), |at| at + 1);
        rest[..end].to_owned()
    };
    let below = copy("below");
    assert!(below.contains("\n  assume below ($0, $1);\n"), "{below}");
    let bucket = copy("bucket");
    for fact in [
        "assume power of two ($1.0);",
        "assume at least 1 ($1.0);",
        "assume at most 4096 ($1.0);",
    ] {
        assert!(bucket.contains(fact), "{bucket}");
    }
    let summed = copy("sum_below");
    assert!(
        summed.contains("{ { assume no more than ($3, $0); "),
        "{summed}"
    );
    assert!(summed.contains("; assume below ($3, $0); "), "{summed}");
    assert!(!copy("outside").contains("assume"), "{written}");
}

#[test]
fn dump_copies_walks_one_copy_for_each_instance() {
    // `keep` is called at `Bounded(a)` and at `Bounded(b)`: the instances
    // differ only in a variable of the program, so they are one copy.
    let (status, written) = run(
        &["dump", "copies"],
        &[],
        "constants/one_copy_for_each_instance.lus",
    );
    assert_eq!(status, 0, "{written}");
    let copies = written
        .lines()
        .filter(|line| line.starts_with("copy #") && line.contains(" keep:"))
        .count();
    assert_eq!(copies, 1, "{written}");
}

#[test]
fn dump_copies_lays_out_the_result_of_a_function_written_in_a_body() {
    // A function written in a body is a copy of its own, whose result is
    // laid out from the type it is called through: the field of a record
    // a key carries, and the order `binary_search` reads off its key.
    let (status, written) = run(
        &["dump", "copies"],
        &[],
        "constants/function_a_key_carries.lus",
    );
    assert_eq!(status, 0, "{written}");
    let word = layout(&written, "u64");
    assert!(
        written.contains(&format!(
            "function: 1 slots, of which 1 binders, [{word}] -> {word}\n"
        )),
        "{written}"
    );
    let (status, written) = run(&["dump", "copies"], &[], "../examples/binary_search.lus");
    assert_eq!(status, 0, "{written}");
    let functions: Vec<&str> = written
        .lines()
        .filter(|line| line.starts_with("copy #") && line.contains(" function:"))
        .collect();
    assert!(!functions.is_empty(), "{written}");
    for line in functions {
        assert!(!line.ends_with("-> _"), "a result with no layout: {line}");
    }
}

#[test]
fn dump_copies_says_which_arguments_of_a_declared_call_are_keys() {
    // `scaled` takes its key after its operand: the declared function
    // says its binder 1 is a key, and the call gives its value there.
    let (status, written) = run(
        &["dump", "copies"],
        &[],
        "constants/a_call_marks_its_keys.lus",
    );
    assert_eq!(status, 0, "{written}");
    assert!(written.contains("  $0 = scaled#2(3, 2);\n"), "{written}");
    let declared = written
        .lines()
        .find(|line| line.starts_with("declared #") && line.contains(" scaled: "))
        .unwrap_or_default();
    assert!(declared.contains(", keys 1, "), "{written}");
}

#[test]
fn dump_copies_writes_a_declared_function_at_two_types_as_two_instances() {
    // `measured` at `u64` and at `u8`: two instances, each with the
    // layout of its type, and each call names its own.
    let (status, written) = run(
        &["dump", "copies"],
        &[],
        "constants/a_declared_function_at_two_types.lus",
    );
    assert_eq!(status, 0, "{written}");
    let layout_of = |shape: &str| {
        written
            .lines()
            .find_map(|line| line.strip_suffix(&format!(": {shape}")))
            .and_then(|line| line.strip_prefix("layout "))
            .unwrap_or_default()
            .to_owned()
    };
    let instance_of = |layout: &str| {
        written
            .lines()
            .find(|line| {
                line.starts_with("declared #")
                    && line.contains(" measured: ")
                    && line.contains(&format!(", types 0: {layout}, "))
            })
            .and_then(|line| line.strip_prefix("declared "))
            .and_then(|line| line.split(' ').next())
            .unwrap_or_default()
            .to_owned()
    };
    let wide = instance_of(&layout_of("u64"));
    let narrow = instance_of(&layout_of("u8"));
    assert!(
        !wide.is_empty() && !narrow.is_empty() && wide != narrow,
        "{written}"
    );
    assert!(
        written.contains(&format!("  $0 = measured{wide}(_, 1);\n")),
        "{written}"
    );
    assert!(
        written.contains(&format!("  $1 = measured{narrow}(_, 2);\n")),
        "{written}"
    );
}

#[test]
fn dump_copies_writes_the_c_prototype_of_a_function_value() {
    // `kept` named as a value is called by the C prototype of its binder
    // and its result, and so is the call through `f` in `applied`.
    let (status, written) = run(
        &["dump", "copies"],
        &[],
        "constants/function_values_cross_as_c.lus",
    );
    assert_eq!(status, 0, "{written}");
    let u64 = "Number { bytes: 8, signed: false }";
    let by = format!("({u64}) -> {u64}");
    let kept = written
        .lines()
        .find(|line| line.starts_with("copy #") && line.contains(" kept: "))
        .unwrap_or_default();
    assert!(kept.ends_with(&format!(", as a value {by}")), "{written}");
    assert!(
        written.contains(&format!("  $0($1) as {by}\n")),
        "{written}"
    );
}

#[test]
fn a_build_walks_each_copy_once_from_every_root() {
    // `main` and the symbol `twice` both reach `kept`: one walk, one set
    // of copies, so `kept` is one copy, walked by `main`, the first root.
    let (status, written) = run(
        &["dump", "copies"],
        &[],
        "constants/roots_share_one_copy.lus",
    );
    assert_eq!(status, 0, "{written}");
    let copies: Vec<&str> = written
        .lines()
        .filter(|line| line.starts_with("copy #"))
        .collect();
    assert_eq!(copies.len(), 3, "{written}");
    for name in [" main:", " kept:", " twice:"] {
        let walked = copies.iter().filter(|line| line.contains(name)).count();
        assert_eq!(walked, 1, "{name} in {written}");
    }
}

#[test]
fn a_build_says_a_copy_that_stops_at_the_root_that_reached_it() {
    // Only the build walks the copy of `helper`, from the symbol `named`:
    // it is said at `named`, naming the root and the copy. A check that is
    // no build walks no copy of it.
    let program = "constants/root_reaches_a_copy_with_no_layout.lus";
    let (status, written) = run(&["dump", "copies"], &[], program);
    assert_eq!(status, 1, "{written}");
    assert!(
        written.contains("the copy of `helper` that the build reaches from `named`"),
        "{written}"
    );
    assert_eq!(written.matches("error[LUS6002]").count(), 1, "{written}");
    let (status, written) = check(&[], program);
    assert_eq!(status, 0, "{written}");
}

#[test]
fn dump_copies_writes_data_symbols_and_constants() {
    // A cell of static memory is a data symbol, its address `&counter`,
    // with the value it starts with; an array the checker computed is its
    // items, and a float literal the field of the call that gives it.
    let (status, written) = run(&["dump", "copies"], &[], "../examples/counter.lus");
    assert_eq!(status, 0, "{written}");
    assert!(
        calls(&written, "memory.read", "(_, &counter, "),
        "{written}"
    );
    let word = layout(&written, "u64");
    assert!(
        written.contains(&format!("data #0 counter: {word} = 0\n")),
        "{written}"
    );
    let (status, written) = run(&["dump", "copies"], &[], "../examples/table.lus");
    assert_eq!(status, 0, "{written}");
    assert!(
        calls(
            &written,
            "constant_address",
            "(_, [1, 2, 4, 8, 16, 32, 64, 128])"
        ),
        "{written}"
    );
    let (status, written) = run(&["dump", "copies"], &[], "../examples/floating.lus");
    assert_eq!(status, 0, "{written}");
    assert!(calls(&written, "= from_bits", "(.#1(), "), "{written}");
}

/// The number of the layout the dump writes as `shape`, as `#n`.
fn layout(written: &str, shape: &str) -> String {
    written
        .lines()
        .find_map(|line| {
            let rest = line.strip_prefix("layout ")?;
            let (number, written_shape) = rest.split_once(": ")?;
            (written_shape == shape).then(|| number.to_owned())
        })
        .unwrap_or_else(|| panic!("no layout {shape} in {written}"))
}

/// Whether the dump calls `callee`, at any of its instances, `#n`,
/// with arguments that start as `arguments` do.
fn calls(written: &str, callee: &str, arguments: &str) -> bool {
    written
        .match_indices(&format!("{callee}#"))
        .any(|(at, found)| {
            written[at + found.len()..]
                .trim_start_matches(|character: char| character.is_ascii_digit())
                .starts_with(arguments)
        })
}

#[test]
fn dump_copies_writes_every_form_of_binary_search() {
    // The loop is a join point its turns jump to, the order of `u64` a
    // function written in a body that the key carries, called as a copy
    // of its own, and the cases on what the search found take each arm.
    let (status, written) = run(&["dump", "copies"], &[], "../examples/binary_search.lus");
    assert_eq!(status, 0, "{written}");
    assert!(!written.contains("unwritten"), "{written}");
    // Each layout once, the array of nine `u64` by the index of `u64`,
    // and a slot of every copy laid out.
    let word = layout(&written, "u64");
    assert_eq!(written.matches(": u64\n").count(), 1, "{written}");
    for form in [
        "join #",
        "jump #",
        "copy #2 function:",
        "match $",
        "[0, 1, 2, 2, 4",
        &format!(": [{word}; 9]\n"),
    ] {
        assert!(written.contains(form), "{form} in {written}");
    }
    for line in written.lines().filter(|line| line.starts_with("copy #")) {
        let frame = &line[line.find('[').unwrap_or(0)..line.find(']').unwrap_or(0)];
        assert!(!frame.contains('_'), "a slot with no layout: {line}");
    }
}
