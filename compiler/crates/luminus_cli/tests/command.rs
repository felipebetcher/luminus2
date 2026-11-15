//! The command line: a budget of the run is set by `--budget NAME=N`
//! (`language/errors.md`, Limits), and a wrong one is a wrong use; `dump
//! core` writes each definition as the core holds it (Terms).

use std::path::Path;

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
