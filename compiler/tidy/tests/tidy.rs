//! The tidy over the compiler's code, as a test: every refusal, each with
//! the rule it is of, whose module says what it keeps and why.

use std::path::Path;

#[test]
fn the_code_keeps_its_conventions() {
    let compiler = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let (refusals, _) = luminus_tidy::check(&compiler);
    let listed: Vec<String> = refusals
        .iter()
        .map(|refusal| format!("{}: {}", refusal.rule, refusal.found))
        .collect();
    assert!(
        listed.is_empty(),
        "the tidy refuses ({}), each by the rule whose module in `tidy/src` says why:\n{}",
        listed.len(),
        listed.join("\n")
    );
}
