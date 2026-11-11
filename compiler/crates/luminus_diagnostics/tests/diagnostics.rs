//! The codes, a message and a round of fixes, through the public interface
//! of the crate.

use std::collections::HashSet;
use std::path::Path;

use luminus_diagnostics::{Code, Diagnostic, File, FixRound, Location, Message, Severity, Value};

/// The anchor GitHub gives a heading: small letters, the spaces as `-`,
/// and nothing that is not a letter, a digit, `-` or `_`.
fn anchor(heading: &str) -> String {
    heading
        .trim()
        .to_lowercase()
        .chars()
        .filter_map(|character| match character {
            ' ' => Some('-'),
            '-' | '_' => Some(character),
            other => other.is_alphanumeric().then_some(other),
        })
        .collect()
}

#[test]
fn every_rule_of_a_code_is_a_section_of_the_language() {
    let language = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../language");
    let mut sections = HashSet::new();
    for entry in std::fs::read_dir(language).unwrap() {
        let path = entry.unwrap().path();
        let file = path.file_name().unwrap().to_string_lossy().into_owned();
        sections.insert(file.clone());
        for line in std::fs::read_to_string(&path).unwrap().lines() {
            if let Some(heading) = line.strip_prefix('#') {
                let heading = heading.trim_start_matches('#');
                sections.insert(format!("{file}#{}", anchor(heading)));
            }
        }
    }
    let mut numbers = Vec::new();
    for code in Code::all() {
        assert!(!code.rules().is_empty(), "{code} names no rule");
        for rule in code.rules() {
            assert!(sections.contains(*rule), "{code}: no section {rule}");
        }
        assert_eq!(code.to_string().parse(), Ok(code));
        assert_eq!(Code::from_number(code.number()), Some(code));
        numbers.push(code.number());
    }
    assert!(numbers.is_sorted_by(|one, next| one < next));
    assert_eq!(Code::DefaultNoCallCanFind.severity(), Severity::Warning);
    assert!("LUS0006".parse::<Code>().is_err());
    assert!("lus0001".parse::<Code>().is_err());
}

#[test]
fn a_message_fills_its_holes_and_keeps_its_braces() {
    let message = Message::new("found {found}, expected {expected}: write `{ e }` or `{}`")
        .with("found", Value::Text("`;`".to_owned()))
        .with(
            "expected",
            Value::List(vec![Value::Text("`)`".to_owned()), Value::Count(2)]),
        );
    let mut written = String::new();
    message.write(&mut written);
    assert_eq!(written, "found `;`, expected `)`, 2: write `{ e }` or `{}`");
}

fn fix(edits: &[(u32, u32, &str)]) -> Diagnostic<Location> {
    let file = File::from_index(0);
    let at = |start, end| Location { file, start, end };
    let mut diagnostic = Diagnostic::new(Code::SyntaxError, at(0, 1), Message::new(""));
    for &(start, end, replacement) in edits {
        diagnostic = diagnostic.with_edit(at(start, end), replacement);
    }
    diagnostic
}

#[test]
fn a_round_takes_each_fix_whole_or_not_at_all() {
    let file = File::from_index(0);
    let text = "x = (a + b);";
    let diagnostics = [
        fix(&[(4, 5, "{ "), (10, 11, " }")]),
        // Its second edit shares a byte with one taken, so its first is
        // not applied either.
        fix(&[(0, 1, "y"), (9, 11, "c")]),
        // The same edits again are the same fix.
        fix(&[(10, 11, " }"), (4, 5, "{ ")]),
        // An insertion where a replacement starts stands before it, and a
        // second one at the same offset has no place.
        fix(&[(4, 4, "1 + ")]),
        fix(&[(4, 4, "2 + ")]),
        fix(&[]),
    ];
    let round = FixRound::choose(&diagnostics);
    let fixed: Vec<bool> = (0..diagnostics.len())
        .map(|index| round.fixes(index))
        .collect();
    assert_eq!(fixed, [true, false, true, true, false, false]);
    assert_eq!(round.files().collect::<Vec<_>>(), [file]);
    assert_eq!(round.apply(file, text), "x = 1 + { a + b };");
    // `x`, `(`, `a`, `)` and `;` after the round.
    let moved: Vec<u32> = [0, 4, 5, 10, 11]
        .map(|offset| round.moved(file, offset))
        .into();
    assert_eq!(moved, [0, 8, 10, 15, 17]);
}
