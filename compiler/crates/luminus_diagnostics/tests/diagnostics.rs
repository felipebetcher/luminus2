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

/// Every section of `language/`: each file, and each heading of it as
/// `file.md#anchor`.
fn sections() -> HashSet<String> {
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
    sections
}

/// Each string of a source of the compiler written `"file.md#anchor"`, as
/// the section a LUS9004 names (`luminus_elaborator`, `not_built`), with
/// the file it stands in.
fn sections_named() -> Vec<(String, String)> {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut found = Vec::new();
    let mut work: Vec<_> = std::fs::read_dir(crates)
        .unwrap()
        .map(|entry| entry.unwrap().path().join("src"))
        .collect();
    while let Some(path) = work.pop() {
        if path.is_dir() {
            work.extend(
                std::fs::read_dir(&path)
                    .unwrap()
                    .map(|entry| entry.unwrap().path()),
            );
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            let text = std::fs::read_to_string(&path).unwrap();
            for piece in text.split('"').skip(1).step_by(2) {
                let named = piece.split_once(".md#").is_some_and(|(file, anchor)| {
                    !file.is_empty()
                        && file.chars().all(|c| c.is_ascii_lowercase() || c == '_')
                        && anchor
                            .chars()
                            .all(|c| c.is_ascii_alphanumeric() || c == '-')
                });
                if named {
                    found.push((path.display().to_string(), piece.to_owned()));
                }
            }
        }
    }
    found
}

#[test]
fn every_section_a_source_names_is_a_section_of_the_language() {
    let sections = sections();
    let named = sections_named();
    assert!(
        named
            .iter()
            .any(|(_, section)| section == "syntax.md#grammar")
    );
    for (file, section) in named {
        assert!(sections.contains(&section), "{file}: no section {section}");
    }
}

#[test]
fn every_rule_of_a_code_is_a_section_of_the_language() {
    let sections = sections();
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

/// Each code the prose of `language/` writes, `LUS2001`, with where it
/// stands: the file and line, and the file with each heading above it,
/// as `file.md#anchor`. A code in a code span or a fenced block is an
/// example of what is written, and is not read. A span ends with its
/// paragraph.
fn codes_written() -> Vec<(String, String, HashSet<String>)> {
    let language = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../language");
    let mut found = Vec::new();
    for entry in std::fs::read_dir(language).unwrap() {
        let path = entry.unwrap().path();
        let file = path.file_name().unwrap().to_string_lossy().into_owned();
        let mut headings: Vec<(usize, String)> = Vec::new();
        let (mut fenced, mut in_span) = (false, false);
        for (index, line) in std::fs::read_to_string(&path).unwrap().lines().enumerate() {
            if line.starts_with("```") {
                fenced = !fenced;
                continue;
            }
            if line.trim().is_empty() {
                in_span = false;
            }
            if fenced {
                continue;
            }
            if let Some(heading) = line.strip_prefix('#') {
                let level = 1 + heading.len() - heading.trim_start_matches('#').len();
                headings.retain(|(above, _)| *above < level);
                headings.push((level, anchor(heading.trim_start_matches('#'))));
                continue;
            }
            for (piece_index, piece) in line.split('`').enumerate() {
                if piece_index > 0 {
                    in_span = !in_span;
                }
                if in_span {
                    continue;
                }
                for (at, _) in piece.match_indices("LUS") {
                    let digits = piece[at + 3..]
                        .bytes()
                        .take_while(u8::is_ascii_digit)
                        .count();
                    if digits == 4 {
                        let mut stands_in: HashSet<String> = headings
                            .iter()
                            .map(|(_, heading)| format!("{file}#{heading}"))
                            .collect();
                        stands_in.insert(file.clone());
                        found.push((
                            piece[at..at + 7].to_owned(),
                            format!("{file}:{}", index + 1),
                            stands_in,
                        ));
                    }
                }
            }
        }
    }
    found
}

/// A code has one meaning: wherever the text writes it, a section its row
/// names stands around it, so a second error given the same number shows
/// in the row that has to take its section.
#[test]
fn every_code_the_text_writes_is_a_row_whose_rule_stands_there() {
    let written = codes_written();
    assert!(written.iter().any(|(code, _, _)| code == "LUS2001"));
    let mut wrong = Vec::new();
    for (text, place, stands_in) in written {
        match text.parse::<Code>() {
            Err(_) => wrong.push(format!("{place}: {text} is no row of code.rs")),
            Ok(code) => {
                if !code.rules().iter().any(|rule| stands_in.contains(*rule)) {
                    wrong.push(format!(
                        "{place}: {text} ({}) stands in none of its sections {:?}",
                        code.title(),
                        code.rules()
                    ));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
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
