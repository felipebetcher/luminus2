//! The map from `language/` to the programs of `tests/`, derived at each
//! run and stored nowhere (`tests/CLAUDE.md`, The map).
//!
//! A **rule** is a section of a file of `language/`, or a paragraph or an
//! item of a list that opens with a bold lead-in ending in a period; the
//! text of a section before its first lead-in is a rule of its own, and so
//! is the text of a file before its first section, under its title
//! (`language/README.md`).
//! It is named as anchors are written, `syntax.md#match/refinement`. A
//! program names the rules it is for by `//~ RULE syntax.md#match/refinement`:
//! on a line of a top-level statement, that statement; on a line outside
//! every statement, the whole file. Such a mark is accepting where the
//! statement, or the file, holds no mark of an error: the net of programs
//! holds that the marks are what the compiler says.
//!
//! What this test holds:
//!
//! - every mark `RULE` names a rule that exists;
//! - every rule of a file that says what is accepted, all but `README.md`
//!   and `errors.md`, which say what a run is and what it reports, has an
//!   accepting program, or a `lus` block of its own that checks;
//! - every `lus` block of `language/` checks as the file it says it is,
//!   each line whose comment says `error:` refused with the code named
//!   there (`language/README.md`);
//! - every code of the table is expected by some program or block, but the
//!   codes of phases 7 and 9, which say nothing about the program
//!   (`language/errors.md`);
//! - every section the table cites for a code names the code;
//! - every code a section of a file of what is accepted names, of phases
//!   0 to 6, is reported by some program with that section as its rule, or
//!   the whole file of it.
//!
//! What it cannot hold: whether a program shows a rule in more than its
//! simplest shape, whether two rules meet in a program, and whether a
//! sentence of a rule that names no code is refused where it should be.
//! Those are read, in a round.
//!
//! Cost: the text of `language/` and of the programs, read once, O(their
//! bytes); and one check of each program and each block, on every thread,
//! for the codes they report.

mod runner;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};

use luminus_cli::{available_threads, in_parallel};
use luminus_diagnostics::Code;
use luminus_structures::Map;
use runner::{Checked, Program, caught, on_large_stack, programs, real};

/// The folder of the language.
fn folder_of_language() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../language")
}

/// The files of the language whose rules say what a run is and what it
/// reports, not what is accepted: a program shows them by its marks.
const ABOUT_RUNS: [&str; 2] = ["README.md", "errors.md"];

/// The heading of a section that cites sources and states no rule.
const REFERENCES: &str = "references";

/// A rule of `language/`: its anchor, the section it stands in, and the
/// codes its text names.
struct Rule {
    anchor: String,
    file: String,
}

/// A section: its anchor, `file.md#section`, or the file itself for the
/// text before its first section, and the codes its text names.
struct Section {
    anchor: String,
    codes: BTreeSet<Code>,
}

/// A `lus` block of `language/`: where it stands and its text.
struct Block {
    file: String,
    line: usize,
    rule: String,
    text: String,
}

/// What the text of `language/` holds.
#[derive(Default)]
struct Language {
    rules: Vec<Rule>,
    sections: Vec<Section>,
    blocks: Vec<Block>,
}

/// An anchor as it is written: the words in lower case, each space a `-`,
/// and every character but a letter, a digit, `_` and `-` left out.
fn anchor_of(words: &str) -> String {
    words
        .trim()
        .chars()
        .filter_map(|character| match character {
            ' ' => Some('-'),
            'a'..='z' | '0'..='9' | '_' | '-' => Some(character),
            'A'..='Z' => Some(character.to_ascii_lowercase()),
            _ => None,
        })
        .collect()
}

/// The words of a bold lead-in that opens a line, or of an item of a
/// list: `**Refinement.**` gives `Refinement`.
fn lead_in(line: &str) -> Option<&str> {
    let line = line.strip_prefix("- ").unwrap_or(line);
    let rest = line.strip_prefix("**")?;
    let end = rest.find("**")?;
    rest[..end].strip_suffix('.')
}

/// The codes a text names, `LUS2001`.
fn codes_in(text: &str) -> impl Iterator<Item = Code> + '_ {
    text.match_indices("LUS")
        .filter_map(|(at, _)| text.get(at..at + 7))
        .filter_map(|code| code.parse().ok())
}

impl Language {
    fn read() -> Self {
        let mut language = Self::default();
        let mut files: Vec<PathBuf> = std::fs::read_dir(folder_of_language())
            .expect("language/ is read")
            .flatten()
            .map(|entry| entry.path())
            .filter(|path| path.extension().is_some_and(|extension| extension == "md"))
            .collect();
        files.sort();
        for path in files {
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            let text = std::fs::read_to_string(&path).expect("a file of language/ is read");
            language.read_file(&name, &text);
        }
        language
    }

    /// The rules, sections and blocks of one file, in one pass over its
    /// lines.
    fn read_file(&mut self, file: &str, text: &str) {
        let mut section = file.to_owned();
        let mut references = false;
        // The rule in work, and whether it has said anything yet.
        let mut rule = file.to_owned();
        let mut said = false;
        let mut codes = BTreeSet::new();
        let mut fence: Option<(usize, bool, String)> = None;
        for (index, line) in text.lines().enumerate() {
            if let Some((start, lus, mut body)) = fence.take() {
                if line.trim_start().starts_with("```") {
                    if lus {
                        self.blocks.push(Block {
                            file: file.to_owned(),
                            line: start + 1,
                            rule: rule.clone(),
                            text: body,
                        });
                    }
                } else {
                    body.push_str(line);
                    body.push('\n');
                    fence = Some((start, lus, body));
                }
                continue;
            }
            if let Some(info) = line.trim_start().strip_prefix("```") {
                fence = Some((index, info.trim() == "lus", String::new()));
                said = true;
                continue;
            }
            let heading = line
                .strip_prefix("##")
                .map(|heading| heading.trim_start_matches('#'));
            let next = match (heading, lead_in(line)) {
                (Some(heading), _) => {
                    let words = anchor_of(heading);
                    let anchor = format!("{file}#{words}");
                    let codes = std::mem::take(&mut codes);
                    self.sections.push(Section {
                        anchor: std::mem::replace(&mut section, anchor.clone()),
                        codes,
                    });
                    Some((anchor, words == REFERENCES))
                }
                (None, Some(words)) => {
                    Some((format!("{section}/{}", anchor_of(words)), references))
                }
                (None, None) => None,
            };
            if let Some((anchor, under_references)) = next {
                if said && !references {
                    self.rules.push(Rule {
                        anchor: std::mem::replace(&mut rule, anchor),
                        file: file.to_owned(),
                    });
                } else {
                    rule = anchor;
                }
                references = under_references;
                said = heading.is_none();
                if heading.is_some() {
                    continue;
                }
            }
            // The title names the text before the first section.
            if let Some(title) = line.strip_prefix("# ") {
                section = format!("{file}#{}", anchor_of(title));
                rule.clone_from(&section);
                continue;
            }
            if !line.trim().is_empty() {
                said = true;
            }
            codes.extend(codes_in(line));
        }
        if said && !references {
            self.rules.push(Rule {
                anchor: rule,
                file: file.to_owned(),
            });
        }
        self.sections.push(Section {
            anchor: section,
            codes,
        });
    }

    fn rule(&self, anchor: &str) -> Option<&Rule> {
        self.rules.iter().find(|rule| rule.anchor == anchor)
    }

    fn section(&self, anchor: &str) -> Option<&Section> {
        self.sections
            .iter()
            .find(|section| section.anchor == anchor)
    }
}

/// Whether a code says something about the program: not one of phase 7,
/// a defect of the compiler, or of phase 9 (`language/errors.md`).
fn of_the_program(code: Code) -> bool {
    !matches!(code.number() / 1000, 7 | 9)
}

/// A mark `RULE` of a program: the file, the line, the rule it names, and
/// whether the statement or the file it stands for holds no error.
struct Named {
    file: PathBuf,
    line: usize,
    rule: String,
    accepting: bool,
}

/// What the programs of `tests/` say by their marks, read from their text.
#[derive(Default)]
struct Marks {
    named: Vec<Named>,
    expected: BTreeSet<Code>,
}

/// The mark `RULE` of a line, where it has one.
fn rules_marked(line: &str) -> impl Iterator<Item = &str> {
    line.split("//~")
        .skip(1)
        .filter_map(|mark| mark.trim().strip_prefix("RULE "))
        .map(str::trim)
}

impl Marks {
    fn read() -> Result<Self, String> {
        let mut marks = Self::default();
        for (name, path) in programs(&[], &[]) {
            let program = Program::new(&name, &path)?;
            for file in &program.files {
                let text = runner::read_text(file)?;
                marks.read_file(file, &text)?;
            }
        }
        Ok(marks)
    }

    fn read_file(&mut self, file: &Path, text: &str) -> Result<(), String> {
        let errors: BTreeSet<usize> = runner::marks(&real(file), text)
            .map_err(|how| format!("{}:\n{how}", file.display()))?
            .into_iter()
            .inspect(|mark| {
                self.expected.insert(mark.at.2);
            })
            .filter(|mark| mark.at.2.severity() == luminus_diagnostics::Severity::Error)
            .map(|mark| mark.at.1 as usize)
            .collect();
        let named: Vec<(usize, &str)> = text
            .lines()
            .enumerate()
            .flat_map(|(index, line)| rules_marked(line).map(move |rule| (index + 1, rule)))
            .collect();
        if named.is_empty() {
            return Ok(());
        }
        let spans = statement_lines(text);
        let lines = text.lines().count();
        for (line, rule) in named {
            let (first, last) = spans
                .iter()
                .copied()
                .find(|(first, last)| *first <= line && line <= *last)
                .unwrap_or((1, lines));
            self.named.push(Named {
                file: file.to_owned(),
                line,
                rule: rule.to_owned(),
                accepting: errors.range(first..=last).next().is_none(),
            });
        }
        Ok(())
    }
}

/// The first and the last line of each top-level statement of a file,
/// from 1.
fn statement_lines(text: &str) -> Vec<(usize, usize)> {
    let Ok(tree) = luminus_syntax::parse(text.to_owned()) else {
        return Vec::new();
    };
    let line_of = |offset: u32| text[..offset as usize].matches('\n').count() + 1;
    tree.statements()
        .map(|statement| {
            let bytes = statement.node_bytes(statement.root());
            (line_of(bytes.start), line_of(bytes.end.max(bytes.start)))
        })
        .collect()
}

/// Every rule a mark names exists.
#[test]
fn marks_name_rules() {
    let language = Language::read();
    let marks = Marks::read().unwrap_or_else(|how| panic!("{how}"));
    let mut how = String::new();
    for named in &marks.named {
        if language.rule(&named.rule).is_none() {
            writeln!(
                how,
                "  {}, line {}: `RULE {}` names no rule of language/",
                named.file.display(),
                named.line,
                named.rule
            )
            .unwrap();
        }
    }
    assert!(how.is_empty(), "\n{how}");
}

/// The rules of what is accepted known to have no accepting program and
/// owed one, each with why (`tests/CLAUDE.md`, The map): `rules_have_programs`
/// passes where exactly these have none, and fails where one gains a
/// program, to be taken off. A line goes in the commit that writes its
/// program, and the list when it is empty.
const RULES_OWED: [(&str, &str); 5] = [
    (
        "compilation.md#compilation",
        "the backend: only a program that runs shows it, and the compiler builds none yet",
    ),
    (
        "compilation.md#values",
        "the backend, as `compilation.md#compilation`",
    ),
    (
        "compilation.md#symbols",
        "the backend, as `compilation.md#compilation`",
    ),
    (
        "compilation.md#atomics",
        "the backend, as `compilation.md#compilation`",
    ),
    (
        "syntax.md#where-paths-meet/what-waits",
        "no program meets a decision that waits where paths meet: those it presses are read there with their unknown fixed",
    ),
];

/// Every rule of what is accepted has an accepting program, but those
/// `RULES_OWED` lists, which have none.
#[test]
fn rules_have_programs() {
    let language = Language::read();
    let marks = Marks::read().unwrap_or_else(|how| panic!("{how}"));
    let accepted: BTreeSet<&str> = marks
        .named
        .iter()
        .filter(|named| named.accepting)
        .map(|named| named.rule.as_str())
        .collect();
    let blocks: BTreeSet<&str> = language
        .blocks
        .iter()
        .filter(|block| expected_errors(&block.text).is_empty())
        .map(|block| block.rule.as_str())
        .collect();
    let mut missing = Vec::new();
    for rule in &language.rules {
        if ABOUT_RUNS.contains(&rule.file.as_str()) {
            continue;
        }
        if !accepted.contains(rule.anchor.as_str()) && !blocks.contains(rule.anchor.as_str()) {
            missing.push(rule.anchor.as_str());
        }
    }
    let mut how = String::new();
    for rule in &missing {
        if !RULES_OWED.iter().any(|(owed, _)| owed == rule) {
            writeln!(how, "  {rule}: no accepting program (`//~ RULE`)").unwrap();
        }
    }
    for (owed, _) in RULES_OWED {
        if !missing.contains(&owed) {
            writeln!(
                how,
                "  {owed}: `RULES_OWED` lists it, and it has a program or is no rule: take it off the list"
            )
            .unwrap();
        }
    }
    assert!(how.is_empty(), "\n{how}");
}

/// Every section the table cites for a code names it, and every code of
/// the program is expected by some program.
#[test]
fn codes_are_stated_and_expected() {
    let language = Language::read();
    let marks = Marks::read().unwrap_or_else(|how| panic!("{how}"));
    let mut expected = marks.expected.clone();
    for block in &language.blocks {
        expected.extend(
            expected_errors(&block.text)
                .into_iter()
                .map(|(_, code)| code),
        );
    }
    let mut how = String::new();
    for code in Code::all() {
        for &cited in code.rules() {
            let names = match cited.split_once('#') {
                Some(_) => language
                    .section(cited)
                    .map(|section| section.codes.contains(&code)),
                None => {
                    let in_file = language
                        .sections
                        .iter()
                        .filter(|section| section.anchor.split('#').next() == Some(cited))
                        .collect::<Vec<_>>();
                    (!in_file.is_empty())
                        .then(|| in_file.iter().any(|section| section.codes.contains(&code)))
                }
            };
            match names {
                None => writeln!(how, "  {code} cites `{cited}`, which is no section").unwrap(),
                Some(false) => {
                    writeln!(how, "  {code} cites `{cited}`, which does not name it").unwrap()
                }
                Some(true) => {}
            }
        }
        if of_the_program(code) && !expected.contains(&code) {
            writeln!(how, "  {code} ({}) is expected by no program", code.title()).unwrap();
        }
    }
    assert!(how.is_empty(), "\n{how}");
}

/// The codes a `lus` block expects: each line whose comment says
/// `error:`, with the codes named there.
fn expected_errors(text: &str) -> Vec<(usize, Code)> {
    text.lines()
        .enumerate()
        .filter_map(|(index, line)| {
            let comment = &line[line.find("//")?..];
            comment
                .contains("error:")
                .then(|| codes_in(comment).map(move |code| (index + 1, code)))
        })
        .flatten()
        .collect()
}

/// A diagnostic as the map reads it: the file and the line it is marked
/// at, its code, and the sections it names.
type Reported = (PathBuf, u32, Code, Vec<&'static str>);

/// Checks a program once, on a stack a walk needs, and gives the line and
/// the code of each diagnostic, with the sections it names; or how it
/// broke.
fn reported(program: &Program) -> Result<Vec<Reported>, String> {
    on_large_stack(|| {
        caught(|| {
            let checked = Checked::once(program, &Map::default())?;
            Ok(checked
                .report
                .diagnostics()
                .iter()
                .map(|diagnostic| {
                    let (file, line, code) = checked.expected(diagnostic);
                    (file, line, code, diagnostic.rules().to_vec())
                })
                .collect())
        })
        .unwrap_or_else(|message| Err(format!("the compiler panicked: {message}")))
    })
}

/// Every `lus` block of `language/` checks as the file it says it is.
#[test]
fn blocks_check() {
    let language = Language::read();
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("language");
    std::fs::create_dir_all(&folder).expect("the folder of the blocks is made");
    let mut programs = Vec::new();
    for block in &language.blocks {
        let path = folder.join(format!(
            "{}-{}.lus",
            block.file.trim_end_matches(".md"),
            block.line
        ));
        std::fs::write(&path, &block.text).expect("a block is written");
        let name = format!("{}:{}", block.file, block.line);
        programs.push((name, path, expected_errors(&block.text)));
    }
    let outcomes = in_parallel(&programs, available_threads(), |(name, path, _)| {
        Program::new(name, path).and_then(|program| reported(&program))
    });
    let mut how = String::new();
    for ((name, _, expected), outcome) in programs.iter().zip(outcomes) {
        match outcome {
            Err(broke) => writeln!(how, "  {name}: {broke}").unwrap(),
            Ok(reported) => {
                let said: BTreeSet<(usize, Code)> = reported
                    .iter()
                    .map(|(_, line, code, _)| (*line as usize, *code))
                    .collect();
                let asked: BTreeSet<(usize, Code)> = expected.iter().copied().collect();
                for (line, code) in said.difference(&asked) {
                    writeln!(
                        how,
                        "  {name}, line {line} of the block: {code} is reported"
                    )
                    .unwrap();
                }
                for (line, code) in asked.difference(&said) {
                    writeln!(
                        how,
                        "  {name}, line {line} of the block: {code} is not reported"
                    )
                    .unwrap();
                }
            }
        }
    }
    assert!(how.is_empty(), "\n{how}");
}

/// Every code a section names is reported by some program with that
/// section, or its whole file, as its rule.
#[test]
fn sections_have_refusals() {
    let language = Language::read();
    // The files of the library and the examples are written for no rule,
    // and a program kept out is left out here as in every run.
    let mut all = programs(&[], &[]);
    all.retain(|(name, _)| !runner::beside(name) && !runner::kept_out(name, &[]));
    let outcomes = in_parallel(&all, available_threads(), |(name, path)| {
        Program::new(name, path).and_then(|program| reported(&program))
    });
    let mut found: BTreeMap<Code, BTreeSet<&'static str>> = BTreeMap::new();
    for outcome in outcomes.into_iter().flatten() {
        for (_, _, code, rules) in outcome {
            found.entry(code).or_default().extend(rules);
        }
    }
    let mut missing = Vec::new();
    for section in &language.sections {
        let file = section.anchor.split('#').next().unwrap_or_default();
        // A file about runs names codes as what a run says of a program.
        if ABOUT_RUNS.contains(&file) {
            continue;
        }
        for &code in &section.codes {
            if !of_the_program(code) {
                continue;
            }
            let reported = found.get(&code).is_some_and(|rules| {
                rules.contains(section.anchor.as_str()) || rules.contains(file)
            });
            if !reported {
                missing.push(format!("{} {code}", section.anchor));
            }
        }
    }
    assert!(
        missing.is_empty(),
        "\n{} codes a section names are reported by no program for that section:\n  {}\n",
        missing.len(),
        missing.join("\n  ")
    );
}
