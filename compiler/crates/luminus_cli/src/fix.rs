//! `luminus check --fix`: the fixes of a run applied in rounds
//! (`language/errors.md`, Fixes).
//!
//! A round takes the fixes of the last check that it can apply together
//! (`luminus_diagnostics`, `FixRound`), in the files a path of the run
//! names (`Sources::written_at`), and the run is checked again over the
//! texts it made. What that check says is held against the check before
//! the round, each diagnostic before at the place the round moved it to,
//! by its file, its offset and its code (`judged`): a diagnostic the
//! round left is said again, one it fixed is not, and anything else is
//! new. A round that brings an error with no edit is taken back, and the
//! fixes stop; so do they where a fix leaves its diagnostic where it was,
//! since taking it again would leave it again, and where no fix is left.
//! The texts are held in memory, and the caller writes them once the
//! rounds end, so a round taken back writes nothing.
//!
//! It is the loop of `cargo fix` and of ruff's `lint_fix`, which run the
//! check again after each round and stop where nothing is applied. Where
//! those take back a round that leaves the program not compiling, or not
//! parsing, at all, the rule here is finer: a round is taken back for an
//! error it brought, held against the errors before it, so a program that
//! had errors is fixed as far as its fixes go. As in ruff, which stops at
//! 100 rounds and says so, the rounds have a bound, a budget of the run:
//! a valid compiler ends sooner, since each fix removes its diagnostic,
//! and the bound stops one whose fixes bring each other back without end.
//!
//! The check of a round is the caller's, so `luminus check --fix` and the
//! net of the tests that holds each fix run one loop. The command checks
//! each round over a base of its first check (`Base`), which takes every
//! module whose text and whose paths are the same, and over the records
//! of the run where it keeps any, which take each block of a changed
//! module whose reads are the same: a round costs what it changed and
//! what reads it.
//!
//! Time: for each round, the check, the choice of the fixes (`FixRound`)
//! and O(d) expected to hold `d` diagnostics against those before. Space:
//! the texts changed, and two checks.

use std::path::{Path, PathBuf};

use luminus_diagnostics::{Diagnostic, FixRound, Location, Severity, Sources as _};
use luminus_structures::{Map, Set};

use crate::{Report, Sources};

/// A check of the files of a run.
pub struct Checked {
    pub sources: Sources,
    pub report: Report,
}

/// Why the rounds ended.
pub enum Ended {
    /// The last check has no fix a round can take.
    Done,
    /// The last round brought these errors, with no edit, and was taken
    /// back: they are of the check after it, which is not kept.
    TakenBack(Vec<String>),
    /// A fix of the last round left its diagnostic where it was, as the
    /// last check says it, by its index there.
    Unheld(Vec<usize>),
    /// The rounds reached their budget.
    Budget,
}

/// What the rounds made.
pub struct Fixed {
    /// The text of each file a round changed, by where the file system
    /// holds it.
    pub texts: Map<PathBuf, String>,
    /// The check of those texts.
    pub last: Checked,
    /// The rounds kept, and the diagnostics they fixed.
    pub rounds: u32,
    pub fixed: usize,
    pub ended: Ended,
}

/// What a round did, as the check after it says.
pub struct Judged {
    /// The diagnostics after the round, by their index there, that are
    /// the ones it fixed, where those stood once it was applied.
    pub left: Vec<usize>,
    /// The errors after the round, by their index there, that it brought
    /// and that have no edit.
    pub brought: Vec<usize>,
}

/// One round over a check: the texts it made, added to `texts`, which
/// the rounds before changed, the check of them, the diagnostics it
/// fixed, and what it did. None where the check has no fix a round can
/// take.
pub struct Round {
    pub texts: Map<PathBuf, String>,
    pub after: Checked,
    pub fixed: usize,
    pub judged: Judged,
}

/// Applies the fixes of `first` in rounds, each checked by `check` over
/// the texts changed so far, at most `rounds` rounds.
///
/// # Errors
///
/// Where `check` fails.
pub fn fix<E>(
    first: Checked,
    rounds: u32,
    mut check: impl FnMut(&Map<PathBuf, String>) -> Result<Checked, E>,
) -> Result<Fixed, E> {
    let mut fixed = Fixed {
        texts: Map::default(),
        last: first,
        rounds: 0,
        fixed: 0,
        ended: Ended::Budget,
    };
    while fixed.rounds < rounds {
        let Checked { sources, report } = &fixed.last;
        let Some(round) = round(sources, report, &fixed.texts, &mut check)? else {
            fixed.ended = Ended::Done;
            return Ok(fixed);
        };
        if !round.judged.brought.is_empty() {
            let diagnostics = round.after.report.diagnostics();
            let brought = round
                .judged
                .brought
                .iter()
                .map(|index| written(&round.after.sources, &diagnostics[*index]))
                .collect();
            fixed.ended = Ended::TakenBack(brought);
            return Ok(fixed);
        }
        fixed.fixed += round.fixed;
        fixed.rounds += 1;
        fixed.texts = round.texts;
        fixed.last = round.after;
        if !round.judged.left.is_empty() {
            fixed.ended = Ended::Unheld(round.judged.left);
            return Ok(fixed);
        }
    }
    Ok(fixed)
}

/// One round of the fixes of a check of `sources`, whose report is
/// `report`, over the `texts` the rounds before changed.
///
/// # Errors
///
/// Where `check` fails.
pub fn round<E>(
    sources: &Sources,
    report: &Report,
    texts: &Map<PathBuf, String>,
    check: impl FnOnce(&Map<PathBuf, String>) -> Result<Checked, E>,
) -> Result<Option<Round>, E> {
    let diagnostics = report.diagnostics();
    let choice = FixRound::choose(diagnostics, |file| sources.written_at(file).is_some());
    if choice.files().next().is_none() {
        return Ok(None);
    }
    let mut texts = texts.clone();
    for file in choice.files() {
        let at = sources
            .written_at(file)
            .expect("a round writes only a file it may");
        texts.insert(at.to_owned(), choice.apply(file, sources.source(file).text));
    }
    let after = check(&texts)?;
    let judged = judged((sources, report), &choice, &after);
    let fixed = (0..diagnostics.len())
        .filter(|index| choice.fixes(*index))
        .count();
    Ok(Some(Round {
        texts,
        after,
        fixed,
        judged,
    }))
}

/// Holds the check after a round against the check before it. O(d)
/// expected for `d` diagnostics.
fn judged(before: (&Sources, &Report), round: &FixRound, after: &Checked) -> Judged {
    let (before_sources, before_report) = before;
    let key = |sources: &Sources, place: Location, start: u32, code| {
        (sources.path(place.file).to_owned(), start, code)
    };
    let mut fixed = Set::default();
    // How many diagnostics the round left at each key.
    let mut kept: Map<_, usize> = Map::default();
    for (index, diagnostic) in before_report.diagnostics().iter().enumerate() {
        let place = diagnostic.place;
        let moved = round.moved(place.file, place.start);
        let key = key(before_sources, place, moved, diagnostic.code);
        if round.fixes(index) {
            fixed.insert(key);
        } else {
            *kept.entry(key).or_default() += 1;
        }
    }
    let mut judged = Judged {
        left: Vec::new(),
        brought: Vec::new(),
    };
    for (index, diagnostic) in after.report.diagnostics().iter().enumerate() {
        let place = diagnostic.place;
        let found = key(&after.sources, place, place.start, diagnostic.code);
        if let Some(count) = kept.get_mut(&found).filter(|count| **count > 0) {
            *count -= 1;
        } else if fixed.contains(&found) {
            judged.left.push(index);
        } else if diagnostic.edits.is_empty() && diagnostic.code.severity() == Severity::Error {
            judged.brought.push(index);
        }
    }
    judged
}

/// A diagnostic in its text form.
fn written(sources: &Sources, diagnostic: &Diagnostic<Location>) -> String {
    let mut text = String::new();
    luminus_diagnostics::write_text(diagnostic, sources, &mut text);
    text
}

/// Writes the texts the rounds made to their files.
///
/// # Errors
///
/// The first file that cannot be written, and why.
pub(crate) fn write(texts: &Map<PathBuf, String>) -> Result<(), (PathBuf, std::io::Error)> {
    for (path, text) in texts {
        std::fs::write(path, text).map_err(|error| (Path::to_owned(path), error))?;
    }
    Ok(())
}
