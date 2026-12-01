//! The test of meetings: every program of `tests/` is put through
//! rewrites of its source that keep its meaning, each of which makes it
//! pass through one more feature, and the compiler must say of the
//! rewritten program what it said of the program (`tests/CLAUDE.md`).
//!
//! ```text
//! cargo test -p luminus_cli --test programs -- net=meetings [FILTER]... [rewrite=NAME]... [pairs] [brief]
//! ```
//!
//! A filter is a part of a path under `tests/`, and `rewrite=` a part of
//! the name of a rewrite. With `pairs`, each rewrite is also applied to
//! what another gave, as in a whole run. A run makes one check of each
//! kind, and `pairs=all` every check, the pairs among them (`select`).
//! `brief` writes one line for each failure.
//!
//! What is checked of a rewritten program (`Rewrite::expects`): the
//! compiler reports the same codes on the same top-level statements of
//! the program it came from, counted once each, and leaves the same
//! definitions not checked. So a program that is accepted stays
//! accepted, one that is refused is refused for the same reasons, and
//! LUS7001, a panic or a bound reached is a failure wherever the program
//! itself did not give it. Lines are not compared, since a rewrite moves
//! them; a diagnostic in text a rewrite wrote belongs to the statement
//! the text stands in. Each message says the same of the values it names,
//! the texts of its data, since a message is a function of the value
//! and a rewrite changes how a value is spelled, not what it is; but for
//! a rewrite that gives a type a name, which a message may call it by
//! (`Expectation::SameCodes`).
//!
//! On a failure the sites of the rewrite are halved while one half still
//! fails (Zeller and Hildebrandt, "Simplifying and isolating
//! failure-inducing input", 2002, in its first step only), and the
//! program left is written whole, to be pasted into a file of `tests/`.
//!
//! A program costs one check for itself and one for each kind it is the
//! smallest program of, each O(the bytes of the program), and in a whole
//! run a rewrite of each other rewrite with a site in it, read and not
//! checked; a failure costs O(log sites) checks more. The programs run on every thread.

mod features;
mod reductions;
mod rewrites;

use std::collections::BTreeSet;
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use crate::runner::{Checked, LIBRARY, MAIN, Program, caught, library, real, tests};
use features::{Declared, Feature, Features, NO_FEATURE, REWRITTEN, Table, WRITTEN};
use luminus_diagnostics::{Code, Severity, Sources as _};
use luminus_structures::Map;
use luminus_syntax::{SyntaxTree, parse};
pub use rewrites::name_of;
use rewrites::{
    Equality, Expectation, FIRST_MODULE, Moved, Rewrite, Site, cut_of, mentions, render, sites,
};

/// What a run asks of the test of meetings.
pub struct Options {
    /// The parts of names of rewrites the run names.
    named: Vec<String>,
    rewrites: Vec<Rewrite>,
    /// Whether every program and every rewrite is in the run: the table
    /// and the list of waits are held against it only then.
    whole: bool,
    /// Whether each rewrite is also applied to what another gave.
    pairs: bool,
    /// Whether every check is made, and not one of each kind
    /// (`select`).
    every: bool,
    brief: bool,
    /// Whether each program's count of sites of each rewrite is written.
    listing: bool,
    /// Whether a failure writes every error the rewritten program has
    /// that the program did not, at all its sites, and is not narrowed.
    whole_failure: bool,
    write_table: bool,
    /// The folder the library rewritten by the rewrite of tuples is
    /// written to, where the run names one (`write_library_rewritten`).
    write_library: Option<PathBuf>,
    waits: Waits,
}

impl Options {
    /// The options of the test among the arguments, which it takes out:
    /// each `rewrite=`, `pairs`, `pairs=all`, `brief` and `write-table`.
    pub fn take(arguments: &mut Vec<String>) -> Self {
        let mut options = Self {
            named: Vec::new(),
            rewrites: Vec::new(),
            whole: false,
            pairs: false,
            every: false,
            brief: false,
            listing: false,
            whole_failure: false,
            write_table: false,
            write_library: None,
            waits: Waits { lines: Vec::new() },
        };
        arguments.retain(|argument| {
            if let Some(name) = argument.strip_prefix("rewrite=") {
                options.named.push(name.to_owned());
            } else if argument == "pairs" {
                options.pairs = true;
            } else if argument == "pairs=all" {
                options.pairs = true;
                options.every = true;
            } else if argument == "every" {
                // Every check of each rewrite, and no pair.
                options.every = true;
            } else if argument == "whole-failure" {
                options.whole_failure = true;
            } else if argument == "list-sites" {
                options.listing = true;
            } else if let Some(folder) = argument.strip_prefix("write-library=") {
                options.write_library = Some(PathBuf::from(folder));
            } else if argument == "brief" {
                options.brief = true;
            } else if argument == "write-table" {
                options.write_table = true;
            } else {
                return true;
            }
            false
        });
        options
    }

    /// Whether the run takes the reductions of the experiment, which also
    /// run over the library and the examples.
    pub fn reducing(&self) -> bool {
        self.named.iter().any(|name| name.starts_with("reduce"))
    }

    /// Whether the run asks the test anything.
    pub fn asked(&self) -> bool {
        !self.named.is_empty() || self.pairs || self.every || self.brief || self.write_table
    }

    /// Settles what the run takes, once its filters are known, and reads
    /// the waits.
    pub fn settle(&mut self, filters: &[String]) -> Result<(), String> {
        let named = &self.named;
        // The reductions of the experiment are taken only by a name that
        // starts with `reduce`, and then alone.
        let reducing = named.iter().any(|name| name.starts_with("reduce"));
        let all: &[Rewrite] = if reducing {
            &Rewrite::REDUCTIONS
        } else {
            &Rewrite::ALL
        };
        self.rewrites = all
            .iter()
            .copied()
            .filter(|rewrite| {
                named.is_empty() || named.iter().any(|name| rewrite.name().contains(name))
            })
            .collect();
        if self.rewrites.is_empty() {
            return Err("no rewrite matches".to_owned());
        }
        self.whole = filters.is_empty() && self.named.is_empty();
        self.pairs |= self.whole;
        if let Some(folder) = &self.write_library {
            write_library_rewritten(folder)?;
        }
        self.waits = Waits::read()?;
        Ok(())
    }
}

/// The checks of a run, each with what it is estimated to cost: the
/// check of its program as written. An estimate orders the work and
/// changes no answer. With them, what reading the programs found, and
/// how many checks of rewrites and pairs the run makes of how many it
/// could.
pub fn jobs(
    programs: Vec<Result<(Original, Outcome), Outcome>>,
    options: &Options,
) -> (Vec<Original>, Vec<(Job, Duration)>, Outcome, Made) {
    let mut total = Outcome::default();
    let mut read = Vec::new();
    for program in programs {
        match program {
            Ok((original, mut outcome)) => {
                let pairs = std::mem::take(&mut outcome.pairs);
                read.push((original, pairs, outcome.bytes));
                total.join(outcome);
            }
            Err(outcome) => total.join(outcome),
        }
    }
    let mut candidates = Vec::new();
    for (program, (original, pairs, _)) in read.iter().enumerate() {
        for (rewrite, sites) in original.sites.iter().enumerate() {
            let features = &original.features[rewrite];
            if sites.is_empty() {
                continue;
            }
            if options.rewrites[rewrite].one_at_a_time() {
                for (site, features) in features.iter().enumerate() {
                    candidates.push((Job::Rewrite(program, rewrite, vec![site]), *features));
                }
            } else {
                let all = features
                    .iter()
                    .fold(Features::default(), |all, features| all.with(*features));
                candidates.push((
                    Job::Rewrite(program, rewrite, (0..sites.len()).collect()),
                    all,
                ));
            }
        }
        for pair in pairs {
            candidates.push((Job::Pair(program, *pair), Features::default()));
        }
    }
    let bytes: Vec<usize> = read.iter().map(|(_, _, bytes)| *bytes).collect();
    let originals: Vec<Original> = read.into_iter().map(|(original, _, _)| original).collect();
    let chosen = select(&candidates, &originals, &bytes, options);
    let made = Made {
        made: chosen.iter().filter(|chosen| **chosen).count(),
        possible: candidates.len(),
    };
    let mut jobs = Vec::new();
    for ((job, _), chosen) in candidates.into_iter().zip(chosen) {
        if chosen {
            let took = originals[job.program()].took;
            jobs.push((job, took));
        } else if let (Job::Rewrite(program, rewrite, sites), true) = (&job, options.whole) {
            // The table of a whole run is that of every rewrite.
            jobs.push((
                Job::Count(*program, *rewrite, sites.clone()),
                Duration::ZERO,
            ));
        }
    }
    (originals, jobs, total, made)
}

/// How many checks of rewrites and pairs a run makes, of how many it
/// could.
pub struct Made {
    made: usize,
    possible: usize,
}

/// A kind of check: a rewrite and a feature of a statement it writes
/// in, by its place in `Feature::ALL`, or past the end for a statement
/// of none; or a pair of rewrites, past the end.
type Kind = (Rewrite, Option<Rewrite>, usize);

/// Which of the checks a run can make it makes. With `pairs=all`, every
/// one. Otherwise, for each kind, the check on the smallest program
/// that has it; and each check of a rewrite on a program a wait names,
/// so that a wait that no longer fails is told. The smallest of a kind
/// over every program is the smallest in a run that names its program,
/// so a failure is repeated by that name.
///
/// A rewrite makes a part of a statement pass through one more feature,
/// and a kind is that feature met with one the statement has, as the
/// table is of meetings of two features: most defects need no more than
/// two things together (Kuhn, Wallace and Gallo, "Software fault
/// interactions and implications for software testing", 2004), and
/// combinatorial testing covers pairs for that reason. A pair of
/// rewrites is a meeting of two rewrites, on the smallest program that
/// has a site for both. What the selection can miss, and the run that
/// closes a phase finds: a defect that needs the rewrite and two
/// features of the statement, or a pair of rewrites and a feature; a
/// shape no feature tells (a type, a depth, which part of the statement
/// the site is in); a defect that only a larger program of the kind
/// shows.
///
/// Time: O(the checks and their features).
fn select(
    candidates: &[(Job, Features)],
    originals: &[Original],
    bytes: &[usize],
    options: &Options,
) -> Vec<bool> {
    if options.every {
        return vec![true; candidates.len()];
    }
    let mut least: Map<Kind, usize> = Map::default();
    for (index, (job, features)) in candidates.iter().enumerate() {
        let (first, second) = job.rewrites(options);
        let order = |index: usize| (bytes[candidates[index].0.program()], index);
        let mut kinds: Vec<usize> = (0..Feature::ALL.len())
            .filter(|feature| features.has(Feature::ALL[*feature]))
            .collect();
        if kinds.is_empty() {
            kinds.push(Feature::ALL.len());
        }
        for feature in kinds {
            least
                .entry((first, second, feature))
                .and_modify(|chosen| {
                    if order(index) < order(*chosen) {
                        *chosen = index;
                    }
                })
                .or_insert(index);
        }
    }
    let mut chosen = vec![false; candidates.len()];
    for index in least.into_values() {
        chosen[index] = true;
    }
    // Each rewrite and each pair a line of the waits names is checked,
    // so the line is held in every run.
    for (index, (job, _)) in candidates.iter().enumerate() {
        let (program, rewrite) = match job {
            Job::Rewrite(program, rewrite, _) => {
                (*program, options.rewrites[*rewrite].name().to_owned())
            }
            Job::Pair(program, (first, second)) => {
                (*program, format!("{}+{}", first.name(), second.name()))
            }
            Job::Count(..) => continue,
        };
        let name = &originals[program].name;
        chosen[index] |= options
            .waits
            .lines
            .iter()
            .any(|wait| wait.program == *name && wait.rewrite == rewrite);
    }
    chosen
}

/// Runs one check of the run, and says what it found.
pub fn job(originals: &[Original], job: &Job, options: &Options) -> Outcome {
    let original = &originals[job.program()];
    caught(|| original.run(job, options)).unwrap_or_else(|message| Outcome {
        failures: vec![format!(
            "FAILED {}\n  the test panicked: {message}\n",
            original.name
        )],
        ..Outcome::default()
    })
}

/// Writes what the test found over a run, and says whether it passed.
/// Where the run is whole, the waits, the folders and the table are held
/// against it.
pub fn finish(
    mut total: Outcome,
    programs: usize,
    Made { made, possible }: Made,
    options: &Options,
) -> bool {
    let waits = &options.waits;
    if options.whole {
        total
            .failures
            .extend(waits.stale(&total.waited, options.pairs));
        total.failures.extend(unclaimed_folders());
        if let Err(how) = table_stands(&total.table, options.write_table) {
            total.failures.push(how);
        }
    }
    for failure in &total.failures {
        eprintln!("{failure}");
    }
    for wait in &total.waited {
        eprintln!(
            "waits for {}: {}",
            waits.lines[*wait].phase, waits.lines[*wait].text
        );
    }
    for (rewrite, (sites, programs)) in &total.applied {
        eprintln!("sites of {rewrite}: {sites} in {programs} programs");
    }
    let (none, rewritten) = total.table.counts();
    eprintln!(
        "meetings: {programs} programs, {} checks ({} of {} rewrites and pairs), {} failed, {} \
         wait; {none} pairs of features have no statement, {rewritten} only a rewritten one",
        total.checks,
        made,
        possible,
        total.failures.len(),
        total.waited.len(),
    );
    total.failures.is_empty()
}

/// What a program gave the run.
#[derive(Default)]
pub struct Outcome {
    checks: usize,
    failures: Vec<String>,
    /// The lines of the waits that stood for a failure.
    waited: BTreeSet<usize>,
    /// The pairs of rewrites that have a site in it, the second in what
    /// the first gave.
    pairs: Vec<(Rewrite, Rewrite)>,
    /// The bytes of its files.
    bytes: usize,
    table: Table,
    /// For each rewrite of the run, the sites it has in the program and
    /// whether it has any: summed over the run.
    applied: Map<&'static str, (usize, usize)>,
}

impl Outcome {
    pub fn join(&mut self, other: Self) {
        self.checks += other.checks;
        self.failures.extend(other.failures);
        self.waited.extend(other.waited);
        self.table.join(&other.table);
        for (rewrite, (sites, programs)) in other.applied {
            let entry = self.applied.entry(rewrite).or_insert((0, 0));
            entry.0 += sites;
            entry.1 += programs;
        }
    }
}

/// The failures that are known and owed: `tests/meetings/waits.txt`, one
/// on a line as `program rewrite statement code phase`. The rewrite is
/// `-` where the program itself is marked with the code, a fault of the
/// compiler it shows as written, and a pair `first+second` where the
/// pair fails and neither rewrite alone does. The phase is who fixes it.
/// A line stands for the code reported in that statement of that
/// program under that rewrite, or under a pair a rewrite alone is in,
/// and for nothing else; one that no longer stands for a failure fails
/// the run, so the list holds only what is still wrong. A line of a pair
/// is held where the run takes pairs.
struct Waits {
    lines: Vec<Wait>,
}

struct Wait {
    program: String,
    rewrite: String,
    statement: String,
    code: Code,
    phase: String,
    text: String,
}

impl Waits {
    fn read() -> Result<Self, String> {
        let path = tests().join("meetings/waits.txt");
        let text = std::fs::read_to_string(&path).unwrap_or_default();
        let mut lines = Vec::new();
        for (number, line) in text.lines().enumerate() {
            let words: Vec<&str> = line.split_whitespace().collect();
            let [program, rewrite, statement, code, phase @ ..] = &words[..] else {
                return Err(format!(
                    "waits.txt, line {}: a line is `program rewrite statement code phase`",
                    number + 1
                ));
            };
            let Ok(code) = code.parse::<Code>() else {
                return Err(format!(
                    "waits.txt, line {}: `{code}` is no code",
                    number + 1
                ));
            };
            if phase.is_empty() {
                return Err(format!(
                    "waits.txt, line {}: a line names the phase that fixes it",
                    number + 1
                ));
            }
            lines.push(Wait {
                program: (*program).to_owned(),
                rewrite: (*rewrite).to_owned(),
                statement: (*statement).to_owned(),
                code,
                phase: phase.join(" "),
                text: line.to_owned(),
            });
        }
        Ok(Self { lines })
    }

    /// The line that stands for a code reported in a statement.
    fn line(&self, program: &str, rewrite: &str, statement: &str, code: Code) -> Option<usize> {
        self.lines.iter().position(|wait| {
            // A failure of a rewrite is one of each pair it is in.
            wait.program == program
                && (wait.rewrite == rewrite || rewrite.split('+').any(|part| part == wait.rewrite))
                && wait.statement == statement
                && wait.code == code
        })
    }

    /// A failure for each line that stood for none in a whole run.
    fn stale(&self, waited: &BTreeSet<usize>, pairs: bool) -> Vec<String> {
        self.lines
            .iter()
            .enumerate()
            .filter(|(line, wait)| !waited.contains(line) && (pairs || !wait.rewrite.contains('+')))
            .map(|(_, wait)| {
                format!(
                    "FAILED waits.txt\n  `{}` no longer fails: take the line out\n",
                    wait.text
                )
            })
            .collect()
    }
}

/// A failure for each folder of `tests/` that no feature claims: a
/// phase that adds a folder adds its feature to the table.
fn unclaimed_folders() -> Vec<String> {
    let mut failures = Vec::new();
    let Ok(entries) = std::fs::read_dir(tests()) else {
        return failures;
    };
    let mut folders: Vec<String> = entries
        .flatten()
        .filter(|entry| entry.path().is_dir())
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .collect();
    folders.sort();
    for folder in folders {
        let claimed = NO_FEATURE.contains(&folder.as_str())
            || Feature::ALL
                .iter()
                .any(|feature| feature.folders().contains(&folder.as_str()));
        if !claimed {
            failures.push(format!(
                "FAILED the table of meetings\n  the folder `tests/{folder}` has no feature: \
                 add the feature its programs are about to `Feature`, with how a statement \
                 shows it, and its row to `tests/meetings/pairs.txt` (`tests/CLAUDE.md`)\n"
            ));
        }
    }
    failures
}

/// Holds the table found against `tests/meetings/pairs.txt`, or writes
/// it there.
fn table_stands(table: &Table, write: bool) -> Result<(), String> {
    let path = tests().join("meetings/pairs.txt");
    let found = table.written();
    if write {
        return std::fs::write(&path, found).map_err(|error| format!("  {error}\n"));
    }
    let kept = std::fs::read_to_string(&path).unwrap_or_default();
    if kept == found {
        return Ok(());
    }
    let mut how = "FAILED the table of meetings\n".to_owned();
    let mut kept = kept.lines();
    for row in found.lines() {
        let before = kept.next().unwrap_or_default();
        if before != row {
            writeln!(how, "  pairs.txt: {before}\n  found:     {row}").unwrap();
        }
    }
    how.push_str(
        "  a pair gained or lost its statement: read the rows, write a program for a pair \
         that lost its own, and run the test with `write-table`\n",
    );
    Err(how)
}

/// A folder of a program written for a check, removed with the last
/// stage that reads it.
struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A file of a stage: where the compiler reads it, the file of the
/// program it came from, and the maps back to that file, one for each
/// rewrite applied, the first applied first.
struct StageFile {
    path: PathBuf,
    origin: usize,
    tree: SyntaxTree,
    moved: Vec<Moved>,
}

/// A program as it stands after some rewrites, none for the program
/// itself.
struct Stage {
    program: Program,
    files: Vec<StageFile>,
    folder: Option<Arc<Folder>>,
    /// The `Equal` of the run, as the program writes it.
    equality: Option<Equality>,
    /// The names of the declarations that play `Equal` and `Empty` in
    /// the run, and of the one that plays `absurd`.
    propositions: (Vec<String>, Option<String>),
}

impl Stage {
    /// The program as it is on disk. The files of its own `std` are not
    /// rewritten.
    fn original(name: &str, path: &Path, sources: &luminus_cli::Sources) -> Result<Self, String> {
        let program = Program::new(name, path)?;
        let library = program
            .roots
            .iter()
            .find(|(root, _)| root == LIBRARY)
            .map(|(_, directory)| real(directory));
        let mut files = Vec::new();
        for file in &program.files {
            let path = real(file);
            let own = program.paths.iter().any(|named| real(named) == path);
            if !own
                && library
                    .as_ref()
                    .is_some_and(|library| path.starts_with(library))
            {
                continue;
            }
            let text = crate::runner::read_text(&path)?;
            files.push(StageFile {
                path,
                origin: files.len(),
                tree: parse(text).map_err(|_| "  a file is too long\n".to_owned())?,
                moved: Vec::new(),
            });
        }
        Ok(Self {
            program,
            files,
            folder: None,
            equality: Equality::of(sources),
            propositions: propositions(sources),
        })
    }

    /// The names of the declarations that play the roles of propositions.
    fn propositions(&self) -> (&[String], Option<&str>) {
        (&self.propositions.0, self.propositions.1.as_deref())
    }

    /// The roots of the run but the library, which a statement names a
    /// module by.
    fn roots(&self) -> Vec<String> {
        self.program
            .roots
            .iter()
            .map(|(root, _)| root.clone())
            .filter(|root| root != LIBRARY)
            .collect()
    }

    fn texts(&self) -> Map<PathBuf, String> {
        self.files
            .iter()
            .map(|file| (file.path.clone(), file.tree.text().to_owned()))
            .collect()
    }

    /// The sites of a rewrite, each with the file it is in. A file with
    /// a syntax error has none.
    fn sites(&self, rewrite: Rewrite) -> Vec<(usize, Site)> {
        // The numbers are those of the prelude the programs share.
        let shared = real(&crate::runner::library());
        let prelude = self
            .program
            .roots
            .iter()
            .any(|(root, directory)| root == LIBRARY && real(directory) == shared);
        let mut found = Vec::new();
        for (index, file) in self.files.iter().enumerate() {
            // A name of a file may be read by another file of the
            // program.
            let named_elsewhere = |name: &str| {
                self.files.iter().enumerate().any(|(other, file)| {
                    other != index
                        && file
                            .tree
                            .statements()
                            .any(|statement| mentions(statement, &(0..u32::MAX), name))
                })
            };
            if file.tree.errors().is_empty() {
                found.extend(
                    sites(
                        rewrite,
                        &file.tree,
                        prelude,
                        &named_elsewhere,
                        self.equality.as_ref(),
                    )
                    .into_iter()
                    .map(|site| (index, site)),
                );
            }
        }
        if rewrite == Rewrite::AnotherModule && (self.files.len() != 1 || self.folder.is_some()) {
            found.clear();
        }
        found
    }

    /// The stage after the chosen sites of a rewrite.
    fn apply(&self, rewrite: Rewrite, sites: &[(usize, Site)], chosen: &[usize]) -> Self {
        if rewrite == Rewrite::AnotherModule {
            return self.cut(&sites[chosen[0]].1);
        }
        let files = self
            .files
            .iter()
            .enumerate()
            .map(|(index, file)| {
                let own: Vec<&Site> = chosen
                    .iter()
                    .map(|chosen| &sites[*chosen])
                    .filter(|(of, _)| *of == index)
                    .map(|(_, site)| site)
                    .collect();
                let preamble = (!own.is_empty())
                    .then(|| rewrite.preamble(&file.tree, self.equality.as_ref()))
                    .flatten();
                let mut own = own;
                own.extend(&preamble);
                let rendered = render(file.tree.text(), &own);
                let mut moved = file.moved.clone();
                moved.push(rendered.moved);
                StageFile {
                    path: file.path.clone(),
                    origin: file.origin,
                    tree: parse(rendered.text).expect("a rewritten file is short"),
                    moved,
                }
            })
            .collect();
        Self {
            program: self.program.clone(),
            files,
            folder: self.folder.clone(),
            equality: self.equality.clone(),
            propositions: self.propositions.clone(),
        }
    }

    /// The stage whose one file is cut in two modules, written in a
    /// folder of their own: the loader reads the files of a root from
    /// its directory.
    fn cut(&self, site: &Site) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let file = &self.files[0];
        let cut = cut_of(&file.tree, site);
        let text = file.tree.text();
        let first = render(&text[..cut.at as usize], &[site]);
        let second = format!("{}{}", cut.import, &text[cut.at as usize..]);
        let (root, module) = FIRST_MODULE.split_once('.').expect("a root and a module");
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join("meetings")
            .join(NEXT.fetch_add(1, Ordering::Relaxed).to_string());
        let written = |path: PathBuf, text: String, last: Moved| {
            std::fs::create_dir_all(path.parent().expect("a file of the folder"))
                .and_then(|()| std::fs::write(&path, &text))
                .unwrap_or_else(|error| panic!("cannot write {}: {error}", path.display()));
            let mut moved = file.moved.clone();
            moved.push(last);
            StageFile {
                path: real(&path),
                origin: file.origin,
                tree: parse(text).expect("a rewritten file is short"),
                moved,
            }
        };
        let files = vec![
            written(
                folder.join(MAIN),
                second,
                Moved::after(cut.import.len() as u32, cut.at),
            ),
            written(
                folder.join(root).join(format!("{module}.lus")),
                first.text,
                first.moved,
            ),
        ];
        let mut program = self.program.clone();
        program.roots.push((root.to_owned(), folder.join(root)));
        program.paths = vec![folder.join(MAIN)];
        program.files = files.iter().map(|file| file.path.clone()).collect();
        Self {
            program,
            files,
            folder: Some(Arc::new(Folder(folder))),
            equality: self.equality.clone(),
            propositions: self.propositions.clone(),
        }
    }
}

/// What the compiler says of a stage, by the statements of the program
/// it came from: each code with the file and the statement it is
/// reported in, and each definition or module left not checked.
#[derive(PartialEq, Eq, Default)]
struct Answer {
    codes: BTreeSet<(usize, usize, Code)>,
    /// The same, each with the values its message writes.
    data: BTreeSet<(usize, usize, Code, String)>,
    not_checked: BTreeSet<(bool, String)>,
}

/// The statements of the files of a program: where each ends, and the
/// name it defines.
struct Statements {
    ends: Vec<Vec<u32>>,
    names: Vec<Vec<String>>,
}

impl Statements {
    fn new(original: &Stage) -> Self {
        let of = |file: &StageFile| {
            file.tree
                .statements()
                .map(|statement| {
                    let name = name_of(statement).unwrap_or("a statement").to_owned();
                    (statement.node_bytes(statement.root()).end, name)
                })
                .unzip()
        };
        let (ends, names) = original.files.iter().map(of).unzip();
        Self { ends, names }
    }

    /// The statement a place of a file is in: the first that ends after
    /// it, so text before a statement is of that statement.
    fn at(&self, file: usize, place: u32) -> usize {
        self.ends[file].partition_point(|end| *end <= place)
    }

    fn name(&self, file: usize, statement: usize) -> &str {
        self.names
            .get(file)
            .and_then(|names| names.get(statement))
            .map_or("no statement", String::as_str)
    }
}

/// The file of a stage a diagnostic is in, and where in the program the
/// stage came from. A file that is not of the program is its library.
fn origin_of(
    stage: &Stage,
    checked: &Checked<'_>,
    place: luminus_diagnostics::Location,
) -> Option<(usize, u32)> {
    let path = real(Path::new(checked.sources.source(place.file).path));
    let file = stage.files.iter().find(|file| file.path == path)?;
    let original = file
        .moved
        .iter()
        .rev()
        .fold(place.start, |place, moved| moved.original(place));
    Some((file.origin, original))
}

/// The values a message writes, its fields that are texts: a count, as
/// of the calls written in a cycle, is of the program as written, which
/// a rewrite may add to.
fn values_written(
    diagnostic: &luminus_diagnostics::Diagnostic<luminus_diagnostics::Location>,
) -> String {
    let texts: Vec<_> = diagnostic
        .message
        .data()
        .iter()
        .filter(|(_, value)| matches!(value, luminus_diagnostics::Value::Text(_)))
        .collect();
    format!("{texts:?}")
}

fn answer(stage: &Stage, checked: &Checked<'_>, statements: &Statements) -> Answer {
    let codes = checked
        .report
        .diagnostics()
        .iter()
        .map(
            |diagnostic| match origin_of(stage, checked, diagnostic.place) {
                Some((file, place)) => (file, statements.at(file, place), diagnostic.code),
                None => (usize::MAX, 0, diagnostic.code),
            },
        )
        .collect();
    let data = checked
        .report
        .diagnostics()
        .iter()
        .map(
            |diagnostic| match origin_of(stage, checked, diagnostic.place) {
                Some((file, place)) => (
                    file,
                    statements.at(file, place),
                    diagnostic.code,
                    values_written(diagnostic),
                ),
                None => (usize::MAX, 0, diagnostic.code, values_written(diagnostic)),
            },
        )
        .collect();
    let not_checked = checked
        .report
        .not_checked()
        .iter()
        .map(|left| {
            // The module a definition is behind changes where a file is
            // cut in two.
            let name = left.name.rsplit('.').next().unwrap_or_default();
            (left.imports, name.to_owned())
        })
        .collect();
    Answer {
        codes,
        data,
        not_checked,
    }
}

/// Checks a stage. A panic of the compiler is a failure with its
/// message.
fn check(stage: &Stage) -> Result<Checked<'_>, String> {
    let texts = stage.texts();
    caught(|| Checked::once(&stage.program, &texts))
        .unwrap_or_else(|message| Err(format!("the compiler panicked: {message}")))
}

/// Writes each file of the library with every site of the rewrite of
/// tuples applied to a folder, for the rounds over the library that
/// `scratchpad/specification/map/core-forms.json` reads; and says how
/// many sites it has, and how many tuple forms the rewrite left, by
/// `reductions::TUPLES_LEFT`.
pub fn write_library_rewritten(folder: &Path) -> Result<(), String> {
    let failed = |error: std::io::Error| format!("{}: {error}", folder.display());
    std::fs::create_dir_all(folder).map_err(failed)?;
    let mut paths: Vec<PathBuf> = std::fs::read_dir(library())
        .map_err(failed)?
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "lus"))
        .collect();
    paths.sort();
    let mut count = 0;
    let mut left = [0; reductions::TUPLES_LEFT.len()];
    for path in paths {
        let text = crate::runner::read_text(&path)?;
        let tree = parse(text).map_err(|_| "a file is too long".to_owned())?;
        let (sites, skipped) = reductions::tuples(&tree, false);
        count += sites.len();
        for (left, skipped) in left.iter_mut().zip(skipped) {
            *left += skipped;
        }
        let sites: Vec<&Site> = sites.iter().collect();
        let name = path.file_name().expect("a file has a name");
        std::fs::write(folder.join(name), render(tree.text(), &sites).text).map_err(failed)?;
    }
    eprintln!("the library rewritten: {count} sites");
    for (why, left) in reductions::TUPLES_LEFT.iter().zip(left) {
        eprintln!("  left, {why}: {left}");
    }
    Ok(())
}

/// One way in which what the compiler says of a stage is not what was
/// expected of it.
struct Difference {
    /// The statement of the program it is about.
    statement: String,
    /// The code reported and not expected, where it is one.
    reported: Option<Code>,
    said: String,
}

/// What the compiler says of a stage, against what is expected of it.
struct Compared<'stage> {
    differences: Vec<Difference>,
    checked: Option<Checked<'stage>>,
}

fn compare<'stage>(
    stage: &'stage Stage,
    expectation: Expectation,
    before: &Answer,
    statements: &Statements,
) -> Compared<'stage> {
    let checked = match check(stage) {
        Ok(checked) => checked,
        Err(how) => {
            return Compared {
                differences: vec![Difference {
                    statement: String::new(),
                    reported: None,
                    said: how.trim().to_owned(),
                }],
                checked: None,
            };
        }
    };
    let after = answer(stage, &checked, statements);
    let data = expectation == Expectation::Same;
    let mut differences = Vec::new();
    let mut differs = |statement: &str, reported: Option<Code>, said: String| {
        differences.push(Difference {
            statement: statement.to_owned(),
            reported,
            said,
        });
    };
    for (file, statement, code) in after.codes.difference(&before.codes) {
        let name = statements.name(*file, *statement);
        let said = format!("`{name}`: {code} is reported, and was not");
        differs(name, Some(*code), said);
    }
    for (file, statement, code) in before.codes.difference(&after.codes) {
        let name = statements.name(*file, *statement);
        differs(
            name,
            None,
            format!("`{name}`: {code} was reported, and is not"),
        );
    }
    // Where the codes agree, each message says the same of the values it
    // names.
    if data && after.codes == before.codes {
        for (file, statement, code, said) in after.data.difference(&before.data) {
            let name = statements.name(*file, *statement);
            differs(
                name,
                Some(*code),
                format!("`{name}`: {code} says {said}, which it did not"),
            );
        }
    }
    for (_, name) in after.not_checked.difference(&before.not_checked) {
        differs(name, None, format!("`{name}` is not checked, and was"));
    }
    for (_, name) in before.not_checked.difference(&after.not_checked) {
        differs(name, None, format!("`{name}` was not checked, and is"));
    }
    Compared {
        differences,
        checked: Some(checked),
    }
}

impl Compared<'_> {
    fn fails(&self) -> bool {
        !self.differences.is_empty()
    }

    /// The differences, one on a line.
    fn said(&self) -> String {
        let mut how = String::new();
        for difference in &self.differences {
            writeln!(how, "  {}", difference.said).unwrap();
        }
        how
    }

    /// The errors the program did not have, as the compiler writes them,
    /// and the statements the rewrites wrote in.
    fn shown(&self, stage: &Stage, before: &Answer, statements: &Statements) -> String {
        let mut how = String::new();
        // A check that panicked said nothing, and its statements are
        // written all the same.
        if let Some(checked) = &self.checked {
            for diagnostic in checked.report.diagnostics() {
                let key = match origin_of(stage, checked, diagnostic.place) {
                    Some((file, place)) => (file, statements.at(file, place), diagnostic.code),
                    None => (usize::MAX, 0, diagnostic.code),
                };
                if !before.codes.contains(&key) && diagnostic.code.severity() == Severity::Error {
                    checked.write(diagnostic, &mut how);
                }
            }
        }
        for file in &stage.files {
            // A statement a rewrite wrote in is no longer the bytes it
            // was, or stands where another was put in front of it.
            let mut last = None;
            for statement in file.tree.statements() {
                let bytes = statement.node_bytes(statement.root());
                let (start, end) = (file.original(bytes.start), file.original(bytes.end));
                let changed = bytes.end - bytes.start != end - start || last == Some(start);
                last = Some(start);
                if changed {
                    for line in file.tree.text()[bytes.start as usize..bytes.end as usize].lines() {
                        writeln!(how, "  | {line}").unwrap();
                    }
                }
            }
        }
        how
    }
}

impl StageFile {
    /// The place of the program a place of the file comes from.
    fn original(&self, place: u32) -> u32 {
        self.moved
            .iter()
            .rev()
            .fold(place, |place, moved| moved.original(place))
    }
}

/// The sites of a failure halved while one half still fails. `fails`
/// says whether the chosen sites fail.
fn smallest(count: usize, mut fails: impl FnMut(&[usize]) -> bool) -> Vec<usize> {
    let mut chosen: Vec<usize> = (0..count).collect();
    while chosen.len() > 1 {
        let (left, right) = chosen.split_at(chosen.len() / 2);
        if fails(left) {
            chosen = left.to_vec();
        } else if fails(right) {
            chosen = right.to_vec();
        } else {
            break;
        }
    }
    chosen
}

/// A program with what the compiler says of it as written.
struct Met<'run> {
    name: &'run str,
    statements: &'run Statements,
    before: &'run Answer,
    waits: &'run Waits,
    options: &'run Options,
    outcome: Outcome,
}

impl Met<'_> {
    /// Whether the compiler refuses a statement of the program, or does
    /// not check it.
    fn refused(&self, file: usize, statement: usize) -> bool {
        let name = self.statements.name(file, statement);
        self.before.codes.iter().any(|(of, at, code)| {
            (*of, *at) == (file, statement) && code.severity() == Severity::Error
        }) || self.before.not_checked.iter().any(|(_, left)| left == name)
    }

    /// The sites of a rewrite in a stage, but for those in a statement
    /// the compiler refuses: what a wrong statement is refused with
    /// follows how it is written. A warning of a module no path of the
    /// run names is not said, so a program with one is not cut in two.
    fn sites(&self, stage: &Stage, rewrite: Rewrite) -> Vec<(usize, Site)> {
        let warns = self
            .before
            .codes
            .iter()
            .any(|(_, _, code)| code.severity() == Severity::Warning);
        if rewrite == Rewrite::AnotherModule && warns {
            return Vec::new();
        }
        let mut sites = stage.sites(rewrite);
        sites.retain(|(index, site)| {
            let file = &stage.files[*index];
            let statements: Vec<_> = file.tree.statements().collect();
            !(site.statement..=site.statement + site.more).any(|statement| {
                let Some(statement) = statements.get(statement) else {
                    return false;
                };
                let start = file.original(statement.node_bytes(statement.root()).start);
                self.refused(file.origin, self.statements.at(file.origin, start))
            })
        });
        sites
    }

    /// The features of the statements each site writes in.
    fn features(&self, stage: &Stage, sites: &[(usize, Site)]) -> Vec<Features> {
        let roots = stage.roots();
        let declared: Vec<Declared<'_>> = stage
            .files
            .iter()
            .map(|file| Declared::new(&file.tree, &roots, stage.propositions()))
            .collect();
        sites
            .iter()
            .map(|(file, site)| {
                let statements = stage.files[*file].tree.statements();
                statements
                    .skip(site.statement)
                    .take(site.more + 1)
                    .fold(Features::default(), |all, statement| {
                        all.with(declared[*file].of(statement))
                    })
            })
            .collect()
    }

    /// Adds the statements of a stage the compiler accepts to the table.
    fn count(&mut self, stage: &Stage, how: u8) {
        let roots = stage.roots();
        for file in &stage.files {
            if !file.tree.errors().is_empty() {
                continue;
            }
            let declared = Declared::new(&file.tree, &roots, stage.propositions());
            for statement in file.tree.statements() {
                let start = file.original(statement.node_bytes(statement.root()).start);
                if !self.refused(file.origin, self.statements.at(file.origin, start)) {
                    self.outcome.table.add(declared.of(statement), how);
                }
            }
        }
    }

    /// Whether every difference is one the waits stand for, which are
    /// then said to have stood.
    fn waited(&mut self, rewrites: &str, compared: &Compared<'_>) -> bool {
        let lines: Option<Vec<usize>> = compared
            .differences
            .iter()
            .map(|difference| {
                self.waits.line(
                    self.name,
                    rewrites,
                    &difference.statement,
                    difference.reported?,
                )
            })
            .collect();
        match lines {
            Some(lines) => {
                self.outcome.waited.extend(lines);
                true
            }
            None => false,
        }
    }

    /// Checks a stage that some of the sites of a rewrite gave, out of
    /// `from`, against what is expected of it. A failure is written
    /// with the fewest sites found to fail still.
    fn expect(
        &mut self,
        rewrites: &str,
        expectation: Expectation,
        count: usize,
        give: &dyn Fn(&[usize]) -> Stage,
    ) -> bool {
        let all: Vec<usize> = (0..count).collect();
        let stage = give(&all);
        self.outcome.checks += 1;
        let compared = compare(&stage, expectation, self.before, self.statements);
        if !compared.fails() {
            // The table is of the rewrites alone, so that it is the same
            // whichever pairs a run takes.
            if !rewrites.contains('+') {
                self.count(&stage, REWRITTEN);
            }
            return true;
        }
        if self.waited(rewrites, &compared) {
            return false;
        }
        let mut failure = format!("FAILED {} {rewrites}\n{}", self.name, compared.said());
        if self.options.whole_failure {
            failure.push_str(&compared.shown(&stage, self.before, self.statements));
        } else if !self.options.brief {
            let mut checks = 0;
            let least = smallest(count, |chosen| {
                checks += 1;
                compare(&give(chosen), expectation, self.before, self.statements).fails()
            });
            self.outcome.checks += checks;
            let stage = give(&least);
            let compared = compare(&stage, expectation, self.before, self.statements);
            writeln!(failure, "  with {} of {count} sites:", least.len()).unwrap();
            failure.push_str(&compared.said());
            failure.push_str(&compared.shown(&stage, self.before, self.statements));
        }
        self.outcome.failures.push(failure);
        false
    }
}

/// A program as written, with what the compiler says of it and the
/// sites of each rewrite of the run in it.
pub struct Original {
    name: String,
    stage: Stage,
    statements: Statements,
    before: Answer,
    /// How long its check took: the work of the run is ordered by it.
    took: Duration,
    /// The sites of each rewrite of the run, in the order of the run.
    sites: Vec<Vec<(usize, Site)>>,
    /// The features of the statements each of those sites writes in.
    features: Vec<Vec<Features>>,
}

/// One check of the run, with the checks that narrow its failure: a
/// rewrite of a program at some of its sites, or a pair of rewrites.
/// Or a rewrite the run does not check, whose statements are counted in
/// the table.
pub enum Job {
    /// The program, the rewrite by its place in the run, and the sites.
    Rewrite(usize, usize, Vec<usize>),
    Pair(usize, (Rewrite, Rewrite)),
    Count(usize, usize, Vec<usize>),
}

impl Job {
    fn program(&self) -> usize {
        match self {
            Self::Rewrite(program, ..) | Self::Pair(program, _) | Self::Count(program, ..) => {
                *program
            }
        }
    }

    /// The rewrite, and the second of a pair.
    fn rewrites(&self, options: &Options) -> (Rewrite, Option<Rewrite>) {
        match self {
            Self::Rewrite(_, rewrite, _) | Self::Count(_, rewrite, _) => {
                (options.rewrites[*rewrite], None)
            }
            Self::Pair(_, (first, second)) => (*first, Some(*second)),
        }
    }
}

/// A stage with every site of a rewrite at once, but for a rewrite whose
/// sites are each a program of their own: its first.
fn whole(stage: &Stage, rewrite: Rewrite, sites: &[(usize, Site)]) -> Stage {
    let all: Vec<usize> = (0..sites.len()).collect();
    let first = if rewrite.one_at_a_time() {
        &all[..1]
    } else {
        &all[..]
    };
    stage.apply(rewrite, sites, first)
}

impl Original {
    /// A program with what its check as written says of it, and the
    /// sites of the rewrites of the run in it and the pairs of rewrites
    /// it has a site for.
    pub fn read(
        name: &str,
        path: &Path,
        checked: &Checked<'_>,
        took: Duration,
        options: &Options,
    ) -> Result<(Self, Outcome), Outcome> {
        let fails = |how: String| Outcome {
            failures: vec![format!("FAILED {name}\n  {how}\n")],
            ..Outcome::default()
        };
        let waits = &options.waits;
        let stage = Stage::original(name, path, &checked.sources).map_err(fails)?;
        let statements = Statements::new(&stage);
        let before = answer(&stage, checked, &statements);
        let mut met = Met {
            name,
            statements: &statements,
            before: &before,
            waits,
            options,
            outcome: Outcome {
                checks: 1,
                bytes: stage.files.iter().map(|file| file.tree.text().len()).sum(),
                ..Outcome::default()
            },
        };
        // What the program itself is marked with and owes.
        for (line, wait) in waits.lines.iter().enumerate() {
            let reported = met.before.codes.iter().any(|(file, statement, code)| {
                *code == wait.code && met.statements.name(*file, *statement) == wait.statement
            });
            if wait.program == name && wait.rewrite == "-" && reported {
                met.outcome.waited.insert(line);
            }
        }
        met.count(&stage, WRITTEN);
        let mut sites = Vec::new();
        let mut features = Vec::new();
        for &rewrite in &options.rewrites {
            let found = met.sites(&stage, rewrite);
            let applied = met.outcome.applied.entry(rewrite.name()).or_insert((0, 0));
            applied.0 += found.len();
            applied.1 += usize::from(!found.is_empty());
            if options.listing && !found.is_empty() {
                eprintln!("site {} {name} {}", rewrite.name(), found.len());
            }
            if options.listing
                && matches!(rewrite, Rewrite::ReduceTuple | Rewrite::ReduceDataRecord)
            {
                for file in &stage.files {
                    let data_only = rewrite == Rewrite::ReduceDataRecord;
                    let (_, left) = reductions::tuples(&file.tree, data_only);
                    if left.iter().any(|left| *left > 0) {
                        eprintln!("left {} {name} {left:?}", rewrite.name());
                    }
                }
            }
            if options.pairs && !found.is_empty() {
                let given = whole(&stage, rewrite, &found);
                for &second in &options.rewrites {
                    if second != rewrite && !met.sites(&given, second).is_empty() {
                        met.outcome.pairs.push((rewrite, second));
                    }
                }
            }
            features.push(met.features(&stage, &found));
            sites.push(found);
        }
        let outcome = met.outcome;
        Ok((
            Self {
                name: name.to_owned(),
                stage,
                statements,
                before,
                took,
                sites,
                features,
            },
            outcome,
        ))
    }

    /// Runs one check of the program and says what it found.
    fn run(&self, job: &Job, options: &Options) -> Outcome {
        let mut met = Met {
            name: &self.name,
            statements: &self.statements,
            before: &self.before,
            waits: &options.waits,
            options,
            outcome: Outcome::default(),
        };
        match job {
            Job::Rewrite(_, rewrite, group) => {
                let (rewrite, sites) = (options.rewrites[*rewrite], &self.sites[*rewrite]);
                met.expect(rewrite.name(), rewrite.expects(), group.len(), &|chosen| {
                    let chosen: Vec<usize> = chosen.iter().map(|index| group[*index]).collect();
                    self.stage.apply(rewrite, sites, &chosen)
                });
            }
            Job::Count(_, rewrite, group) => {
                let (rewrite, sites) = (options.rewrites[*rewrite], &self.sites[*rewrite]);
                met.count(&self.stage.apply(rewrite, sites, group), REWRITTEN);
            }
            Job::Pair(_, (first, second)) => {
                let sites = met.sites(&self.stage, *first);
                let stage = whole(&self.stage, *first, &sites);
                let sites = met.sites(&stage, *second);
                let rewrites = format!("{}+{}", first.name(), second.name());
                let count = if second.one_at_a_time() {
                    1
                } else {
                    sites.len()
                };
                met.expect(
                    &rewrites,
                    first.expects().and(second.expects()),
                    count,
                    &|chosen| stage.apply(*second, &sites, chosen),
                );
            }
        }
        met.outcome
    }
}

/// The names of the declarations that play `Equal` and `Empty` in a run,
/// and of the one that plays `absurd`, as the run says: a library may play
/// them under other names (`language/library.md`, Roles).
fn propositions(sources: &luminus_cli::Sources) -> (Vec<String>, Option<String>) {
    use luminus_names::Role;
    let name = |role| {
        let (_, statement) = sources.role_declaration(role)?;
        name_of(statement).map(str::to_owned)
    };
    (
        [Role::Equal, Role::Empty]
            .into_iter()
            .filter_map(name)
            .collect(),
        name(Role::Absurd),
    )
}
