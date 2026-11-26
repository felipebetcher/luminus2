//! The net `core`: the elaborator's core held against the marks of the
//! programs (`tests/CLAUDE.md`), with no run of today's elaborator or
//! kernel. The library is checked once by the core (`Elaborator::Core`),
//! and each program over it; each block is proposed by the core and
//! admitted by the checker, and the names of the blocks after it are those
//! the core gave (`luminus_elaboration::elaborate`).
//!
//! The library is checked once for a compiler and a library, and kept:
//! its record (`Base::new_recorded`) is kept in the cache every worktree
//! shares (`luminus_cache`, `cache`), under the key of the bytes of this
//! program, which is the compiler, and of the name and the text of each
//! file of the library. A later run with the same key takes the library
//! from the record (`Base::from_record`), which is the library checked;
//! any change to the compiler or to the library makes another key, and
//! the library is checked again. The key holds too the variables that
//! change how the engine runs (`LUMINUS_NUMBERING`,
//! `LUMINUS_CHECK_EVERY_STEP`): no answer depends on them, and they are
//! how a run finds one that does. A run that finds no record checks the
//! library, keeps its record and takes the library from it, so what
//! every run reads is a record. `library=fresh` checks the library and reads no record, nor
//! keeps one: the run that the runs over a record must match. With no
//! filter it runs no program, as the whole net in one process passes 4 GB.
//!
//! `definition=NAME` elaborates again, beside its record, each block of
//! the library that writes `NAME`, and writes what it says and whether
//! its record says the same. With no filter it runs no program, so a
//! definition of the library is run alone, and with the engine's traces
//! on (`LUMINUS_MEASURE`, `LUMINUS_NUMBERING`, `LUMINUS_CHECK_EVERY_STEP`)
//! they trace that block and no other; with a filter, the programs it
//! names run too.
//!
//! A program passes where what the core reports is exactly what its marks
//! say, as in the net of programs, and it found nothing that no diagnostic
//! says (`Report::unsaid`). Its fixes and its tunings are not checked
//! here.
//!
//! The net writes each program that fails with how, then the count of the
//! programs that pass in each folder of `tests/`, then each way a program
//! fails with the programs that fail so, a program counted once for each:
//! a code reported and not marked, marked and not reported, or with other
//! data, and what the core found and no code says, by its kind and its
//! name (`luminus_names::Unsayable`); then how many of the library's
//! blocks stand under the core. A way whose place is in the library is
//! written `library:`: the program rests on a definition of the library
//! the core did not stand. It fails where a program fails.
//!
//! `seeds=A,B` runs the core again in each order drawn from each seed:
//! each program is checked again over the library in that order, and
//! fails where what it reports differs from the engine's order, by what
//! each order says that the other does not; each block `definition=`
//! names is elaborated again in that order beside its record. The engine
//! promises the same verdict in every order (`luminus_machine`), so a
//! difference is a defect of the core or of its engine, never of the
//! program. The library is checked in the engine's order alone.
//!
//! `library=failing` writes what the library's check found wrong, each
//! at its file and line with its way, and the blocks not checked for a
//! name that failed; with no filter it runs no program. `lines=FILE`
//! writes the same after the line of the library, each `library: `.
//!
//! `lines=FILE` writes the count to a file, a line for each program, its
//! name and `passes` or the ways it fails, by tabs, in the order of the
//! names, then a line `library` with the library's blocks and those that
//! stand: what `compiler/core.py` keeps for each commit and compares.
//!
//! ```text
//! cargo test -p luminus_cli --test programs -- net=core [FILTER]... [library=fresh]
//!     [definition=NAME] [seeds=A,B] [lines=FILE]
//! ```

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::{Arc, OnceLock};

use luminus_cache::{Cache, Key, KeyMaker};
use luminus_cli::{Again, Base, Elaborator, Sources, available_threads, in_parallel};
use luminus_kernel::Limits;
use luminus_structures::Map;

use crate::runner::{self, Checked, Program, caught, on_large_stack};

/// What a run of the net asks.
#[derive(Default)]
pub struct Options {
    /// The library checked, and no record read or kept.
    fresh: bool,
    /// The library's blocks that do not stand written, each with why.
    failing: bool,
    /// The name whose blocks of the library are elaborated again.
    definition: Option<String>,
    /// The seeds of the orders the core runs in again, beside the
    /// engine's.
    seeds: Vec<u64>,
    /// The file the count is written to.
    lines: Option<PathBuf>,
}

impl Options {
    /// Takes the options of the net from the arguments.
    ///
    /// # Errors
    ///
    /// An option given a value it has not.
    pub fn take(arguments: &mut Vec<String>) -> Result<Self, String> {
        let mut options = Self::default();
        let mut wrong = None;
        arguments.retain(|argument| {
            if let Some(library) = argument.strip_prefix("library=") {
                match library {
                    "fresh" => options.fresh = true,
                    "failing" => options.failing = true,
                    _ => {
                        wrong = Some(format!(
                            "`{argument}`: the library is `fresh`, or kept and its `failing` written"
                        ));
                    }
                }
            } else if let Some(name) = argument.strip_prefix("definition=") {
                options.definition = Some(name.to_owned());
            } else if let Some(written) = argument.strip_prefix("seeds=") {
                for seed in written.split(',').filter(|seed| !seed.is_empty()) {
                    match seed.parse() {
                        Ok(seed) => options.seeds.push(seed),
                        Err(_) => {
                            wrong =
                                Some(format!("`{argument}`: seeds are numbers apart by commas"));
                        }
                    }
                }
            } else if let Some(file) = argument.strip_prefix("lines=") {
                options.lines = Some(PathBuf::from(file));
            } else {
                return true;
            }
            false
        });
        match wrong {
            Some(wrong) => Err(wrong),
            None if options.fresh && options.definition.is_some() => {
                Err("`definition=` elaborates a block beside its record, and `library=fresh` reads none".to_owned())
            }
            None => Ok(options),
        }
    }
}

/// The library under the core: its base, how many of its blocks the core
/// elaborated and how many stood, and what each block elaborated again
/// said, with the seed of the order it ran in, none for the engine's.
struct Library {
    base: Arc<Base>,
    blocks: (usize, usize),
    again: Vec<(Option<u64>, Again)>,
    sources: Sources,
    /// What the library's check found wrong, each at its file and line
    /// with its way, in the order of the files: what makes a block not
    /// stand.
    failures: Vec<String>,
}

/// The library, under the default limits, made on first use.
fn library(options: &Options) -> &'static Library {
    static LIBRARY: OnceLock<Library> = OnceLock::new();
    LIBRARY.get_or_init(|| {
        let sources = runner::base_sources();
        let limits = Limits::default();
        let (base, report, again) = if options.fresh {
            let (base, report) = Base::new_by(&sources, limits, Elaborator::Core);
            (base, report, Vec::new())
        } else {
            kept(&sources, limits, options)
        };
        let failures = failures(&sources, &base);
        Library {
            base: Arc::new(base),
            blocks: report.blocks(),
            again,
            sources,
            failures,
        }
    })
}

/// The library taken from its record, which is kept first where none
/// is: the base, its report and what each block named again said, in
/// the engine's order and then in each order of `options.seeds`.
fn kept(
    sources: &Sources,
    limits: Limits,
    options: &Options,
) -> (Base, luminus_cli::Report, Vec<(Option<u64>, Again)>) {
    let again = |name: &str| options.definition.as_deref() == Some(name);
    let cache = cache();
    let key = key(sources);
    let take = |record: &[u8]| {
        let (base, report, again_said) = Base::from_record(sources, limits, record, &again, None)?;
        let mut said: Vec<(Option<u64>, Again)> =
            again_said.into_iter().map(|said| (None, said)).collect();
        if options.definition.is_some() {
            for &seed in &options.seeds {
                let (_, _, drawn) = Base::from_record(sources, limits, record, &again, Some(seed))?;
                said.extend(drawn.into_iter().map(|said| (Some(seed), said)));
            }
        }
        Ok::<_, luminus_structures::Damaged>((base, report, said))
    };
    if let (Some(cache), Some(key)) = (&cache, &key)
        && let Some(record) = cache.get(KIND, key)
    {
        match take(&record) {
            Ok(taken) => return taken,
            Err(damaged) => eprintln!("core: the kept library is not read, {damaged}"),
        }
    }
    // `compiler/core.py` reads this line: a run that checks the library
    // takes the time of the check, which a run that takes it does not.
    eprintln!("core: the library is checked, as no record of it is kept");
    let (base, report, record) = Base::new_recorded(sources, limits);
    let record = match record {
        Ok(record) => record,
        Err(unrecorded) => {
            eprintln!(
                "core: the library is not kept: no record holds {}",
                unrecorded.0
            );
            return (base, report, Vec::new());
        }
    };
    if let (Some(cache), Some(key)) = (&cache, &key)
        && let Err(error) = cache.put(KIND, key, &record, KEPT)
    {
        eprintln!("core: the library is not kept: {error}");
    }
    match take(&record) {
        Ok(taken) => taken,
        Err(damaged) => panic!("the record of the library just written reads back {damaged}"),
    }
}

/// The kind of the records of the library in the cache.
const KIND: &str = "core-library";

/// How many records of the library the cache keeps: one for each build
/// a worktree is at, and a few worktrees at once.
const KEPT: usize = 8;

/// The cache every worktree shares, `$XDG_CACHE_HOME/luminus`, by
/// default `~/.cache/luminus`, where `compiler/core.py` keeps the counts
/// too; none where neither is set.
fn cache() -> Option<Cache> {
    let home = std::env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|home| Path::new(&home).join(".cache")))?;
    Some(Cache::at(home.join("luminus")))
}

/// The key of the record of the library: the bytes of this program,
/// which is the compiler and its limits, the variables that change how
/// the engine runs, then the name and the text of each file of the
/// library.
fn key(sources: &Sources) -> Option<Key> {
    let mut key = KeyMaker::new();
    key.part(KIND.as_bytes());
    key.file(&std::env::current_exe().ok()?).ok()?;
    for variable in ["LUMINUS_NUMBERING", "LUMINUS_CHECK_EVERY_STEP"] {
        let value = std::env::var_os(variable);
        key.part(format!("{variable}={value:?}").as_bytes());
    }
    for file in sources.files() {
        key.part(sources.module(file).as_bytes());
        key.part(sources.tree(file).text().as_bytes());
    }
    Some(key.finish())
}

/// What the net found of one program: how it fails, written, and the
/// kind of each way it does; nothing where it passes.
struct Found {
    how: String,
    kinds: Vec<String>,
}

/// Holds the programs the filters name against their marks, the core
/// checking them, and writes what it found.
pub fn run(filters: &[String], options: &Options) -> ExitCode {
    let alone =
        (options.definition.is_some() || options.failing || options.fresh) && filters.is_empty();
    let programs: Vec<(String, std::path::PathBuf)> = match alone {
        true => Vec::new(),
        false => runner::programs(filters)
            .into_iter()
            .filter(|(name, _)| !name.starts_with("syntax/"))
            .collect(),
    };
    if programs.is_empty() && !alone {
        eprintln!("no program under tests/ matches, but in syntax/");
        return ExitCode::FAILURE;
    }
    // A panic is written with its program, not when it happens; the
    // core says one of the library as a run that stopped.
    std::panic::set_hook(Box::new(|_| {}));
    let library = library(options);
    let found = in_parallel(&programs, available_threads(), |(name, path)| {
        on_large_stack(|| {
            caught(|| checked(name, path, &library.base, &options.seeds)).unwrap_or_else(
                |message| {
                    Ok(Found {
                        how: format!("  the compiler panicked: {message}\n"),
                        kinds: vec!["panicked".to_owned()],
                    })
                },
            )
        })
        .unwrap_or_else(|how| Found {
            how,
            kinds: vec!["not read".to_owned()],
        })
    });
    // The count in each folder, and the programs that fail each way.
    let mut folders: Map<&str, (usize, usize)> = Map::default();
    let mut ways: Map<&str, Vec<&str>> = Map::default();
    let mut failed = 0;
    for ((name, _), found) in programs.iter().zip(&found) {
        let folder = name.split('/').next().unwrap_or(name);
        let count = folders.entry(folder).or_default();
        count.0 += 1;
        if found.how.is_empty() {
            count.1 += 1;
            continue;
        }
        failed += 1;
        eprintln!("FAILED {name}\n{}", found.how);
        let mut kinds: Vec<&str> = found.kinds.iter().map(String::as_str).collect();
        kinds.sort_unstable();
        kinds.dedup();
        for kind in kinds {
            ways.entry(kind).or_default().push(name);
        }
    }
    let mut folders: Vec<(&str, (usize, usize))> = folders.into_iter().collect();
    folders.sort_unstable();
    eprintln!("core: the programs that pass, by folder");
    for (folder, (programs, passed)) in &folders {
        eprintln!("  {folder}\t{passed}/{programs}");
    }
    let mut ways: Vec<(&str, Vec<&str>)> = ways.into_iter().collect();
    ways.sort_unstable_by(|a, b| b.1.len().cmp(&a.1.len()).then(a.0.cmp(b.0)));
    eprintln!("core: how the programs fail, each program once for each way");
    for (way, names) in &ways {
        eprintln!("  {}\t{way}", names.len());
    }
    let mut again_differs = false;
    for (seed, again) in &library.again {
        let said = match (again.whole, again.same) {
            (true, true) => "stands, as its record says",
            (false, true) => "does not stand, as its record says",
            (true, false) => "stands, and its record says it does not",
            (false, false) => "does not stand, and its record says otherwise",
        };
        again_differs |= !again.same;
        let order = match seed {
            Some(seed) => format!(" in the order drawn from seed {seed}"),
            None => String::new(),
        };
        eprintln!(
            "core: `{}` of {} elaborated again{order} {said}",
            again.name, again.module
        );
        let mut how = String::new();
        for diagnostic in &again.diagnostics {
            runner::write(&library.sources, diagnostic, &mut how);
        }
        for unsaid in &again.unsaid {
            let source = luminus_diagnostics::Sources::source(&library.sources, unsaid.place.file);
            let line = source.line_column(unsaid.place.start).line;
            let file = Path::new(source.path)
                .file_name()
                .unwrap_or_default()
                .to_string_lossy();
            how.push_str(&format!(
                "    {file}, line {line}: {}: {}\n",
                unsaid.why.kind(),
                unsaid.why.what()
            ));
        }
        eprint!("{how}");
    }
    if let Some(definition) = &options.definition
        && library.again.is_empty()
    {
        eprintln!("core: no block of the library writes `{definition}`");
    }
    let (blocks, stood) = library.blocks;
    eprintln!("core: of the library's {blocks} blocks, {stood} stand");
    if options.failing {
        eprintln!("core: what the library's check found wrong, by file and line");
        for failure in &library.failures {
            eprintln!("  {failure}");
        }
    }
    eprintln!(
        "core: {} programs, {} pass, {failed} fail",
        programs.len(),
        programs.len() - failed
    );
    if let Some(file) = &options.lines {
        let mut lines = String::new();
        for ((name, _), found) in programs.iter().zip(&found) {
            let mut kinds: Vec<&str> = found.kinds.iter().map(String::as_str).collect();
            kinds.sort_unstable();
            kinds.dedup();
            match found.how.is_empty() {
                true => lines.push_str(&format!("{name}\tpasses\n")),
                false => lines.push_str(&format!("{name}\t{}\n", kinds.join("\t"))),
            }
        }
        lines.push_str(&format!("library\t{blocks}\t{stood}\n"));
        for failure in &library.failures {
            lines.push_str(&format!("library: {failure}\n"));
        }
        if let Err(error) = std::fs::write(file, lines) {
            eprintln!(
                "core: the count is not written to {}: {error}",
                file.display()
            );
            return ExitCode::FAILURE;
        }
    }
    if failed == 0 && !again_differs {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Checks one program with the core over its library, and holds the
/// report against the marks; then checks it again in the order drawn
/// from each of `seeds`, and holds each report against the engine's.
fn checked(
    name: &str,
    path: &std::path::Path,
    base: &Base,
    seeds: &[u64],
) -> Result<Found, String> {
    let program = Program::new(name, path)?;
    let sources = program.sources(&Map::default())?;
    let report = base.check(&sources);
    let mut drawn_differs = String::new();
    for &seed in seeds {
        let drawn = base.check_drawn(&sources, seed);
        let (engine, drawn) = (said(&sources, &report), said(&sources, &drawn));
        let only = |these: &[String], those: &[String]| {
            let mut left: Vec<&String> = those.iter().collect();
            let mut only = Vec::new();
            for this in these {
                match left.iter().position(|that| *that == this) {
                    Some(at) => _ = left.swap_remove(at),
                    None => only.push(this.clone()),
                }
            }
            only
        };
        let (engine_only, drawn_only) = (only(&engine, &drawn), only(&drawn, &engine));
        if engine_only.is_empty() && drawn_only.is_empty() {
            continue;
        }
        drawn_differs.push_str(&format!(
            "  in the order drawn from seed {seed}, against the engine's:\n"
        ));
        for (sign, lines) in [("-", engine_only), ("+", drawn_only)] {
            for said in lines {
                for line in said.lines() {
                    drawn_differs.push_str(&format!("  {sign} {}\n", line.trim_start()));
                }
            }
        }
    }
    let checked = Checked {
        program: &program,
        sources,
        report,
    };
    let (mut how, mut kinds) = crate::against_marks(&program, &checked)?;
    let library = runner::real(&runner::library());
    for diagnostic in checked.report.diagnostics() {
        // An error of the library a program rests on is the library's.
        let (file, _) = checked.marked_at(diagnostic.place);
        if file.starts_with(&library) {
            kinds.retain(|kind| *kind != format!("reported {}", diagnostic.code));
            kinds.push(format!("library: {}", diagnostic.code));
        }
    }
    for unsaid in checked.report.unsaid() {
        let (file, line) = checked.marked_at(unsaid.place);
        let of_library = file.starts_with(&library);
        let file = file.file_name().unwrap_or_default().to_string_lossy();
        let (kind, what) = (unsaid.why.kind(), unsaid.why.what());
        how.push_str(&format!("  {file}, line {line}: {kind}: {what}\n"));
        // A run that stopped is counted by why, up to what it holds.
        let what = what.split([':', '(', '{']).next().unwrap_or(what).trim();
        let whose = if of_library { "library: " } else { "" };
        kinds.push(format!("{whose}{kind}: {what}"));
    }
    if !drawn_differs.is_empty() {
        how.push_str(&drawn_differs);
        kinds.push("says otherwise in a drawn order".to_owned());
    }
    Ok(Found { how, kinds })
}

/// What a report says, each diagnostic and each finding no diagnostic
/// says in its text form, so that two reports are compared by what they
/// say.
fn said(sources: &Sources, report: &luminus_cli::Report) -> Vec<String> {
    let mut said = Vec::new();
    for diagnostic in report.diagnostics() {
        let mut written = String::new();
        runner::write(sources, diagnostic, &mut written);
        said.push(written);
    }
    for unsaid in report.unsaid() {
        let source = luminus_diagnostics::Sources::source(sources, unsaid.place.file);
        let line = source.line_column(unsaid.place.start).line;
        let file = Path::new(source.path)
            .file_name()
            .unwrap_or_default()
            .to_string_lossy();
        said.push(format!(
            "{file}, line {line}: {}: {}",
            unsaid.why.kind(),
            unsaid.why.what()
        ));
    }
    said
}

/// What the check of the library found wrong, each written `FILE, line
/// N` and its way, a tab between, as a program's ways are counted: a code
/// reported, or what no code says by its kind and name; then how many
/// blocks did not stand with nothing said of their own.
fn failures(sources: &Sources, base: &Base) -> Vec<String> {
    let at = |place: luminus_diagnostics::Location| {
        let source = luminus_diagnostics::Sources::source(sources, place.file);
        let line = source.line_column(place.start).line;
        let file = Path::new(source.path)
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned();
        (file, line)
    };
    let (diagnostics, unsaid, resting) = base.wrong();
    let mut found: Vec<((String, u32), String)> = Vec::new();
    for diagnostic in &diagnostics {
        found.push((at(diagnostic.place), format!("{}", diagnostic.code)));
    }
    for unsaid in &unsaid {
        let (kind, what) = (unsaid.why.kind(), unsaid.why.what());
        let what = what.split([':', '(', '{']).next().unwrap_or(what).trim();
        found.push((at(unsaid.place), format!("{kind}: {what}")));
    }
    found.sort();
    found.dedup();
    let mut written: Vec<String> = found
        .into_iter()
        .map(|((file, line), way)| format!("{file}, line {line}\t{way}"))
        .collect();
    written.push(format!(
        "resting\t{resting} blocks rest on another that did not stand"
    ));
    written
}
