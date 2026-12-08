//! The switch `twice`: each program is checked a second time, and the
//! two checks must give the same report and the same bytes for every
//! block. A record of a check (`scratchpad/cache/design.md`) is kept
//! only where a check gives one answer for its text and what it reaches,
//! whatever ran before it and on however many threads.
//!
//! The check as written runs over the base of the run, on every thread
//! the process has, the run serving one program at a time so that the
//! check takes them all. The second runs over a base of its own, read
//! and checked on one thread (`alone`), so each module of the library is
//! checked twice too, in another order. The two reports must hold the
//! same diagnostics and the same modules, and each module the same
//! blocks: each block's bytes (`Block::to_bytes`), each import written
//! as the module it is in, the place of its block there and its member,
//! and what it states of its levels, which the bytes do not write.
//! A block one check froze and the other did not is a parting too.
//!
//! A module of the library is compared once in the run, the first time
//! both checks hold it; a program's own modules each time.
//!
//! Time: two checks of each program, and O(the words of its blocks) to
//! compare them. Space: the bytes of one program's blocks, twice.

use std::fmt::Write;
use std::sync::{Arc, LazyLock, Mutex, OnceLock};

use luminus_cli::{Base, Frozen, Report, Sources};
use luminus_rules::Limits;
use luminus_rules::terms::{Block, Member};
use luminus_structures::{Map, Set};

use super::{LIBRARY, Program, TARGET, library, made_once};

/// What the run compared, and how many blocks parted.
#[derive(Default)]
struct Compared {
    modules: usize,
    blocks: usize,
    parted: usize,
    /// The modules of the library compared, by name.
    library: Set<String>,
}

static COMPARED: LazyLock<Mutex<Compared>> = LazyLock::new(Mutex::default);

/// The base of the default limits read and checked on one thread.
fn alone() -> Arc<Base> {
    static ALONE: OnceLock<Result<Arc<Base>, String>> = OnceLock::new();
    made_once(&ALONE, || {
        let roots = [(LIBRARY.to_owned(), library())];
        let sources = Sources::load(&roots, &[], &Map::default(), TARGET, 1)
            .expect("the library of the tests is read");
        Arc::new(Base::new(&sources, Limits::default()).0)
    })
}

/// Checks the program again, on one thread over a base of its own, and
/// says how the check parts from the one as written; empty where it
/// does not.
pub(crate) fn again(program: &Program, report: &Report) -> Result<String, String> {
    let sources = program.sources_on(&Map::default(), 1)?;
    let second = alone().check(&sources);
    let mut how = String::new();
    if second.diagnostics() != report.diagnostics() || second.not_checked() != report.not_checked()
    {
        how.push_str("  checked twice, the reports differ\n");
    }
    let first = written(report);
    let second = written(&second);
    let mut compared = COMPARED
        .lock()
        .expect("no comparison panics under the lock");
    for (name, blocks) in &first {
        let Some((_, other)) = second.iter().find(|(other, _)| other == name) else {
            writeln!(how, "  checked twice, only one check holds `{name}`").unwrap();
            continue;
        };
        if name.starts_with(&format!("{LIBRARY}.")) && !compared.library.insert(name.clone()) {
            continue;
        }
        compared.modules += 1;
        if blocks.len() != other.len() {
            writeln!(
                how,
                "  checked twice, `{name}` has {} blocks and {}",
                blocks.len(),
                other.len()
            )
            .unwrap();
            compared.parted += 1;
            continue;
        }
        for (place, (one, two)) in blocks.iter().zip(other).enumerate() {
            compared.blocks += 1;
            if let Some(parting) = parting(one.as_ref(), two.as_ref()) {
                compared.parted += 1;
                writeln!(
                    how,
                    "  checked twice, block {place} of `{name}` parts: {parting}"
                )
                .unwrap();
            }
        }
    }
    Ok(how)
}

/// What the run compared, said at its end.
pub(crate) fn said() -> String {
    let compared = COMPARED
        .lock()
        .expect("no comparison panics under the lock");
    format!(
        "twice: {} blocks of {} modules compared, {} of them of the library; {} parted\n",
        compared.blocks,
        compared.modules,
        compared.library.len(),
        compared.parted
    )
}

/// A block's bytes and its imports, each the module it is in, the place
/// of its block there and its member; and the block, for its levels.
type Written = (Vec<u8>, Vec<(String, usize, Member)>, Arc<Block>);

/// The bytes of each block of each module of a report, by module.
fn written(report: &Report) -> Vec<(String, Vec<Option<Written>>)> {
    let mut places: Map<usize, (String, usize)> = Map::default();
    for (name, frozen) in report.modules() {
        for (place, block) in frozen.iter().enumerate() {
            if let Some(block) = block {
                places.insert(Arc::as_ptr(block) as usize, (name.clone(), place));
            }
        }
    }
    let bytes = |block: &Arc<Block>| {
        let mut imports = Vec::new();
        let bytes = block.to_bytes(|imported, member| {
            let (module, place) = places
                .get(&(Arc::as_ptr(imported) as usize))
                .cloned()
                .unwrap_or_else(|| ("a block of no module of the run".to_owned(), 0));
            imports.push((module, place, member));
            imports.len() as u32 - 1
        });
        (bytes, imports, Arc::clone(block))
    };
    report
        .modules()
        .iter()
        .map(|(name, frozen): &(String, Frozen)| {
            (
                name.clone(),
                frozen
                    .iter()
                    .map(|block| block.as_ref().map(bytes))
                    .collect(),
            )
        })
        .collect()
}

/// How two writings of a block part: the first word that differs, or
/// the first import; none where they are the same.
fn parting(one: Option<&Written>, two: Option<&Written>) -> Option<String> {
    match (one, two) {
        (None, None) => None,
        (Some(_), None) | (None, Some(_)) => {
            Some("one check froze it and the other not".to_owned())
        }
        (Some((one, one_imports, one_block)), Some((two, two_imports, two_block))) => {
            if one != two {
                let word = one
                    .chunks(4)
                    .zip(two.chunks(4))
                    .position(|(one, two)| one != two)
                    .unwrap_or(one.len().min(two.len()) / 4);
                return Some(format!(
                    "{} and {} bytes, the first word that differs is word {word}",
                    one.len(),
                    two.len()
                ));
            }
            if one_block.levels() != two_block.levels() {
                return Some("the levels it states differ".to_owned());
            }
            let import = one_imports
                .iter()
                .zip(two_imports)
                .position(|(one, two)| one != two)?;
            Some(format!(
                "import {import} is {:?} and {:?}",
                one_imports[import], two_imports[import]
            ))
        }
    }
}
