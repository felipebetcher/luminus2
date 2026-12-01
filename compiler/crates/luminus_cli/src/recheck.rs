//! The experiment of a second check (`scratchpad/specification/map/
//! recheck.json`): where `LUMINUS_RECHECK` names a file, each block
//! that stood is checked again from its frozen terms alone
//! (`luminus_rules::recheck_block`), and what the second check says of
//! each member is added to the file, a line of JSON for each block.
//! Without it nothing here runs.
//!
//! Time: the second check of each block, once. Space: the line of a
//! block.

use std::io::Write as _;
use std::sync::{Arc, Mutex, OnceLock};

use luminus_diagnostics::File;
use luminus_names::blocks::BlockSource;
use luminus_names::names::{CheckedBlock, Gives, Names, Program};
use luminus_rules::{Admissions, Limits, Region};
use luminus_syntax::Statement;

use crate::Sources;

/// The file the lines go to, where the experiment runs.
fn sink() -> Option<&'static Mutex<std::fs::File>> {
    static SINK: OnceLock<Option<Mutex<std::fs::File>>> = OnceLock::new();
    SINK.get_or_init(|| {
        let path = std::env::var_os("LUMINUS_RECHECK")?;
        let file = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .ok()?;
        Some(Mutex::new(file))
    })
    .as_ref()
}

/// Whether the experiment runs. O(1).
pub(crate) fn on() -> bool {
    sink().is_some()
}

/// What the first check of a block cost and said, for the line.
pub(crate) struct First<'a> {
    pub sources: &'a Sources,
    pub file: File,
    pub statements: &'a [Statement<'a>],
    pub source: &'a BlockSource,
    pub index: usize,
    pub steps: u64,
}

/// Checks a block again where it stood, and writes its line.
pub(crate) fn after_block(
    first: &First<'_>,
    checked: &CheckedBlock,
    (names, program): (&Names, &Program),
    limits: Limits,
    admissions: &Admissions,
) {
    let Some(sink) = sink() else {
        return;
    };
    let mut line = format!(
        "{{\"file\":{},\"module\":{},\"block\":{},\"statements\":{},\"line\":{},\"stood\":{},\"steps_first\":{}",
        quoted(first.sources.path(first.file)),
        quoted(first.sources.module(first.file)),
        first.index,
        first.source.statements.len(),
        line_of(first, first.source.statements[0], None),
        checked.stands(),
        first.steps,
    );
    line.push_str(&format!(",\"shapes\":{}", checked.shapes.len()));
    let admitted = match &checked.standing {
        luminus_names::names::Standing::Stands(Some(admitted)) => {
            Some(Arc::clone(admitted.block()))
        }
        _ => None,
    };
    if let Some(block) = admitted {
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            second(&block, (names, program), limits, admissions)
        }));
        match outcome {
            Ok((rechecked, steps)) => {
                line.push_str(&format!(",\"steps_second\":{steps}"));
                line.push_str(&format!(
                    ",\"end\":{},\"admission\":{},\"same_words\":{}",
                    optional(rechecked.end.as_deref()),
                    optional(rechecked.admission.as_deref()),
                    rechecked
                        .same_words
                        .map_or("null".to_owned(), |same| same.to_string()),
                ));
                line.push_str(&format!(
                    ",\"difference\":{}",
                    optional(rechecked.difference.as_deref())
                ));
                line.push_str(",\"members\":[");
                for (at, member) in rechecked.members.iter().enumerate() {
                    if at > 0 {
                        line.push(',');
                    }
                    let name = checked
                        .exports
                        .iter()
                        .find_map(|export| match export.gives {
                            Gives::Own(Some(own)) if own == member.member => {
                                Some(export.name.as_str())
                            }
                            _ => None,
                        });
                    let place = checked.places.get(member.member.index()).copied();
                    let at_line =
                        place.map_or(0, |place| line_of(first, place.statement, Some(place)));
                    line.push_str(&format!(
                        "{{\"member\":{},\"kind\":{},\"name\":{},\"line\":{},\"refused\":{}}}",
                        member.member.index(),
                        quoted(member.kind),
                        optional(name),
                        at_line,
                        optional(member.refused.as_deref()),
                    ));
                }
                line.push(']');
            }
            Err(panic) => {
                let message = panic
                    .downcast_ref::<&str>()
                    .map(|message| (*message).to_owned())
                    .or_else(|| panic.downcast_ref::<String>().cloned())
                    .unwrap_or_default();
                line.push_str(&format!(",\"panic\":{}", quoted(&message)));
            }
        }
    }
    line.push_str("}\n");
    let mut sink = sink.lock().expect("no line is written under a panic");
    let _ = sink.write_all(line.as_bytes());
}

/// The second check of a block, and the steps it took.
fn second(
    block: &Arc<luminus_rules::terms::Block>,
    (names, program): (&Names, &Program),
    limits: Limits,
    admissions: &Admissions,
) -> (luminus_rules::Rechecked, u64) {
    let in_force = luminus_rules::InForceForBlock {
        rules: names.rules_in_force(program),
        rows: names.rows_in_force(program),
    };
    let header = names.header();
    let elsewhere = block
        .imports()
        .map(|block| Arc::as_ptr(block) as usize)
        .filter(|address| !names.holds(*address))
        .filter_map(|address| {
            let module = program.home(address)?;
            let (height, name) = module.order();
            let place = module.names().order().get(&address).copied().unwrap_or(0);
            Some((address, ((height, Arc::<str>::from(name)), place)))
        })
        .collect();
    let lemmas = luminus_rules::Lemmas {
        file: names.rules(),
        beyond: program.rules(),
        module: (header.height, Arc::from(header.name.as_str())),
        file_blocks: names.order(),
        elsewhere,
    };
    let mut admissions = admissions.beside();
    let before = luminus_rules::steps_counted();
    let (rechecked, _) = luminus_rules::recheck_block(
        block,
        Region::new(),
        limits,
        in_force,
        &mut admissions,
        &lemmas,
    );
    (rechecked, luminus_rules::steps_counted() - before)
}

/// The line a statement, or a place in it, stands at in its file.
fn line_of(first: &First<'_>, statement: u32, place: Option<luminus_names::names::Place>) -> usize {
    let Some(written) = first.statements.get(statement as usize) else {
        return 0;
    };
    let start = match place {
        Some(place) => place.bytes(*written).start,
        None => written.node_bytes(written.root()).start,
    };
    let text = first.sources.tree(first.file).text();
    text.as_bytes()[..(start as usize).min(text.len())]
        .iter()
        .filter(|byte| **byte == b'\n')
        .count()
        + 1
}

fn optional(text: Option<&str>) -> String {
    text.map_or("null".to_owned(), quoted)
}

fn quoted(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for character in text.chars() {
        match character {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            character if (character as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", character as u32));
            }
            character => out.push(character),
        }
    }
    out.push('"');
    out
}
