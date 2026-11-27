//! The record of each block (`luminus_records`), over every block the
//! base of the library and the programs of `tests/` elaborate: written
//! as bytes, taken back in the run that made it, and admitted by the
//! kernel as the block elaborated was, giving what it gave.

mod runner;

use std::sync::{Arc, Mutex};

use luminus_cli::{Base, Elaborating, Sources, check_observed};
use luminus_elaborator::{Elaborated, Gives, Stands};
use luminus_kernel::{Limits, Part};
use luminus_records::{Hashes, Naming, Refused, Scope};
use luminus_structures::Map;
use luminus_terms::Digest;

/// The parts a rule reads of a member.
const PARTS: [Part; 5] = [
    Part::Kind,
    Part::Type,
    Part::Body,
    Part::Constructors,
    Part::Acts,
];

/// What the records of a run came to.
#[derive(Default)]
struct Tally {
    written: usize,
    refused: Map<String, usize>,
    /// The blocks read back that differ from the block elaborated, each
    /// with why.
    wrong: Vec<String>,
    /// The hash of each part of each member of each block recorded, by
    /// its module, the number of the block there, the member and the
    /// part.
    parts: Map<(String, usize, usize, Part), Digest>,
    /// How many blocks of each module were seen.
    blocks: Map<String, usize>,
    /// The pairs of a node and a start hashed, and the structures and
    /// sites of the blocks hashed.
    hashed: usize,
    held: usize,
}

/// Writes the record of a block elaborated, takes it back, and notes
/// where what it gives differs.
fn round_trip(seen: &Elaborating<'_>, naming: &mut Naming, tally: &mut Tally) {
    let scope = Scope {
        names: seen.names,
        program: seen.program,
    };
    let bytes = match luminus_records::write(seen.elaborated, naming, scope) {
        Ok(bytes) => bytes,
        Err(refused) => {
            *tally.refused.entry(format!("{refused:?}")).or_insert(0) += 1;
            if refused == Refused::Unnamed {
                tally.wrong.push(format!(
                    "{}: a block it names has no name",
                    seen.names.module_name()
                ));
            }
            return;
        }
    };
    tally.written += 1;
    let mut kernel = seen.kernel.beside();
    let taken = match luminus_records::take(&bytes, naming, scope, &mut kernel) {
        Ok(taken) => taken,
        Err(miss) => {
            tally
                .wrong
                .push(format!("{}: not taken: {miss:?}", seen.names.module_name()));
            return;
        }
    };
    if let Some(why) = differs(seen.elaborated, &taken) {
        tally
            .wrong
            .push(format!("{}: {why}", seen.names.module_name()));
    }
    let module = seen.names.module_name().to_owned();
    let number = *tally.blocks.entry(module.clone()).or_insert(0);
    *tally.blocks.entry(module.clone()).or_insert(0) += 1;
    // Each part hashes alike in the block and in its copy read back.
    let (Some(block), Some(again)) = (&seen.elaborated.block, &taken.block) else {
        return;
    };
    let mut hashes = Hashes::new();
    for member in block.members() {
        for part in PARTS {
            let one = hashes.part(block, member, part, naming, scope);
            let other = hashes.part(again, member, part, naming, scope);
            if one != other || one.is_none() {
                tally.wrong.push(format!(
                    "{module}: {part:?} of {member:?} hashes otherwise read back"
                ));
            }
            if let Some(digest) = one {
                tally
                    .parts
                    .insert((module.clone(), number, member.index(), part), digest);
            }
        }
    }
    tally.hashed += hashes.hashed(block);
    tally.held += block.structures() + block.sites_laid_out();
}

/// Where a block taken from its record gives otherwise than the block
/// elaborated, the first difference.
fn differs(elaborated: &Elaborated, taken: &Elaborated) -> Option<String> {
    let (Some(block), Some(again)) = (&elaborated.block, &taken.block) else {
        return Some("no block".to_owned());
    };
    if block.shape() != again.shape() {
        return Some("the block read back is of another shape".to_owned());
    }
    if elaborated.shapes.len() != taken.shapes.len()
        || elaborated
            .shapes
            .iter()
            .zip(&taken.shapes)
            .any(|(one, other)| !Arc::ptr_eq(one, other))
    {
        return Some("the shapes set apart".to_owned());
    }
    let exports = |elaborated: &Elaborated| -> Vec<String> {
        elaborated
            .exports
            .iter()
            .map(|export| {
                let gives = match &export.gives {
                    Gives::Own(member) => format!("own {member:?}"),
                    Gives::Alias(Stands::Member(block, member)) => {
                        format!("alias {:p} {member:?}", Arc::as_ptr(block))
                    }
                    Gives::Alias(Stands::Module(module)) => format!("module {}", module.name()),
                    Gives::Alias(Stands::Failed(failure)) => format!("failed {failure:?}"),
                };
                format!(
                    "{} {} {} {gives}",
                    export.name, export.statement, export.public
                )
            })
            .collect()
    };
    if exports(elaborated) != exports(taken) {
        return Some("the exports".to_owned());
    }
    let types = |elaborated: &Elaborated, own: &Arc<luminus_terms::Block>| -> Vec<String> {
        elaborated
            .types
            .iter()
            .map(|(of, former, constructors)| {
                let of = if Arc::ptr_eq(of, own) {
                    "own".to_owned()
                } else {
                    format!("{:p}", Arc::as_ptr(of))
                };
                format!("{of} {former:?} {constructors:?}")
            })
            .collect()
    };
    if types(elaborated, block) != types(taken, again) {
        return Some("the types".to_owned());
    }
    if elaborated.places != taken.places {
        return Some("the places".to_owned());
    }
    if elaborated.roles != taken.roles {
        return Some("the roles".to_owned());
    }
    if elaborated.instances != taken.instances {
        return Some("the instances".to_owned());
    }
    let symbols = |elaborated: &Elaborated| -> Vec<String> {
        elaborated
            .symbols
            .iter()
            .map(|symbol| format!("{symbol:?}"))
            .collect()
    };
    if symbols(elaborated) != symbols(taken) {
        return Some("the externals".to_owned());
    }
    None
}

/// The observer of a run: each block's record, with one naming for the
/// run.
fn observing(tally: &Mutex<(Naming, Tally)>) -> impl Fn(Elaborating<'_>) + Sync + '_ {
    move |seen| {
        let mut held = tally.lock().expect("no record panics");
        let (naming, tally) = &mut *held;
        round_trip(&seen, naming, tally);
    }
}

#[test]
fn every_block_is_its_record_read_back() {
    let roots = [(runner::LIBRARY.to_owned(), runner::library())];
    let library =
        Sources::load(&roots, &[], &Map::default(), 1).expect("the library of the tests is read");
    let base_tally = Mutex::new((Naming::new(), Tally::default()));
    let (base, _) = Base::observed(&library, Limits::default(), Some(&observing(&base_tally)));
    let (_, base_tally) = base_tally.into_inner().expect("no record panics");
    // A second run of the base hashes each part as the first did.
    let again = Mutex::new((Naming::new(), Tally::default()));
    let _ = Base::observed(&library, Limits::default(), Some(&observing(&again)));
    let (_, again) = again.into_inner().expect("no record panics");
    assert_eq!(base_tally.parts.len(), again.parts.len());
    let differing = base_tally
        .parts
        .iter()
        .filter(|(key, digest)| again.parts.get(*key) != Some(*digest))
        .count();
    assert_eq!(differing, 0, "parts hashed otherwise in another run");
    assert!(
        base_tally.hashed <= base_tally.held,
        "the parts of a block hash {} pairs of a node and a start, past its {} structures \
         and sites",
        base_tally.hashed,
        base_tally.held
    );
    eprintln!(
        "the base: {} parts hashed alike in two runs, {} nodes and starts hashed of {} \
         structures and sites",
        base_tally.parts.len(),
        base_tally.hashed,
        base_tally.held
    );
    let mut all = base_tally;
    for (name, path) in runner::programs(&[]) {
        if name.starts_with("syntax/") {
            continue;
        }
        let program = runner::Program::new(&name, &path).expect("a program of the tests");
        let Ok(sources) = program.sources(&Map::default()) else {
            continue;
        };
        let tally = Mutex::new((Naming::new(), Tally::default()));
        let _ = check_observed(&sources, &base.kernel(), &base, &observing(&tally));
        let (_, tally) = tally.into_inner().expect("no record panics");
        all.written += tally.written;
        all.hashed += tally.hashed;
        all.held += tally.held;
        for (refused, count) in tally.refused {
            *all.refused.entry(refused).or_insert(0) += count;
        }
        all.wrong.extend(
            tally
                .wrong
                .into_iter()
                .map(|wrong| format!("{name}: {wrong}")),
        );
    }
    eprintln!(
        "records written and taken back: {}; refused: {:?}",
        all.written, all.refused
    );
    assert!(
        all.wrong.is_empty(),
        "{} blocks read back differ:\n{}",
        all.wrong.len(),
        all.wrong[..all.wrong.len().min(30)].join("\n")
    );
}
