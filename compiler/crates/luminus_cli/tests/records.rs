//! The record of each block (`luminus_records`), over every block the
//! base of the library and the programs of `tests/` elaborate: written
//! as bytes, taken back in the run that made it, and admitted by the
//! kernel as the block elaborated was, giving what it gave.

mod runner;

use std::sync::{Arc, Mutex};

use luminus_cli::{Base, Elaborating, Sources, available_threads, check_observed};
use luminus_elaborator::{Elaborated, Gives, Stands};
use luminus_kernel::{Limits, Part};
use luminus_records::{Hashes, Keyed, Naming, Refused, Scope};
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
    /// The bytes of the records, and of the blocks they hold.
    record_bytes: usize,
    block_bytes: usize,
    /// How many reads of each kind.
    kinds: Map<&'static str, usize>,
    /// The steps the blocks recorded took to elaborate, and the reads and
    /// the nodes and starts hashed to verify their records in a run that
    /// hashed nothing before.
    steps: u64,
    reads: usize,
    verify_hashed: usize,
    /// How many blocks have each key.
    keys: Map<[u8; 32], usize>,
}

/// The identity of the compiler the keys of the tests are made with.
const COMPILER: &[u8] = b"the compiler of the tests";

/// The key of a block seen, made in the scope it was elaborated in.
fn keyed(seen: &Elaborating<'_>, naming: &mut Naming, hashes: &mut Hashes) -> Keyed {
    let scope = Scope {
        names: seen.names,
        program: seen.program,
    };
    luminus_records::key(
        seen.statements,
        seen.source,
        scope,
        Limits::default(),
        COMPILER,
        naming,
        hashes,
    )
}

/// Writes the record of a block elaborated, takes it back, and notes
/// where what it gives differs.
fn round_trip(seen: &Elaborating<'_>, naming: &mut Naming, tally: &mut Tally) {
    let scope = Scope {
        names: seen.names,
        program: seen.program,
    };
    let mut hashes = Hashes::new();
    let keyed = keyed(seen, naming, &mut hashes);
    *tally.keys.entry(*keyed.key.as_bytes()).or_insert(0) += 1;
    let bytes = match luminus_records::write(seen.elaborated, &keyed, naming, scope, &mut hashes) {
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
    // The reads hold in the run that made them; a verification costs
    // the reads, and the parts it hashes in a run that hashed none.
    let mut fresh = Hashes::new();
    let holding = match luminus_records::verify(&bytes, &keyed, naming, scope, &mut fresh) {
        Ok(holding) => holding,
        Err(unheld) => {
            tally.wrong.push(format!(
                "{}: its reads do not hold in its own run: {unheld:?}",
                seen.names.module_name()
            ));
            return;
        }
    };
    tally.verify_hashed += fresh.nodes_hashed();
    let kinds = luminus_records::read_kinds(&bytes).expect("a record written is read");
    tally.reads += kinds.len();
    for kind in kinds {
        *tally.kinds.entry(kind).or_insert(0) += 1;
    }
    tally.record_bytes += bytes.len();
    tally.steps += seen.elaborated.steps;
    if let Some(block) = seen.elaborated.block() {
        tally.block_bytes += block.to_bytes(|_, _| 0).len();
    }
    let mut kernel = seen.kernel.beside();
    let taken = match luminus_records::take(holding, naming, &mut kernel) {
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
    let (Some(block), Some(again)) = (seen.elaborated.block(), taken.block()) else {
        return;
    };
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
    let (Some(block), Some(again)) = (elaborated.block(), taken.block()) else {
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
    let library = Sources::load(
        &roots,
        &[],
        &Map::default(),
        runner::TARGET,
        available_threads(),
    )
    .expect("the library of the tests is read");
    let base_tally = Mutex::new((Naming::new(), Tally::default()));
    let (base, _) = Base::observed(
        &library,
        Limits::default(),
        None,
        Some(&observing(&base_tally)),
    );
    let (_, base_tally) = base_tally.into_inner().expect("no record panics");
    // A second run of the base hashes each part as the first did.
    let again = Mutex::new((Naming::new(), Tally::default()));
    let _ = Base::observed(&library, Limits::default(), None, Some(&observing(&again)));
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
    let shared = base_tally.keys.values().filter(|&&count| count > 1).count();
    let sharing: usize = base_tally.keys.values().filter(|&&count| count > 1).sum();
    eprintln!(
        "the base: {} blocks under {} keys; {} keys are shared, by {} blocks",
        base_tally.keys.values().sum::<usize>(),
        base_tally.keys.len(),
        shared,
        sharing
    );
    eprintln!(
        "the base: {} records of {} bytes, holding blocks of {} bytes; {} reads, {:?}; \
         {} steps of elaboration saved against {} reads and {} nodes and starts hashed \
         to verify",
        base_tally.written,
        base_tally.record_bytes,
        base_tally.block_bytes,
        base_tally.reads,
        base_tally.kinds,
        base_tally.steps,
        base_tally.reads,
        base_tally.verify_hashed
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

/// The program of the test of the cutoff, with the body of `one` and
/// the name of the parameter of `Sized` given.
fn counting(one: &str, parameter: &str) -> String {
    format!(
        "Count = type {{ Zero, More(less: Self) }};\n\
         one: Count = {one};\n\
         named: Count = one;\n\
         Sized = type ({parameter}: Count) {{ Make }};\n\
         fixed: Sized(.More(.Zero)) = .Make;\n\
         read: Sized(one) = fixed;\n"
    )
}

/// Checks a program of one file over the base, and gives each block it
/// elaborated with what the observer made of it, by the first name the
/// block exports.
fn each_block(
    folder: &std::path::Path,
    text: &str,
    made: impl Fn(&Elaborating<'_>, &mut Naming, &mut Hashes) -> Option<Vec<u8>> + Sync,
) -> Map<String, Option<Vec<u8>>> {
    std::fs::create_dir_all(folder).expect("a folder for the test");
    let file = folder.join("counting.lus");
    std::fs::write(&file, text).expect("the program is written");
    let roots = [(runner::LIBRARY.to_owned(), runner::library())];
    let sources = Sources::load(
        &roots,
        &[file],
        &Map::default(),
        runner::TARGET,
        available_threads(),
    )
    .expect("the program is read");
    let base = runner::base(Limits::default());
    let found = Mutex::new((Naming::new(), Hashes::new(), Map::default()));
    let observer = |seen: Elaborating<'_>| {
        let mut held = found.lock().expect("no record panics");
        let (naming, hashes, found) = &mut *held;
        let Some(name) = seen
            .elaborated
            .exports
            .first()
            .map(|export| export.name.clone())
        else {
            return;
        };
        if seen.names.module_name().ends_with("counting.lus") {
            let made = made(&seen, naming, hashes);
            found.insert(name, made);
        }
    };
    let _ = check_observed(&sources, &base.kernel(), &base, &observer);
    found.into_inner().expect("no record panics").2
}

/// The records of each block of the program of the cutoff as first
/// written, verified in a run of the program written otherwise: by the
/// first name each block exports, whether its record still holds.
fn still_holding(changed: &str) -> Map<String, bool> {
    // The program is one module in both runs, in a folder of the test's
    // own: the tests run side by side.
    static TESTS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let test = TESTS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let folder =
        std::env::temp_dir().join(format!("luminus-records-{}-{test}", std::process::id()));
    let records = each_block(
        &folder,
        &counting(".More(.Zero)", "size"),
        |seen, naming, hashes| {
            let scope = Scope {
                names: seen.names,
                program: seen.program,
            };
            let keyed = keyed(seen, naming, hashes);
            luminus_records::write(seen.elaborated, &keyed, naming, scope, hashes).ok()
        },
    );
    let records: Map<String, Vec<u8>> = records
        .into_iter()
        .map(|(name, bytes)| {
            let bytes = bytes.unwrap_or_else(|| panic!("{name} has a record"));
            (name, bytes)
        })
        .collect();
    let verified = each_block(&folder, changed, |seen, naming, hashes| {
        let name = seen.elaborated.exports.first()?.name.clone();
        let scope = Scope {
            names: seen.names,
            program: seen.program,
        };
        let keyed = keyed(seen, naming, hashes);
        let held = luminus_records::verify(records.get(&name)?, &keyed, naming, scope, hashes);
        Some(vec![u8::from(held.is_ok())])
    });
    let _ = std::fs::remove_dir_all(&folder);
    verified
        .into_iter()
        .map(|(name, held)| (name, held == Some(vec![1])))
        .collect()
}

#[test]
fn a_body_changed_drops_the_records_that_read_it_and_no_other() {
    // `one` keeps its type and changes its body: `named` reads its type,
    // `read` unfolds it, and the others read nothing of it.
    let holding = still_holding(&counting(".More(.More(.Zero))", "size"));
    for name in ["Count", "named", "Sized", "fixed"] {
        assert!(holding[name], "the record of {name} holds");
    }
    assert!(
        !holding["read"],
        "the record of `read`, which unfolded `one`, holds"
    );
}

#[test]
fn a_parameter_renamed_drops_the_records_that_read_its_type() {
    // The parameter of `Sized` is part of its type: `fixed` and `read`
    // read that type, and `named` does not.
    let holding = still_holding(&counting(".More(.Zero)", "count"));
    for name in ["Count", "one", "named"] {
        assert!(holding[name], "the record of {name} holds");
    }
    for name in ["fixed", "read"] {
        assert!(
            !holding[name],
            "the record of {name}, which read the type of `Sized`, holds"
        );
    }
}

#[test]
fn a_key_names_no_member_and_holds_its_interfaces() {
    // Each key by the first name its block exports, the block named in
    // the program as first written.
    // The programs are one module, one after another in one folder.
    let folder = std::env::temp_dir().join(format!("luminus-keys-{}", std::process::id()));
    let keys = |text: &str| -> Map<String, Vec<u8>> {
        let found = each_block(&folder, text, |seen, naming, hashes| {
            Some(keyed(seen, naming, hashes).key.as_bytes().to_vec())
        });
        found
            .into_iter()
            .map(|(name, key)| (name.replace("uno", "one"), key.expect("a key")))
            .collect()
    };
    let first = keys(&counting(".More(.Zero)", "size"));
    // A body changed: no key changes but that of the block changed.
    let body = keys(&counting(".More(.More(.Zero))", "size"));
    // A definition renamed, and each user writing the new name.
    let renamed = keys(&counting(".More(.Zero)", "size").replace("one", "uno"));
    // A parameter renamed: who mentions its `type` has another key.
    let parameter = keys(&counting(".More(.Zero)", "count"));
    for name in ["named", "fixed", "read"] {
        assert_eq!(
            first[name], body[name],
            "the key of {name} after a body changed"
        );
        assert_eq!(
            first[name], renamed[name],
            "the key of {name} after a rename"
        );
    }
    assert_ne!(first["one"], body["one"], "the key of the block changed");
    for name in ["fixed", "read"] {
        assert_ne!(
            first[name], parameter[name],
            "the key of {name} after a parameter renamed"
        );
    }
    assert_eq!(
        first["named"], parameter["named"],
        "the key of named mentions no `Sized`"
    );
    let _ = std::fs::remove_dir_all(&folder);
}

/// A store of records of a test's own, in a folder made for it.
fn store(name: &str) -> (std::path::PathBuf, Arc<luminus_cli::Records>) {
    let folder =
        std::env::temp_dir().join(format!("luminus-records-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    let records = luminus_cli::Records::open(&folder).expect("the records open");
    (folder, Arc::new(records))
}

#[test]
fn a_block_moved_in_its_file_is_taken_where_it_stands_now() {
    let (folder, records) = store("moved");
    let roots = [(runner::LIBRARY.to_owned(), runner::library())];
    let library = Sources::load(
        &roots,
        &[],
        &Map::default(),
        runner::TARGET,
        available_threads(),
    )
    .expect("the library of the tests is read");
    let (base, _) = Base::new(&library, Limits::default(), Some(Arc::clone(&records)));
    let program = folder.join("program");
    std::fs::create_dir_all(&program).expect("a folder for the program");
    let file = program.join("moved.lus");
    let check = |text: &str, base: &Base| {
        std::fs::write(&file, text).expect("the program is written");
        let sources = Sources::load(
            &roots,
            std::slice::from_ref(&file),
            &Map::default(),
            runner::TARGET,
            available_threads(),
        )
        .expect("the program is read");
        let report = base.check(&sources);
        let codes: Vec<_> = report
            .diagnostics()
            .iter()
            .map(|diagnostic| (diagnostic.code, diagnostic.place.start))
            .collect();
        codes
    };
    let first = "Count = type { Zero, More(less: Self) };\n\
                 left: Count = .Zero;\n\
                 right: Count = .Zero;\n\
                 one: Count = .More(.Zero);\n";
    assert_eq!(check(first, &base), Vec::new());
    // `one` moves up, and `two`, new, reads it from below: `one` keeps
    // its key and is taken, and its name stands where it is now.
    let moved = "Count = type { Zero, More(less: Self) };\n\
                 one: Count = .More(.Zero);\n\
                 two: Count = one;\n";
    let taken = records.counts().taken;
    assert_eq!(check(moved, &base), Vec::new());
    assert!(
        records.counts().taken >= taken + 2,
        "`Count` and `one` are taken where they stand now"
    );
    // And a run with no record says the same of it.
    let (plain, _) = Base::new(&library, Limits::default(), None);
    assert_eq!(check(moved, &plain), Vec::new());
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn the_base_checked_again_takes_every_record_it_wrote() {
    let (folder, records) = store("again");
    let roots = [(runner::LIBRARY.to_owned(), runner::library())];
    let library = Sources::load(
        &roots,
        &[],
        &Map::default(),
        runner::TARGET,
        available_threads(),
    )
    .expect("the library of the tests is read");
    let (_, cold) = Base::new(&library, Limits::default(), Some(Arc::clone(&records)));
    let after_cold = records.counts();
    let (_, warm) = Base::new(&library, Limits::default(), Some(Arc::clone(&records)));
    let after_warm = records.counts();
    eprint!("the base cold:\n{after_cold}the base cold, then warm:\n{after_warm}");
    let written = after_cold.written.values().sum::<usize>();
    assert_eq!(
        after_warm.taken - after_cold.taken,
        written,
        "a warm run takes each record the cold one wrote"
    );
    assert_eq!(after_cold.taken, 0, "a cold run takes nothing");
    assert_eq!(warm.diagnostics(), cold.diagnostics());
    assert_eq!(warm.not_checked(), cold.not_checked());
    let _ = std::fs::remove_dir_all(&folder);
}

/// The records a check under the switch of records off holds against
/// its elaboration and those that part from it, the records made by a
/// check of `first` and then, once `between` ran, by `second` on one
/// thread, in the order of its files: each a set of paths under these
/// roots.
fn held_against(
    name: &str,
    roots: &[(String, std::path::PathBuf)],
    first: &[std::path::PathBuf],
    between: impl FnOnce(),
    second: &[std::path::PathBuf],
) -> (usize, Vec<String>) {
    let (folder, records) = store(name);
    let library = Sources::load(
        &roots[..1],
        &[],
        &Map::default(),
        runner::TARGET,
        available_threads(),
    )
    .expect("the library of the tests is read");
    let check = |limits: Limits, paths: &[std::path::PathBuf], threads: usize| {
        let (base, _) = Base::new(&library, limits, Some(Arc::clone(&records)));
        let sources = Sources::load(roots, paths, &Map::default(), runner::TARGET, threads)
            .expect("the program is read");
        assert_eq!(base.check(&sources).diagnostics(), &[]);
    };
    check(Limits::default(), first, available_threads());
    between();
    let mut no_record = Limits::default();
    no_record.tuning.shortcuts.records = false;
    check(no_record, second, 1);
    let counts = records.counts();
    let _ = std::fs::remove_dir_all(&folder);
    (counts.held_against, counts.parted)
}

/// A program of tests, written in a folder of its own.
fn written(name: &str, text: &str) -> std::path::PathBuf {
    let folder =
        std::env::temp_dir().join(format!("luminus-program-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&folder).expect("a folder for the program");
    let file = folder.join(format!("{name}.lus"));
    std::fs::write(&file, text).expect("the program is written");
    file
}

/// Two modules that do not reach each other write a `type` alike, and
/// are one shape (`tests/modules/shapes`). The block of `app.right` is
/// elaborated once in a run where `app.left` is not, and once in a run
/// on one thread, which checks `app.left` first: a file reads nothing of
/// a module it does not reach, so the record of the first holds in the
/// second and is what the second elaborates.
#[test]
fn a_shape_written_by_a_module_not_reached_reads_nothing_of_it() {
    let shapes = runner::tests().join("modules/shapes");
    let roots = [
        (runner::LIBRARY.to_owned(), runner::library()),
        ("app".to_owned(), shapes.join("app")),
    ];
    let alone = written("right_alone", "(Right) = app.right;\n");
    let (held, parted) = held_against(
        "shapes",
        &roots,
        std::slice::from_ref(&alone),
        || {},
        &[shapes.join("main.lus")],
    );
    let _ = std::fs::remove_dir_all(alone.parent().expect("a folder"));
    assert!(held > 0, "a record of `app.right` holds");
    assert_eq!(parted, Vec::<String>::new());
}

/// `one_type_of_kinds` reads the type of `kinds`, and two bodies of
/// `kinds` that give one type state other ranks of its levels
/// (`tests/levels/variance.lus`). The ranks the block of
/// `one_type_of_kinds` states then differ, which the kernel finds again
/// when it admits the block, and its words do not: the record of one
/// holds in the other and is what it elaborates.
#[test]
fn a_record_holds_whatever_ranks_the_blocks_it_reads_state() {
    let roots = [(runner::LIBRARY.to_owned(), runner::library())];
    let program = |body: &str| {
        format!(
            "Natural = type {{ Zero, Successor(predecessor: Self) }};\n\
             List = type (T: Type) {{ Nil, Prepend(head: T, tail: Self(T)) }};\n\
             same = ghost function (T: Type, first: T, second: T) -> T {{ first }};\n\
             kinds: List(Type) = .Prepend(head = {body}, tail = .Nil);\n\
             more_kinds: List(Type) = .Prepend(head = Type, tail = .Nil);\n\
             one_type_of_kinds = same(List(Type), kinds, more_kinds);\n"
        )
    };
    let file = written("ranks", &program("Natural"));
    let rewrite = || std::fs::write(&file, program("List(Type)")).expect("the program is written");
    let paths = std::slice::from_ref(&file);
    let (held, parted) = held_against("ranks", &roots, paths, rewrite, paths);
    let _ = std::fs::remove_dir_all(file.parent().expect("a folder"));
    assert!(held > 0, "the record of `one_type_of_kinds` holds");
    assert_eq!(parted, Vec::<String>::new());
}
