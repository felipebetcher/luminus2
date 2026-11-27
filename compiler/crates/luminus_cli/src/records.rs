//! What a run keeps of its blocks for the next, and takes from the runs
//! before: the record of a block (`luminus_records`) in the store of its
//! caller (`luminus_cache`).
//!
//! Before a block is elaborated its key is made, in the scope it would be
//! elaborated in, and the store read. The values under the key are
//! verified in order, and the first that holds is taken: its block is
//! shown to the kernel on the thread that would have elaborated it, and
//! what it gives the module is what elaborating would have given. A
//! value that does not hold, or that the kernel does not admit, is
//! passed over; with none taken, the block is elaborated, and a block
//! elaborated that may have a record gets one, with the steps its
//! elaboration took. A miss of any kind elaborates, and a write that is
//! dropped is a miss for the next run: no answer depends on what the
//! store held.
//!
//! With the switch of records off (`Shortcuts::records`), no record is
//! taken: the block is elaborated, and the record of what that gives
//! must be the bytes of each value of its key that holds, whichever a
//! run would meet first. Where it is not, the run says
//! LUS9003 at the block, with the first read where the two part
//! (`luminus_records::parting`): the elaboration read something no read
//! of the record asks, between that read and the one before.
//!
//! The record of a block is found again only by a compiler that would
//! write the same one, so the key holds the identity of the compiler:
//! the BLAKE3 hash of the bytes of the executable that runs, made once a
//! process. That is how sccache keys the work of a compiler, by the hash
//! of the compiler's file, where Cargo keys by the version `rustc`
//! states, which a build of the compiler under work does not change. So
//! every build, and every build of a test, is a compiler of its own, and
//! none takes the record of another. A process pays for it once: the
//! bytes of its executable read and hashed.
//!
//! What the threads of a run share is the store, the identity and the
//! counts. What each thread holds is a `Memo`, the names of the shapes
//! (`Naming`) and the hashes of the parts (`Hashes`) of the blocks it
//! asked, neither `Sync`: a file takes one from the run's pool for its
//! blocks and gives it back, so a run makes as many as it has threads
//! at once, and each is a memo of facts of the run, right for any file
//! of it. Two threads that write the record of one block write it whole
//! each: the store keeps one row for one value, and two values under one
//! key as two, each verified by whoever reads them.
//!
//! Time: for each block, its key (O(its tokens) and the interfaces it
//! mentions), one read of the store, and for each value read its reads
//! asked again; for a block taken, its words read back and the kernel's
//! walk, which a block elaborated is walked by too.

use std::io::Read as _;
use std::path::Path;
use std::sync::{Mutex, OnceLock};

use luminus_cache::{Closed, Key, Read, Steps, Store, Written};
use luminus_elaborator::{BlockSource, Elaborated};
use luminus_kernel::{Kernel, Limits};
use luminus_records::{Hashes, Keyed, Naming, Scope, Unheld};
use luminus_structures::Map;
use luminus_syntax::Statement;

/// The bytes the store of a run keeps at most.
const LIMIT: u64 = 1 << 30;

/// The records of the runs of a caller: a store in a folder it gives,
/// and what the runs over it took and wrote.
pub struct Records {
    store: Store,
    compiler: [u8; 32],
    counts: Mutex<Counts>,
}

/// Why a store of records was not opened.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unopened {
    Closed(Closed),
    /// The executable that runs could not be read, so the compiler has no
    /// identity.
    NoIdentity,
}

/// What the runs over a store took and wrote, counted as each block is.
#[derive(Clone, Default, Debug)]
pub struct Counts {
    /// The blocks taken from a record.
    pub taken: usize,
    /// The blocks elaborated, and by why no record was taken, how many
    /// and the steps their elaboration took: why the first value under
    /// its key did not hold, or why the key held none.
    pub elaborated: usize,
    pub missed: Map<String, (usize, u64)>,
    /// The blocks elaborated whose record held, and that were elaborated
    /// to hold the record against, with the switch of records off; and
    /// where the two parted, each block by its module and its first
    /// statement with the first read where they part. A run says each
    /// as LUS9003 too, which a report shows only of a file it names.
    pub held_against: usize,
    pub parted: Vec<String>,
    /// The blocks elaborated that have no record, by why, with the steps
    /// their elaboration took.
    pub refused: Map<String, (usize, u64)>,
    /// What each write of a record did.
    pub written: Map<String, usize>,
    pub bytes_written: u64,
    /// The steps of elaboration the blocks taken cost when they were
    /// elaborated, and those of the blocks elaborated.
    pub steps_saved: u64,
    pub steps_elaborated: u64,
    /// What verifying cost, of the records taken and of those passed
    /// over: the reads asked again, and the pairs of a node and a start
    /// hashed for the parts they read.
    pub reads_asked: u64,
    pub nodes_hashed: u64,
    /// The bytes of the executable hashed for the identity of the
    /// compiler, once a process.
    pub identity_bytes: u64,
}

/// One more of a kind, which cost these steps.
fn tally(kinds: &mut Map<String, (usize, u64)>, kind: String, steps: u64) {
    let (count, spent) = kinds.entry(kind).or_insert((0, 0));
    *count += 1;
    *spent += steps;
}

impl std::fmt::Display for Counts {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        writeln!(
            formatter,
            "blocks taken {}, elaborated {}; steps saved {} against {} reads asked and {} \
             nodes hashed to verify; steps elaborated {}",
            self.taken,
            self.elaborated,
            self.steps_saved,
            self.reads_asked,
            self.nodes_hashed,
            self.steps_elaborated
        )?;
        writeln!(formatter, "missed: {:?}", self.missed)?;
        writeln!(formatter, "no record: {:?}", self.refused)?;
        writeln!(
            formatter,
            "written: {:?}, {} bytes; held against an elaboration {}, parted {:?}; \
             identity of {} bytes",
            self.written, self.bytes_written, self.held_against, self.parted, self.identity_bytes
        )
    }
}

/// The identity of the compiler that runs, and the bytes it hashed: the
/// BLAKE3 hash of its executable, read once a process. None where the
/// executable cannot be read.
fn identity() -> Option<([u8; 32], u64)> {
    static IDENTITY: OnceLock<Option<([u8; 32], u64)>> = OnceLock::new();
    *IDENTITY.get_or_init(|| {
        let mut file = std::fs::File::open(std::env::current_exe().ok()?).ok()?;
        let mut hasher = Key::hasher();
        hasher.update(b"the executable of the compiler");
        let mut buffer = vec![0; 1 << 16];
        let mut read = 0;
        loop {
            let count = file.read(&mut buffer).ok()?;
            if count == 0 {
                break;
            }
            hasher.update(&buffer[..count]);
            read += count as u64;
        }
        Some((*hasher.finish().as_bytes(), read))
    })
}

impl Records {
    /// The records in `folder`, made if there are none, kept by the
    /// compiler that runs.
    ///
    /// # Errors
    ///
    /// Where the store cannot be opened, or the compiler has no identity
    /// (`Unopened`): a run with no store keeps no record.
    pub fn open(folder: &Path) -> Result<Self, Unopened> {
        let (compiler, identity_bytes) = identity().ok_or(Unopened::NoIdentity)?;
        let store = Store::open(folder, LIMIT).map_err(Unopened::Closed)?;
        Ok(Self {
            store,
            compiler,
            counts: Mutex::new(Counts {
                identity_bytes,
                ..Counts::default()
            }),
        })
    }

    /// What the runs over the store took and wrote so far.
    #[must_use]
    pub fn counts(&self) -> Counts {
        self.counts.lock().expect("no count panics").clone()
    }

    fn count(&self, change: impl FnOnce(&mut Counts)) {
        change(&mut self.counts.lock().expect("no count panics"));
    }
}

/// The names of the shapes and the hashes of the parts a thread asked:
/// facts of the run, held by one file at a time.
#[derive(Default)]
struct Memo {
    naming: Naming,
    hashes: Hashes,
}

/// The memos of a run, each held by one file at a time.
#[derive(Default)]
pub(crate) struct Memos(Mutex<Vec<Memo>>);

/// What a file reads and writes of the records, with a memo of the run
/// it gives back when it is done.
pub(crate) struct Keeping<'r> {
    records: &'r Records,
    memos: &'r Memos,
    memo: Memo,
}

/// What looking a block up found: the block taken, or its key and why
/// none was, with the bytes of the records that hold where the switch of
/// records is off.
pub(crate) enum Looked {
    Taken(Box<Elaborated>),
    Missed(Missed),
}

pub(crate) struct Missed {
    keyed: Keyed,
    why: String,
    /// The records that hold, to hold against the elaboration.
    held: Vec<Vec<u8>>,
}

impl<'r> Keeping<'r> {
    pub(crate) fn new(records: &'r Records, memos: &'r Memos) -> Self {
        let memo = memos
            .0
            .lock()
            .expect("no memo panics")
            .pop()
            .unwrap_or_default();
        Self {
            records,
            memos,
            memo,
        }
    }

    /// The record of a block that holds in the scope it would be
    /// elaborated in, taken and admitted; or its key, and why none was.
    pub(crate) fn look(
        &mut self,
        statements: &[Statement<'_>],
        source: &BlockSource,
        scope: Scope<'_>,
        limits: Limits,
        kernel: &mut Kernel,
    ) -> Looked {
        let Memo { naming, hashes } = &mut self.memo;
        let keyed = luminus_records::key(
            statements,
            source,
            scope,
            limits,
            &self.records.compiler,
            naming,
            hashes,
        );
        let values = match self.records.store.read(&keyed.key) {
            Read::Found(found) => found.into_values(),
            Read::Missed(miss) => {
                return Looked::Missed(Missed {
                    keyed,
                    why: format!("no value under the key: {miss:?}"),
                    held: Vec::new(),
                });
            }
        };
        /// A value that holds, taken with what it cost to make; or those
        /// that hold, to hold against an elaboration.
        enum Holds {
            Taken(Box<Elaborated>, Steps),
            Against(Vec<Vec<u8>>),
        }
        let mut why = None;
        let (mut reads, before) = (0, hashes.nodes_hashed());
        let mut found = None;
        let mut against = Vec::new();
        for value in &values {
            let holding =
                match luminus_records::verify(value.bytes(), &keyed, naming, scope, hashes) {
                    Ok(holding) => holding,
                    Err(unheld) => {
                        why.get_or_insert_with(|| match unheld {
                            Unheld::Changed { kind, .. } => format!("a read differed: {kind}"),
                            other => format!("{other:?}"),
                        });
                        continue;
                    }
                };
            reads += holding.reads();
            if !limits.tuning.shortcuts.records {
                against.push(value.bytes().to_vec());
                continue;
            }
            match luminus_records::take(holding, naming, kernel) {
                Ok(taken) => {
                    self.records.store.hit(value);
                    found = Some(Holds::Taken(Box::new(taken), value.cost()));
                    break;
                }
                Err(miss) => {
                    why.get_or_insert_with(|| format!("not taken: {miss:?}"));
                }
            }
        }
        if !against.is_empty() {
            found = Some(Holds::Against(against));
        }
        let hashed = (hashes.nodes_hashed() - before) as u64;
        self.records.count(|counts| {
            counts.reads_asked += reads as u64;
            counts.nodes_hashed += hashed;
            match &found {
                Some(Holds::Taken(_, cost)) => {
                    counts.taken += 1;
                    counts.steps_saved += cost.count();
                }
                Some(Holds::Against(_)) => counts.held_against += 1,
                None => {}
            }
        });
        match found {
            Some(Holds::Taken(taken, _)) => Looked::Taken(taken),
            Some(Holds::Against(held)) => Looked::Missed(Missed {
                keyed,
                why: "held against an elaboration".to_owned(),
                held,
            }),
            None => Looked::Missed(Missed {
                keyed,
                why: why.unwrap_or_default(),
                held: Vec::new(),
            }),
        }
    }

    /// Writes the record of a block elaborated in the scope it was keyed
    /// in, where it may have one; and where a record held, where the
    /// record of the elaboration parts from it.
    pub(crate) fn keep(
        &mut self,
        elaborated: &Elaborated,
        missed: Missed,
        scope: Scope<'_>,
    ) -> Option<String> {
        let Missed { keyed, why, held } = missed;
        let keyed = &keyed;
        let Memo { naming, hashes } = &mut self.memo;
        let made = luminus_records::write(elaborated, keyed, naming, scope, hashes);
        let written = made.as_ref().map(|bytes| {
            let cost = Steps::new(elaborated.steps);
            (
                bytes.len(),
                self.records.store.write(&keyed.key, bytes, cost),
            )
        });
        let parted = match &made {
            _ if held.is_empty() => None,
            Ok(made) => held
                .iter()
                .find_map(|held| luminus_records::parting(held, made))
                .map(|parting| parting.to_string()),
            Err(refused) => Some(format!(
                "the elaboration has no record ({refused:?}) where one held"
            )),
        };
        let module = scope.names.module_name();
        self.records.count(|counts| {
            counts.elaborated += 1;
            counts.steps_elaborated += elaborated.steps;
            if let Some(parted) = &parted {
                let first = keyed.first_statement();
                counts.parted.push(format!(
                    "`{module}`, the block of statement {first}: {parted}"
                ));
            }
            tally(&mut counts.missed, why, elaborated.steps);
            match written {
                Err(refused) => {
                    tally(
                        &mut counts.refused,
                        format!("{refused:?}"),
                        elaborated.steps,
                    );
                }
                Ok((length, written)) => {
                    let what = match written {
                        Written::Kept => "kept".to_owned(),
                        Written::Held => "held already".to_owned(),
                        Written::Dropped(dropped) => format!("dropped: {dropped:?}"),
                    };
                    if written == Written::Kept {
                        counts.bytes_written += length as u64;
                    }
                    *counts.written.entry(what).or_insert(0) += 1;
                }
            }
        });
        parted
    }
}

impl Drop for Keeping<'_> {
    fn drop(&mut self) {
        let memo = std::mem::take(&mut self.memo);
        self.memos.0.lock().expect("no memo panics").push(memo);
    }
}
