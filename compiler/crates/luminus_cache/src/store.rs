//! The store: values kept under keys on the disk, shared by the threads
//! of a run and by runs at once, under a limit in bytes.
//!
//! One SQLite database in write-ahead-log mode (sqlite.org/wal.html), a
//! row a value: its key, the digest of its bytes, the steps it cost, the
//! times it was taken, its worth (`worth.rs`) and its bytes. The rows of
//! a key are found by an index on the key and the digest, and the value
//! to let go first by an index on the worth. A connection is taken from a
//! pool for the length of one operation, so threads read at once and no
//! lock is held across the work of a check.
//!
//! What can go wrong is told so:
//!
//! - A write is one transaction, so a crash in the middle leaves the
//!   value whole or absent, and a tail of the log torn by a crash fails
//!   the checksum of its frames and is not replayed. Two writers of one
//!   key each write a whole row; one value written twice is one row.
//! - Every read hashes the bytes and compares them with the digest written
//!   beside them, and the key read with the key asked. Bytes changed on
//!   the disk fail that and are a miss (`Miss::Damaged`), and the row is
//!   deleted at the next write.
//! - The file is named for the format of the store, and holds the
//!   application id and the format in its header. A file at that name
//!   whose header says another thing is not opened (`Closed::Foreign`).
//! - A full disk, a store deleted under a run, a lock not had in time:
//!   SQLite answers an error, the transaction rolls back, and the read is
//!   a miss (`Miss::Unreadable`) or the write did not happen
//!   (`Dropped::Unwritable`).
//!
//! No function here panics on what it reads, and none reports a failure
//! to whoever asked but as a miss or a write that did not happen.
//!
//! The limit bounds the pages of the database in use, which is what the
//! store holds on the disk with its indexes: a write past it lets values
//! go, least worth first, until the pages in use are under the limit
//! again. The file is at most the limit and the last value written; the
//! log beside it is SQLite's, checkpointed every thousand pages.
//!
//! Cost, in the pages of the database a B-tree search reads, which is
//! the depth of the tree, log to a base of about a hundred of the values
//! held, and never a scan:
//!
//! - `read`: one search of the index of keys, and the pages of the
//!   values of that key; it copies and hashes the bytes of those values
//!   once, and writes nothing.
//! - `write`: one transaction: a search for the value, one insertion, the
//!   values of its key past `VALUES_PER_KEY` let go, then one search of
//!   the index of worth and one deletion for each value let go for space.
//!   It hashes and copies the bytes written once.
//! - `hit`: nothing on the disk; the hits are written at the next write
//!   and when the store is dropped, one search and one update each.

use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Duration;

use rusqlite::{Connection, OpenFlags, OptionalExtension, TransactionBehavior};

use crate::key::{Content, Key, Steps, Value};
use crate::worth::worth;

/// The format of the store: its schema and what each column holds. It
/// names the file, so a store of another format is never opened.
// tidy(constant): a mark: the format of the store and the id of its file
const FORMAT: i32 = 1;

/// The application id SQLite keeps in the header of the file: "LMNC".
// tidy(constant): a mark: the format of the store and the id of its file
const APPLICATION: i32 = 0x4c4d_4e43;

/// How long a connection waits for the lock of another writer before the
/// write is dropped.
// tidy(constant): a limit of the store, which only drops: how long a write waits for the lock, and
// the values a key keeps. A write dropped or a value let go is a miss later, and the asker does the
// work; no answer depends on either
const WAIT_MILLISECONDS: u64 = 2000;

/// The values one key holds at most. A read gives them all and its asker
/// verifies each in turn, so a key holds a short list; a write past it
/// lets the least worth of the key go.
// tidy(constant): a limit of the store, which only drops: how long a write waits for the lock, and
// the values a key keeps. A write dropped or a value let go is a miss later, and the asker does the
// work; no answer depends on either
const VALUES_PER_KEY: i64 = 8;

const SCHEMA: &str = "
CREATE TABLE value (
    key BLOB NOT NULL,
    content BLOB NOT NULL,
    cost INTEGER NOT NULL,
    hits INTEGER NOT NULL,
    worth INTEGER NOT NULL,
    bytes BLOB NOT NULL
);
CREATE UNIQUE INDEX value_by_key ON value (key, content);
CREATE INDEX value_by_worth ON value (worth);
CREATE TABLE clock (worth INTEGER NOT NULL);
INSERT INTO clock VALUES (0);
";

pub(crate) const READ: &str =
    "SELECT rowid, key, content, cost, bytes FROM value WHERE key = ?1 ORDER BY worth DESC, rowid";
const HELD: &str = "SELECT rowid FROM value WHERE key = ?1 AND content = ?2";
const TAKEN: &str =
    "SELECT rowid, cost, hits, length(bytes) FROM value WHERE key = ?1 AND content = ?2";
const TAKE: &str = "UPDATE value SET hits = ?2, worth = ?3 WHERE rowid = ?1";
const FORGET: &str = "DELETE FROM value WHERE rowid = ?1 AND content = ?2";
const INSERT: &str =
    "INSERT INTO value (key, content, cost, hits, worth, bytes) VALUES (?1, ?2, ?3, 1, ?4, ?5)";
const CROWDED: &str =
    "SELECT rowid FROM value WHERE key = ?1 ORDER BY worth DESC, rowid LIMIT -1 OFFSET ?2";
pub(crate) const LEAST: &str = "SELECT rowid, worth FROM value ORDER BY worth, rowid LIMIT 1";
pub(crate) const DELETE: &str = "DELETE FROM value WHERE rowid = ?1";
const EXISTS: &str = "SELECT 1 FROM value WHERE rowid = ?1";
const CLOCK: &str = "SELECT worth FROM clock";
const SET_CLOCK: &str = "UPDATE clock SET worth = ?1";
pub(crate) const USED: &str = "SELECT (page_count - freelist_count) * page_size \
     FROM pragma_page_count(), pragma_freelist_count(), pragma_page_size()";

/// What a read found.
#[derive(Debug)]
pub enum Read {
    Found(Found),
    Missed(Miss),
}

/// The values kept under a key, at least one, the most worth first.
#[derive(Debug)]
pub struct Found(Vec<Value>);

impl Found {
    pub fn values(&self) -> &[Value] {
        &self.0
    }

    pub fn into_values(self) -> Vec<Value> {
        self.0
    }
}

/// Why a read found nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Miss {
    /// Nothing is kept under the key.
    Absent,
    /// What is kept under the key is not what was written.
    Damaged,
    /// The store could not be read: it is gone, locked or broken.
    Unreadable,
}

/// What a write did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Written {
    /// The value is kept.
    Kept,
    /// The key held the value already.
    Held,
    Dropped(Dropped),
}

/// Why a write did not happen.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dropped {
    /// The value alone is more than the limit.
    Larger,
    /// The value was worth less than all the store keeps.
    Crowded,
    /// The store could not be written: the disk is full, the store is
    /// gone, or the lock was not had in time.
    Unwritable,
}

/// Why a store was not opened.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Closed {
    /// The folder or the file could not be made or read.
    Unreachable,
    /// The file at the place of the store is not a store of this format.
    Foreign,
}

/// What a test makes go wrong in the store.
#[cfg(test)]
#[derive(Clone, Copy, Default)]
pub(crate) struct Trial {
    /// The pages the database may grow to, past which SQLite answers as
    /// it does to a full disk.
    pub(crate) pages_at_most: Option<u32>,
    /// The process ends at once inside the transaction of a write.
    pub(crate) crash_in_write: bool,
}

/// A row changed at the next write.
enum Pending {
    /// A value taken, by its key and its digest.
    Taken(Key, Content),
    /// A row whose bytes are not what was written, by its id and the
    /// digest read in it, so that a row written since under the same id
    /// is not the one forgotten.
    Damaged(i64, Vec<u8>),
}

/// Values under keys on the disk.
pub struct Store {
    path: PathBuf,
    limit: u64,
    idle: Mutex<Vec<Connection>>,
    pending: Mutex<Vec<Pending>>,
    #[cfg(test)]
    trial: Trial,
}

impl Store {
    /// The store in `folder`, made if there is none, kept under `limit`
    /// bytes by each write of this run.
    pub fn open(folder: &Path, limit: u64) -> Result<Store, Closed> {
        Store::opened(
            folder,
            limit,
            #[cfg(test)]
            Trial::default(),
        )
    }

    #[cfg(test)]
    pub(crate) fn open_for_trial(folder: &Path, limit: u64, trial: Trial) -> Result<Store, Closed> {
        Store::opened(folder, limit, trial)
    }

    fn opened(folder: &Path, limit: u64, #[cfg(test)] trial: Trial) -> Result<Store, Closed> {
        std::fs::create_dir_all(folder).map_err(|_| Closed::Unreachable)?;
        let store = Store {
            path: folder.join(format!("store-{FORMAT}.sqlite")),
            limit,
            idle: Mutex::new(Vec::new()),
            pending: Mutex::new(Vec::new()),
            #[cfg(test)]
            trial,
        };
        let made = store
            .connect()
            .and_then(|mut connection| Ok((made(&mut connection)?, connection)));
        let connection = match made {
            Ok((true, connection)) => connection,
            Ok((false, _)) => return Err(Closed::Foreign),
            Err(error) if error.sqlite_error_code() == Some(rusqlite::ErrorCode::NotADatabase) => {
                return Err(Closed::Foreign);
            }
            Err(_) => return Err(Closed::Unreachable),
        };
        store.give_back(connection);
        Ok(store)
    }

    /// The values kept under `key`, the most worth first, or why there
    /// are none.
    pub fn read(&self, key: &Key) -> Read {
        let rows = self.with(|connection| {
            let mut statement = connection.prepare_cached(READ)?;
            let rows = statement.query_map([key.as_bytes()], |row| {
                Ok((
                    row.get::<_, i64>(0)?,
                    row.get::<_, Vec<u8>>(1)?,
                    row.get::<_, Vec<u8>>(2)?,
                    row.get::<_, i64>(3)?,
                    row.get::<_, Vec<u8>>(4)?,
                ))
            })?;
            rows.collect::<rusqlite::Result<Vec<_>>>()
        });
        let Ok(rows) = rows else {
            return Read::Missed(Miss::Unreadable);
        };
        let mut values = Vec::with_capacity(rows.len());
        let mut damaged = false;
        for (row, read_key, content, cost, bytes) in rows {
            let digest = <[u8; 32]>::try_from(content.as_slice()).map(Content);
            let value = match (Key::read(&read_key), digest) {
                (Some(read_key), Ok(digest)) if read_key == *key => {
                    let cost = Steps::new(cost.max(0).unsigned_abs());
                    Value::verified(*key, digest, cost, bytes.into_boxed_slice())
                }
                _ => None,
            };
            match value {
                Some(value) => values.push(value),
                None => {
                    damaged = true;
                    self.note(Pending::Damaged(row, content));
                }
            }
        }
        match (values.is_empty(), damaged) {
            (false, _) => Read::Found(Found(values)),
            (true, true) => Read::Missed(Miss::Damaged),
            (true, false) => Read::Missed(Miss::Absent),
        }
    }

    /// Keeps `bytes` under `key`, as having cost `cost` to make, unless
    /// it is worth less than all the store keeps.
    pub fn write(&self, key: &Key, bytes: &[u8], cost: Steps) -> Written {
        if bytes.len() as u64 > self.limit {
            return Written::Dropped(Dropped::Larger);
        }
        let content = Content::of(bytes);
        let pending = std::mem::take(&mut *lock(&self.pending));
        #[cfg(test)]
        let crash = self.trial.crash_in_write;
        let limit = self.limit;
        let written = self.with(|connection| {
            let transaction =
                connection.transaction_with_behavior(TransactionBehavior::Immediate)?;
            settle(&transaction, &pending)?;
            let held = transaction
                .prepare_cached(HELD)?
                .query_row((key.as_bytes(), &content.0), |_| Ok(()))
                .optional()?;
            if held.is_some() {
                transaction.commit()?;
                return Ok(Written::Held);
            }
            let mut clock: i64 = transaction
                .prepare_cached(CLOCK)?
                .query_row([], |row| row.get(0))?;
            let cost_held = i64::try_from(cost.count()).unwrap_or(i64::MAX);
            let worth = worth(clock, 1, cost, bytes.len());
            transaction.prepare_cached(INSERT)?.execute((
                key.as_bytes(),
                &content.0,
                cost_held,
                worth,
                bytes,
            ))?;
            let row = transaction.last_insert_rowid();
            let crowded: Vec<i64> = transaction
                .prepare_cached(CROWDED)?
                .query_map((key.as_bytes(), VALUES_PER_KEY), |row| row.get(0))?
                .collect::<rusqlite::Result<_>>()?;
            for crowded in crowded {
                transaction.prepare_cached(DELETE)?.execute([crowded])?;
            }
            while used(&transaction)? > limit {
                let least = transaction
                    .prepare_cached(LEAST)?
                    .query_row([], |row| Ok((row.get::<_, i64>(0)?, row.get::<_, i64>(1)?)))
                    .optional()?;
                let Some((least, its_worth)) = least else {
                    break;
                };
                transaction.prepare_cached(DELETE)?.execute([least])?;
                clock = clock.max(its_worth);
            }
            transaction.prepare_cached(SET_CLOCK)?.execute([clock])?;
            let kept = transaction
                .prepare_cached(EXISTS)?
                .query_row([row], |_| Ok(()))
                .optional()?
                .is_some();
            #[cfg(test)]
            if crash {
                std::process::abort();
            }
            transaction.commit()?;
            Ok(if kept {
                Written::Kept
            } else {
                Written::Dropped(Dropped::Crowded)
            })
        });
        written.unwrap_or(Written::Dropped(Dropped::Unwritable))
    }

    /// Says that `value` was taken: its asker verified it and used it in
    /// place of the work. It is then worth more, from the next write.
    pub fn hit(&self, value: &Value) {
        self.note(Pending::Taken(value.key(), value.content()));
    }

    fn note(&self, pending: Pending) {
        lock(&self.pending).push(pending);
    }

    /// Runs `work` on a connection of the pool, or on a new one.
    fn with<T>(
        &self,
        work: impl FnOnce(&mut Connection) -> rusqlite::Result<T>,
    ) -> rusqlite::Result<T> {
        let idle = lock(&self.idle).pop();
        let mut connection = match idle {
            Some(connection) => connection,
            None => self.connect()?,
        };
        let answer = work(&mut connection);
        self.give_back(connection);
        answer
    }

    fn give_back(&self, connection: Connection) {
        lock(&self.idle).push(connection);
    }

    fn connect(&self) -> rusqlite::Result<Connection> {
        let connection = connect(&self.path)?;
        #[cfg(test)]
        if let Some(pages) = self.trial.pages_at_most {
            connection.query_row(&format!("PRAGMA max_page_count = {pages}"), [], |_| Ok(()))?;
        }
        Ok(connection)
    }

    /// The file of the store.
    #[cfg(test)]
    pub(crate) fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for Store {
    fn drop(&mut self) {
        let pending = std::mem::take(&mut *lock(&self.pending));
        if pending.is_empty() {
            return;
        }
        let _ = self.with(|connection| {
            let transaction =
                connection.transaction_with_behavior(TransactionBehavior::Immediate)?;
            settle(&transaction, &pending)?;
            transaction.commit()
        });
    }
}

/// A connection to the database at `path`, made if there is none.
pub(crate) fn connect(path: &Path) -> rusqlite::Result<Connection> {
    let connection = Connection::open_with_flags(
        path,
        OpenFlags::SQLITE_OPEN_READ_WRITE
            | OpenFlags::SQLITE_OPEN_CREATE
            | OpenFlags::SQLITE_OPEN_NO_MUTEX,
    )?;
    connection.busy_timeout(Duration::from_millis(WAIT_MILLISECONDS))?;
    connection.pragma_update(None, "synchronous", "NORMAL")?;
    connection.pragma_update(None, "cell_size_check", true)?;
    connection.pragma_update(None, "trusted_schema", false)?;
    Ok(connection)
}

/// Whether the database is a store of this format, after making it one
/// if it is empty.
fn made(connection: &mut Connection) -> rusqlite::Result<bool> {
    match identity(connection)? {
        Identity::Store => return Ok(true),
        Identity::Other => return Ok(false),
        Identity::Empty => {}
    }
    let mode: String = connection.query_row("PRAGMA journal_mode = WAL", [], |row| row.get(0))?;
    if !mode.eq_ignore_ascii_case("wal") {
        return Ok(false);
    }
    let transaction = connection.transaction_with_behavior(TransactionBehavior::Immediate)?;
    match identity(&transaction)? {
        Identity::Store => return Ok(true),
        Identity::Other => return Ok(false),
        Identity::Empty => {}
    }
    transaction.execute_batch(SCHEMA)?;
    transaction.pragma_update(None, "application_id", APPLICATION)?;
    transaction.pragma_update(None, "user_version", FORMAT)?;
    transaction.commit()?;
    Ok(true)
}

enum Identity {
    Store,
    Empty,
    Other,
}

fn identity(connection: &Connection) -> rusqlite::Result<Identity> {
    let application: i32 = connection.query_row("PRAGMA application_id", [], |row| row.get(0))?;
    let format: i32 = connection.query_row("PRAGMA user_version", [], |row| row.get(0))?;
    let tables: i64 =
        connection.query_row("SELECT count(*) FROM sqlite_schema", [], |row| row.get(0))?;
    Ok(match (application, format, tables) {
        (APPLICATION, FORMAT, _) => Identity::Store,
        (0, 0, 0) => Identity::Empty,
        _ => Identity::Other,
    })
}

/// The bytes of the pages of the database in use.
fn used(connection: &Connection) -> rusqlite::Result<u64> {
    let used: i64 = connection
        .prepare_cached(USED)?
        .query_row([], |row| row.get(0))?;
    Ok(used.max(0).unsigned_abs())
}

/// Writes the hits and forgets the damaged values noted since the last
/// write.
fn settle(connection: &Connection, pending: &[Pending]) -> rusqlite::Result<()> {
    if pending.is_empty() {
        return Ok(());
    }
    let clock: i64 = connection
        .prepare_cached(CLOCK)?
        .query_row([], |row| row.get(0))?;
    for pending in pending {
        match pending {
            Pending::Taken(key, content) => {
                let taken = connection
                    .prepare_cached(TAKEN)?
                    .query_row((key.as_bytes(), &content.0), |row| {
                        Ok((
                            row.get::<_, i64>(0)?,
                            row.get::<_, i64>(1)?,
                            row.get::<_, i64>(2)?,
                            row.get::<_, i64>(3)?,
                        ))
                    })
                    .optional()?;
                let Some((row, cost, hits, bytes)) = taken else {
                    continue;
                };
                let hits = hits.max(0).unsigned_abs().saturating_add(1);
                let cost = Steps::new(cost.max(0).unsigned_abs());
                let bytes = usize::try_from(bytes.max(0)).unwrap_or(usize::MAX);
                let worth = worth(clock, hits, cost, bytes);
                let hits = i64::try_from(hits).unwrap_or(i64::MAX);
                connection
                    .prepare_cached(TAKE)?
                    .execute((row, hits, worth))?;
            }
            Pending::Damaged(row, content) => {
                connection.prepare_cached(FORGET)?.execute((row, content))?;
            }
        }
    }
    Ok(())
}

fn lock<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    mutex
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
}
