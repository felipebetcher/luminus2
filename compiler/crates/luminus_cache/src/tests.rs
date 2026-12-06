//! The store against each way it could give what was not written, and
//! the bounds of its cost that can be counted.
//!
//! tidy(costless): the tests of the store

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use rusqlite::StatementStatus;

use crate::store::{self, Trial};
use crate::{Closed, Dropped, Key, Miss, Read, Steps, Store, Value, Written};

/// A folder of its own for a test, removed when the test ends.
struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Folder {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let number = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "luminus-cache-{}-{name}-{number}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        Folder(path)
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Bytes that stand for `seed`, `length` of them, each run the same.
fn bytes(seed: u64, length: usize) -> Vec<u8> {
    let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    (0..length)
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as u8
        })
        .collect()
}

fn key(number: u64) -> Key {
    Key::of(&number.to_le_bytes())
}

fn found(store: &Store, key: &Key) -> Vec<Vec<u8>> {
    match store.read(key) {
        Read::Found(found) => found
            .values()
            .iter()
            .map(|value| value.bytes().to_vec())
            .collect(),
        Read::Missed(_) => Vec::new(),
    }
}

// tidy(constant): the sizes of a test of the store
const MEGABYTE: u64 = 1 << 20;

#[test]
fn a_read_gives_what_was_written() {
    let folder = Folder::new("written");
    let store = Store::open(&folder.0, MEGABYTE).expect("the store opens");
    assert!(matches!(store.read(&key(1)), Read::Missed(Miss::Absent)));
    let first = bytes(1, 300);
    let second = bytes(2, 5000);
    assert_eq!(store.write(&key(1), &first, Steps::new(10)), Written::Kept);
    assert_eq!(store.write(&key(1), &second, Steps::new(10)), Written::Kept);
    assert_eq!(store.write(&key(1), &first, Steps::new(10)), Written::Held);
    assert_eq!(store.write(&key(2), &[], Steps::new(1)), Written::Kept);
    let mut read = found(&store, &key(1));
    read.sort();
    let mut written = vec![first.clone(), second];
    written.sort();
    assert_eq!(read, written);
    assert_eq!(found(&store, &key(2)), vec![Vec::<u8>::new()]);
    // A value says what its writer said it cost.
    match store.read(&key(2)) {
        Read::Found(values) => assert_eq!(values.values()[0].cost(), Steps::new(1)),
        Read::Missed(miss) => panic!("the value written is missed: {miss:?}"),
    }
    drop(store);
    let store = Store::open(&folder.0, MEGABYTE).expect("the store opens again");
    assert_eq!(found(&store, &key(1)).len(), 2);
    assert_eq!(
        store.write(&key(3), &bytes(3, 2 * MEGABYTE as usize), Steps::new(1)),
        Written::Dropped(Dropped::Larger)
    );
}

#[test]
fn a_key_holds_a_short_list() {
    let folder = Folder::new("short");
    let store = Store::open(&folder.0, MEGABYTE).expect("the store opens");
    for seed in 0..20 {
        store.write(&key(1), &bytes(seed, 100), Steps::new(seed + 1));
    }
    let read = found(&store, &key(1));
    assert_eq!(read.len(), 8);
    // The most worth first: the dearest written.
    assert_eq!(read[0], bytes(19, 100));
}

/// Changes one byte in each copy of `pattern` in the file at `path`, and
/// says how many there were. A page that a row moved out of keeps the
/// old bytes in its free space, so there may be more than one.
fn change_each(path: &Path, pattern: &[u8]) -> usize {
    let mut file = std::fs::read(path).expect("the file is read");
    let places: Vec<usize> = file
        .windows(pattern.len())
        .enumerate()
        .filter(|(_, window)| *window == pattern)
        .map(|(at, _)| at)
        .collect();
    for at in &places {
        file[at + pattern.len() / 2] ^= 0x40;
    }
    std::fs::write(path, &file).expect("the file is written");
    places.len()
}

#[test]
fn bytes_changed_on_the_disk_are_a_miss() {
    let folder = Folder::new("changed");
    let written = bytes(7, 2000);
    let path = {
        let store = Store::open(&folder.0, MEGABYTE).expect("the store opens");
        store.write(&key(7), &written, Steps::new(5));
        store.write(&key(8), &bytes(8, 2000), Steps::new(5));
        store.path().to_owned()
    };
    // The last connection closed, so the log is in the file.
    assert!(
        change_each(&path, &written[100..140]) > 0,
        "the value is in the file"
    );
    let store = Store::open(&folder.0, MEGABYTE).expect("the store opens");
    let read = store.read(&key(7));
    assert!(matches!(read, Read::Missed(Miss::Damaged)), "{read:?}");
    assert_eq!(found(&store, &key(8)), vec![bytes(8, 2000)]);
    // The next write forgets the damaged row.
    store.write(&key(9), &bytes(9, 10), Steps::new(1));
    assert!(matches!(store.read(&key(7)), Read::Missed(Miss::Absent)));
}

#[test]
fn no_change_of_one_byte_of_the_file_gives_bytes_not_written() {
    let folder = Folder::new("every-byte");
    let written: Vec<Vec<u8>> = (0..6).map(|seed| bytes(seed, 700)).collect();
    let path = {
        let store = Store::open(&folder.0, MEGABYTE).expect("the store opens");
        for (seed, value) in written.iter().enumerate() {
            store.write(&key(seed as u64), value, Steps::new(3));
        }
        store.path().to_owned()
    };
    let original = std::fs::read(&path).expect("the file is read");
    let trial = Folder::new("every-byte-trial");
    std::fs::create_dir_all(&trial.0).expect("the folder is made");
    let copy = trial.0.join(path.file_name().expect("a file name"));
    // Every byte of the first pages, where the header, the schema and the
    // roots are, then one byte in each stretch of the rest.
    let mut places: Vec<usize> = (0..original.len().min(1024)).collect();
    places.extend((1024..original.len()).step_by(97));
    for at in places {
        let mut file = original.clone();
        file[at] ^= 0xff;
        std::fs::write(&copy, &file).expect("the copy is written");
        let _ = std::fs::remove_file(trial.0.join("store-1.sqlite-wal"));
        let _ = std::fs::remove_file(trial.0.join("store-1.sqlite-shm"));
        let Ok(store) = Store::open(&trial.0, MEGABYTE) else {
            continue;
        };
        for (seed, value) in written.iter().enumerate() {
            for read in found(&store, &key(seed as u64)) {
                assert_eq!(&read, value, "a change at byte {at} gave bytes not written");
            }
        }
        // A write may not happen; it never fails.
        store.write(&key(99), &bytes(99, 50), Steps::new(1));
    }
}

#[test]
fn a_log_torn_by_a_crash_is_a_miss() {
    let folder = Folder::new("torn");
    let written: Vec<Vec<u8>> = (0..12).map(|seed| bytes(seed, 1500)).collect();
    let store = Store::open(&folder.0, MEGABYTE).expect("the store opens");
    for (seed, value) in written.iter().enumerate() {
        store.write(&key(seed as u64), value, Steps::new(2));
    }
    // The store is open, so the writes are in its log: copying the files
    // now is the disk as a crash at this moment leaves it.
    let path = store.path().to_owned();
    let database = std::fs::read(&path).expect("the file is read");
    let log = std::fs::read(path.with_extension("sqlite-wal")).expect("the log is read");
    assert!(log.len() > 4096, "the writes are in the log");
    let trial = Folder::new("torn-trial");
    std::fs::create_dir_all(&trial.0).expect("the folder is made");
    let copy = trial.0.join("store-1.sqlite");
    let mut partial = false;
    for length in (0..log.len()).step_by(509).chain([log.len()]) {
        let _ = std::fs::remove_file(trial.0.join("store-1.sqlite-shm"));
        std::fs::write(&copy, &database).expect("the copy is written");
        std::fs::write(copy.with_extension("sqlite-wal"), &log[..length])
            .expect("the log is written");
        let Ok(store) = Store::open(&trial.0, MEGABYTE) else {
            continue;
        };
        let mut whole = 0;
        for (seed, value) in written.iter().enumerate() {
            match store.read(&key(seed as u64)) {
                Read::Found(found) => {
                    assert_eq!(found.values().len(), 1);
                    assert_eq!(found.values()[0].bytes(), value.as_slice());
                    whole += 1;
                }
                Read::Missed(miss) => assert_eq!(miss, Miss::Absent),
            }
        }
        if length == log.len() {
            assert_eq!(whole, written.len());
        } else if 0 < whole && whole < written.len() {
            partial = true;
        }
    }
    assert!(partial, "some tail of the log held some of the writes");
}

/// The variable that tells a child of a test what to do, and where.
const CHILD: &str = "LUMINUS_CACHE_CHILD";

/// Runs the test `name` of this binary in a process of its own, with
/// `task` in its environment.
fn child(name: &str, task: &str) -> Command {
    let mut command = Command::new(std::env::current_exe().expect("the test binary is known"));
    command
        .args([name, "--exact", "--test-threads=1", "--quiet"])
        .env(CHILD, task);
    command
}

/// In a child: writes one value and ends inside the transaction of a
/// second. Run as a test of its own, it does nothing.
#[test]
fn child_that_crashes_in_a_write() {
    let Ok(task) = std::env::var(CHILD) else {
        return;
    };
    let Some(folder) = task.strip_prefix("crash:") else {
        return;
    };
    let folder = Path::new(folder);
    Store::open(folder, MEGABYTE)
        .expect("the store opens")
        .write(&key(1), &bytes(1, 3000), Steps::new(9));
    let trial = Trial {
        crash_in_write: true,
        ..Trial::default()
    };
    let store = Store::open_for_trial(folder, MEGABYTE, trial).expect("the store opens");
    store.write(&key(2), &bytes(2, 3000), Steps::new(9));
    unreachable!("the write ends the process");
}

#[test]
fn a_crash_inside_a_write_leaves_the_store_as_before() {
    let folder = Folder::new("crash");
    let status = child(
        "tests::child_that_crashes_in_a_write",
        &format!("crash:{}", folder.0.display()),
    )
    .stdout(std::process::Stdio::null())
    .stderr(std::process::Stdio::null())
    .status()
    .expect("the child runs");
    assert!(!status.success(), "the child ended inside its write");
    let store = Store::open(&folder.0, MEGABYTE).expect("the store opens");
    assert_eq!(found(&store, &key(1)), vec![bytes(1, 3000)]);
    assert!(matches!(store.read(&key(2)), Read::Missed(Miss::Absent)));
    assert_eq!(
        store.write(&key(2), &bytes(2, 3000), Steps::new(9)),
        Written::Kept
    );
    assert_eq!(found(&store, &key(2)), vec![bytes(2, 3000)]);
}

#[test]
fn a_store_of_another_format_is_not_opened() {
    let folder = Folder::new("foreign");
    std::fs::create_dir_all(&folder.0).expect("the folder is made");
    let path = folder.0.join("store-1.sqlite");
    // A store of a later format, at this format's name.
    {
        let connection = store::connect(&path).expect("a database is made");
        connection
            .execute_batch(
                "PRAGMA application_id = 1280134723; PRAGMA user_version = 2;
                 CREATE TABLE value (x);",
            )
            .expect("it is written");
    }
    let before = std::fs::read(&path).expect("the file is read");
    assert_eq!(
        Store::open(&folder.0, MEGABYTE).err(),
        Some(Closed::Foreign)
    );
    assert_eq!(std::fs::read(&path).expect("the file is read"), before);
    // A database of another program.
    std::fs::remove_file(&path).expect("the file is removed");
    {
        let connection = store::connect(&path).expect("a database is made");
        connection
            .execute_batch("CREATE TABLE value (x);")
            .expect("it is written");
    }
    assert_eq!(
        Store::open(&folder.0, MEGABYTE).err(),
        Some(Closed::Foreign)
    );
    // A file that is no database.
    std::fs::remove_file(&path).expect("the file is removed");
    std::fs::write(&path, bytes(5, 8192)).expect("the file is written");
    assert_eq!(
        Store::open(&folder.0, MEGABYTE).err(),
        Some(Closed::Foreign)
    );
    // A folder that cannot be made.
    let blocked = folder.0.join("a-file");
    std::fs::write(&blocked, b"").expect("the file is written");
    assert_eq!(
        Store::open(&blocked.join("store"), MEGABYTE).err(),
        Some(Closed::Unreachable)
    );
}

#[test]
fn a_full_disk_drops_the_write() {
    let folder = Folder::new("full");
    let pages = {
        let store = Store::open(&folder.0, MEGABYTE).expect("the store opens");
        store.write(&key(1), &bytes(1, 1000), Steps::new(4));
        let connection = store::connect(store.path()).expect("it connects");
        connection
            .query_row("PRAGMA page_count", [], |row| row.get::<_, u32>(0))
            .expect("the pages are counted")
    };
    let trial = Trial {
        pages_at_most: Some(pages + 2),
        ..Trial::default()
    };
    let store = Store::open_for_trial(&folder.0, MEGABYTE, trial).expect("the store opens");
    assert_eq!(
        store.write(&key(2), &bytes(2, 40_000), Steps::new(4)),
        Written::Dropped(Dropped::Unwritable)
    );
    assert!(matches!(store.read(&key(2)), Read::Missed(Miss::Absent)));
    assert_eq!(found(&store, &key(1)), vec![bytes(1, 1000)]);
    assert_eq!(
        store.write(&key(3), &bytes(3, 100), Steps::new(4)),
        Written::Kept
    );
}

#[test]
fn a_store_deleted_under_a_run_gives_only_what_was_written() {
    let folder = Folder::new("deleted");
    let store = Store::open(&folder.0, MEGABYTE).expect("the store opens");
    for seed in 0..4 {
        store.write(&key(seed), &bytes(seed, 900), Steps::new(2));
    }
    std::fs::remove_dir_all(&folder.0).expect("the store is deleted");
    for seed in 0..8 {
        store.write(&key(seed + 10), &bytes(seed + 10, 900), Steps::new(2));
        for read in found(&store, &key(seed)) {
            assert_eq!(read, bytes(seed, 900));
        }
    }
    drop(store);
    let store = Store::open(&folder.0, MEGABYTE).expect("a new store opens");
    assert!(matches!(store.read(&key(0)), Read::Missed(Miss::Absent)));
}

/// In a child: writes values of keys 0 to 31 that say which writer and
/// which round, `rounds` times.
#[test]
fn child_that_writes() {
    let Ok(task) = std::env::var(CHILD) else {
        return;
    };
    let Some(task) = task.strip_prefix("write:") else {
        return;
    };
    let (writer, folder) = task.split_once(':').expect("a writer and a folder");
    let writer: u64 = writer.parse().expect("a writer");
    let store = Store::open(Path::new(folder), 4 * MEGABYTE).expect("the store opens");
    write_and_read(&store, writer);
}

/// The value written under `key` by `writer` in `round`.
fn shared(key: u64, writer: u64, round: u64) -> Vec<u8> {
    bytes(
        key * 1_000_000 + writer * 1000 + round,
        500 + (key as usize * 37) % 3000,
    )
}

// tidy(constant): the sizes of a test of the store
const WRITERS: u64 = 8;
const ROUNDS: u64 = 20;

fn written_by_anyone(key: u64, value: &[u8]) -> bool {
    (0..WRITERS).any(|writer| (0..ROUNDS).any(|round| shared(key, writer, round) == value))
}

fn write_and_read(store: &Store, writer: u64) {
    for round in 0..ROUNDS {
        for number in 0..32 {
            store.write(
                &key(number),
                &shared(number, writer, round),
                Steps::new(round + 1),
            );
            if let Read::Found(found) = store.read(&key((number * 7 + round) % 32)) {
                for value in found.values() {
                    store.hit(value);
                }
            }
        }
    }
}

#[test]
fn threads_and_processes_share_a_store() {
    let folder = Folder::new("shared");
    let store = Store::open(&folder.0, 4 * MEGABYTE).expect("the store opens");
    let children: Vec<_> = (0..WRITERS / 2)
        .map(|writer| {
            child(
                "tests::child_that_writes",
                &format!("write:{writer}:{}", folder.0.display()),
            )
            .stdout(std::process::Stdio::null())
            .spawn()
            .expect("a child runs")
        })
        .collect();
    std::thread::scope(|scope| {
        for writer in WRITERS / 2..WRITERS {
            let store = &store;
            scope.spawn(move || write_and_read(store, writer));
        }
    });
    for mut child in children {
        assert!(child.wait().expect("the child ends").success());
    }
    for number in 0..32 {
        let read = found(&store, &key(number));
        assert!(!read.is_empty() && read.len() <= 8);
        for value in read {
            assert!(
                written_by_anyone(number, &value),
                "key {number} holds a mix"
            );
        }
    }
}

#[test]
fn the_store_keeps_under_its_limit() {
    let folder = Folder::new("limit");
    let limit = 256 * 1024;
    let store = Store::open(&folder.0, limit).expect("the store opens");
    let connection = store::connect(store.path()).expect("it connects");
    let used = || -> u64 {
        connection
            .query_row(store::USED, [], |row| row.get(0))
            .expect("the pages are counted")
    };
    let mut kept = 0;
    for seed in 0..600 {
        let length = 500 + (seed as usize * 131) % 6000;
        if store.write(&key(seed), &bytes(seed, length), Steps::new(1 + seed % 50)) == Written::Kept
        {
            kept += 1;
        }
        assert!(used() <= limit, "past the limit after the write of {seed}");
    }
    assert!(kept > 500);
    let file = std::fs::metadata(store.path())
        .expect("the file is there")
        .len();
    assert!(file <= limit + 7000 + 4 * 4096, "the file is {file} bytes");
    // The values fill most of the limit: the store did not let go of
    // much more than the space asked.
    let held: u64 = connection
        .query_row("SELECT sum(length(bytes)) FROM value", [], |row| row.get(0))
        .expect("the values are counted");
    assert!(held > limit / 2, "{held} bytes of values held");
}

#[test]
fn a_value_that_saves_more_is_kept_longer() {
    let folder = Folder::new("worth");
    let limit = 128 * 1024;
    let store = Store::open(&folder.0, limit).expect("the store opens");
    store.write(&key(1), &bytes(1, 4000), Steps::new(100));
    store.write(&key(2), &bytes(2, 4000), Steps::new(100));
    store.write(&key(3), &bytes(3, 4000), Steps::new(100_000));
    for _ in 0..5 {
        if let Read::Found(found) = store.read(&key(1)) {
            store.hit(&found.values()[0]);
        }
    }
    // Values as dear as 1 and 2 were when written, until the store is
    // full and lets go of what is worth least.
    let mut seed = 10;
    while !matches!(store.read(&key(2)), Read::Missed(Miss::Absent)) {
        store.write(&key(seed), &bytes(seed, 4000), Steps::new(100));
        seed += 1;
        assert!(seed < 1000);
    }
    assert!(
        matches!(store.read(&key(1)), Read::Found(_)),
        "the value taken is kept"
    );
    assert!(
        matches!(store.read(&key(3)), Read::Found(_)),
        "the dear value is kept"
    );
}

/// The steps of SQLite's machine a statement took, and whether it
/// scanned a table, after running it at `parameters`.
fn steps_of(
    connection: &rusqlite::Connection,
    sql: &str,
    parameters: impl rusqlite::Params,
) -> (i32, i32) {
    let mut statement = connection.prepare(sql).expect("the statement is made");
    let mut rows = statement.query(parameters).expect("it runs");
    while rows.next().expect("a row").is_some() {}
    drop(rows);
    (
        statement.get_status(StatementStatus::VmStep),
        statement.get_status(StatementStatus::FullscanStep),
    )
}

/// What reading one key and letting the least value go cost, among
/// `values` values.
fn costs_among(values: u64) -> ((i32, i32), (i32, i32)) {
    let folder = Folder::new("cost");
    let store = Store::open(&folder.0, 64 * MEGABYTE).expect("the store opens");
    for seed in 0..values {
        store.write(&key(seed), &bytes(seed, 64), Steps::new(1 + seed));
    }
    let connection = store::connect(store.path()).expect("it connects");
    let read = steps_of(&connection, store::READ, [key(values / 2).as_bytes()]);
    let least = steps_of(&connection, store::LEAST, []);
    (read, least)
}

#[test]
fn a_read_among_many_costs_what_it_costs_among_few() {
    let few = costs_among(16);
    let many = costs_among(4000);
    assert_eq!(few, many);
    let ((_, read_scanned), (_, least_scanned)) = many;
    assert_eq!(
        (read_scanned, least_scanned),
        (0, 0),
        "no statement scans the store"
    );
}

#[test]
fn a_value_is_one_with_its_key() {
    let folder = Folder::new("one");
    let store = Store::open(&folder.0, MEGABYTE).expect("the store opens");
    store.write(&key(1), b"one", Steps::new(1));
    store.write(&key(2), b"one", Steps::new(1));
    let first: Vec<Value> = match store.read(&key(1)) {
        Read::Found(found) => found.into_values(),
        Read::Missed(miss) => panic!("{miss:?}"),
    };
    assert_eq!(first.len(), 1);
    assert_eq!(first[0].bytes(), b"one");
    assert_eq!(found(&store, &key(2)), vec![b"one".to_vec()]);
    let mut hasher = Key::hasher();
    hasher.update(b"o").update(b"ne");
    assert_eq!(hasher.finish(), Key::of(b"one"));
    assert_ne!(Key::of(b"one"), Key::of(b"two"));
}
