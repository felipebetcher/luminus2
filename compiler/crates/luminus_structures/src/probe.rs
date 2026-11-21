//! A probe of the calls among the checker's computations: each function
//! that takes the work of a computation enters here first, with the bytes
//! of its parameters (`scratchpad/pausable-measure/probe.py` writes the
//! calls), and a guard leaves on return. Where the variable
//! `LUMINUS_PROBE` names a file, the process writes there at its exit,
//! for each pair of functions, how often the first called the second,
//! how deep the calls stood, and the bytes of each function's parameters.
//!
//! The functions are numbered from 1; 0 is a call from outside any of
//! them (a rule's step). Where `LUMINUS_PROBE_STACKED` names a file of
//! lines `caller callee`, a call on one of those edges pushes a frame,
//! and the probe counts how many such calls stand on the path of each
//! call. `LUMINUS_PROBE_BYTES` names a file of lines `function own
//! nested`: the bytes of a function's frame where every call is pushed,
//! and where only the stacked edges are, its callees on other edges
//! nested in it; the probe sums them on the path both ways.
//!
//! The state of the probe is the thread's, and moves with the work to a
//! stack grown (`stack.rs`, `cross`), so a path is whole however deep.

#![allow(unsafe_code)]

use std::cell::RefCell;
use std::sync::{Mutex, OnceLock};

/// The functions the probe can number.
const FUNCTIONS: usize = 512;
/// The depths a histogram tells apart; deeper ones are counted at the last.
const DEPTHS: usize = 1 << 14;
/// The bytes a histogram of frame bytes tells apart, by 64.
const BYTE_BUCKETS: usize = 1 << 14;

/// One call on the path.
#[derive(Clone, Copy)]
pub struct Entry {
    function: u16,
    /// Recursive calls on the path, this one included.
    recursive: u32,
    /// The bytes of the frames of every call on the path.
    bytes_every: u64,
    /// The bytes of the frames recursive calls push on the path: a call
    /// that is not recursive nests in its caller, which grows to hold it.
    bytes_recursive: u64,
}

/// What the probe counts.
pub struct Counted {
    /// Calls by caller and callee: `caller * FUNCTIONS + callee`.
    edges: Vec<u64>,
    /// Calls by the depth of the path, the call included.
    depth: Vec<u64>,
    /// Calls by the recursive calls on the path, the call included.
    recursive: Vec<u64>,
    /// Runs by the deepest path they reached, and by the most recursive
    /// calls on a path.
    deepest: Vec<u64>,
    deepest_recursive: Vec<u64>,
    /// Calls by the bytes of the path's frames, by 64, every call a frame
    /// and only recursive calls a frame.
    bytes_every: Vec<u64>,
    bytes_recursive: Vec<u64>,
    /// Runs by the most bytes their path held, both ways.
    most_bytes_every: Vec<u64>,
    most_bytes_recursive: Vec<u64>,
}

impl Counted {
    fn new() -> Counted {
        Counted {
            edges: vec![0; FUNCTIONS * FUNCTIONS],
            depth: vec![0; DEPTHS],
            recursive: vec![0; DEPTHS],
            deepest: vec![0; DEPTHS],
            deepest_recursive: vec![0; DEPTHS],
            bytes_every: vec![0; BYTE_BUCKETS],
            bytes_recursive: vec![0; BYTE_BUCKETS],
            most_bytes_every: vec![0; BYTE_BUCKETS],
            most_bytes_recursive: vec![0; BYTE_BUCKETS],
        }
    }

    fn add(&mut self, other: &mut Counted) {
        let pairs = [
            (&mut self.edges, &mut other.edges),
            (&mut self.depth, &mut other.depth),
            (&mut self.recursive, &mut other.recursive),
            (&mut self.deepest, &mut other.deepest),
            (&mut self.deepest_recursive, &mut other.deepest_recursive),
            (&mut self.bytes_every, &mut other.bytes_every),
            (&mut self.bytes_recursive, &mut other.bytes_recursive),
            (&mut self.most_bytes_every, &mut other.most_bytes_every),
            (
                &mut self.most_bytes_recursive,
                &mut other.most_bytes_recursive,
            ),
        ];
        for (into, from) in pairs {
            for (into, from) in into.iter_mut().zip(from.iter_mut()) {
                *into += *from;
                *from = 0;
            }
        }
    }
}

/// The probe of a thread: the path of the run in work, the deepest it
/// reached, and the counts.
pub struct Probe {
    path: Vec<Entry>,
    deepest: (usize, u32, u64, u64),
    counted: Option<Box<Counted>>,
}

std::thread_local! {
    static PROBE: RefCell<Probe> = const {
        RefCell::new(Probe { path: Vec::new(), deepest: (0, 0, 0, 0), counted: None })
    };
}

static TOTAL: Mutex<Option<Box<Counted>>> = Mutex::new(None);

/// The edges that push a frame, and each function's bytes both ways.
struct Table {
    stacked: Vec<bool>,
    own: Vec<u64>,
    nested: Vec<u64>,
}

fn numbers(line: &str) -> Vec<u64> {
    line.split_whitespace()
        .filter_map(|field| field.parse().ok())
        .collect()
}

fn table() -> &'static Option<Table> {
    static TABLE: OnceLock<Option<Table>> = OnceLock::new();
    TABLE.get_or_init(|| {
        let text = std::fs::read_to_string(std::env::var_os("LUMINUS_PROBE_STACKED")?).ok()?;
        let mut table = Table {
            stacked: vec![false; FUNCTIONS * FUNCTIONS],
            own: vec![0; FUNCTIONS],
            nested: vec![0; FUNCTIONS],
        };
        for line in text.lines() {
            if let [caller, callee] = numbers(line)[..] {
                table.stacked[caller as usize * FUNCTIONS + callee as usize] = true;
            }
        }
        if let Some(path) = std::env::var_os("LUMINUS_PROBE_BYTES")
            && let Ok(text) = std::fs::read_to_string(path)
        {
            for line in text.lines() {
                if let [function, own, nested] = numbers(line)[..] {
                    table.own[function as usize] = own;
                    table.nested[function as usize] = nested;
                }
            }
        }
        Some(table)
    })
}

/// The bytes of each function's parameters, as last entered.
static PARAMETERS: [std::sync::atomic::AtomicU32; FUNCTIONS] =
    [const { std::sync::atomic::AtomicU32::new(0) }; FUNCTIONS];

fn enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| {
        let on = std::env::var_os("LUMINUS_PROBE").is_some();
        if on {
            unsafe extern "C" {
                fn atexit(callback: extern "C" fn()) -> i32;
            }
            // SAFETY: `write` is a plain function that lives as long as
            // the process.
            unsafe { atexit(write) };
        }
        on
    })
}

/// Leaves the call on drop.
pub struct Guard(bool);

/// Enters `function`, whose parameters hold `bytes`, called from the
/// function on top of the path.
#[inline(never)]
pub fn enter(function: u16, bytes: usize) -> Guard {
    if !enabled() {
        return Guard(false);
    }
    PARAMETERS[function as usize].store(bytes as u32, std::sync::atomic::Ordering::Relaxed);
    PROBE.with_borrow_mut(|probe| {
        let counted = probe
            .counted
            .get_or_insert_with(|| Box::new(Counted::new()));
        let caller = probe.path.last().map_or(0, |entry| entry.function);
        counted.edges[caller as usize * FUNCTIONS + function as usize] += 1;
        let below = probe.path.last().copied().unwrap_or(Entry {
            function: 0,
            recursive: 0,
            bytes_every: 0,
            bytes_recursive: 0,
        });
        let (recursive, own, nested) = match table() {
            Some(table) => (
                table.stacked[caller as usize * FUNCTIONS + function as usize],
                table.own[function as usize],
                table.nested[function as usize],
            ),
            None => (false, 0, 0),
        };
        let entry = Entry {
            function,
            recursive: below.recursive + u32::from(recursive),
            bytes_every: below.bytes_every + own,
            // A stacked call pushes a frame; another nests in its
            // caller's frame, which is counted as the largest the caller
            // can hold, so it adds nothing here.
            bytes_recursive: below.bytes_recursive
                + if recursive || caller == 0 { nested } else { 0 },
        };
        probe.path.push(entry);
        let depth = probe.path.len();
        counted.depth[depth.min(DEPTHS - 1)] += 1;
        counted.recursive[(entry.recursive as usize).min(DEPTHS - 1)] += 1;
        counted.bytes_every[((entry.bytes_every / 64) as usize).min(BYTE_BUCKETS - 1)] += 1;
        counted.bytes_recursive[((entry.bytes_recursive / 64) as usize).min(BYTE_BUCKETS - 1)] += 1;
        let deepest = &mut probe.deepest;
        deepest.0 = deepest.0.max(depth);
        deepest.1 = deepest.1.max(entry.recursive);
        deepest.2 = deepest.2.max(entry.bytes_every);
        deepest.3 = deepest.3.max(entry.bytes_recursive);
    });
    Guard(true)
}

impl Drop for Guard {
    fn drop(&mut self) {
        if !self.0 {
            return;
        }
        PROBE.with_borrow_mut(|probe| {
            probe.path.pop();
        });
    }
}

/// The path of a run around another, and the deepest it reached.
pub type Around = (Vec<Entry>, (usize, u32, u64, u64));

/// A run of a computation begins: its path starts empty. What it gives
/// back is the path of the run around it, for `ended`.
pub fn began() -> Option<Around> {
    if !enabled() {
        return None;
    }
    Some(PROBE.with_borrow_mut(|probe| {
        (
            std::mem::take(&mut probe.path),
            std::mem::take(&mut probe.deepest),
        )
    }))
}

/// A run of a computation ended: the deepest its path reached is counted,
/// and the path around it is back.
pub fn ended(around: Option<Around>) {
    let Some((path, deepest)) = around else {
        return;
    };
    PROBE.with_borrow_mut(|probe| {
        let reached = std::mem::replace(&mut probe.deepest, deepest);
        probe.path = path;
        if let Some(counted) = probe.counted.as_mut() {
            counted.deepest[reached.0.min(DEPTHS - 1)] += 1;
            counted.deepest_recursive[(reached.1 as usize).min(DEPTHS - 1)] += 1;
            counted.most_bytes_every[((reached.2 / 64) as usize).min(BYTE_BUCKETS - 1)] += 1;
            counted.most_bytes_recursive[((reached.3 / 64) as usize).min(BYTE_BUCKETS - 1)] += 1;
        }
    });
}

/// The probe of this thread, taken to hand to another.
pub fn taken() -> Option<Probe> {
    if !enabled() {
        return None;
    }
    Some(PROBE.with_borrow_mut(|probe| Probe {
        path: std::mem::take(&mut probe.path),
        deepest: probe.deepest,
        counted: probe.counted.take(),
    }))
}

/// The probe of another thread, put back on this one.
pub fn put(probe: Option<Probe>) {
    if let Some(probe) = probe {
        PROBE.with_borrow_mut(|here| *here = probe);
    }
}

/// The counts of this thread added to the process's.
pub fn flush() {
    if !enabled() {
        return;
    }
    PROBE.with_borrow_mut(|probe| {
        if let Some(counted) = probe.counted.as_mut() {
            let mut total = TOTAL.lock().expect("the probe's total");
            total
                .get_or_insert_with(|| Box::new(Counted::new()))
                .add(counted);
        }
    });
}

extern "C" fn write() {
    flush();
    let Some(path) = std::env::var_os("LUMINUS_PROBE") else {
        return;
    };
    let total = TOTAL.lock().expect("the probe's total");
    let Some(total) = total.as_ref() else {
        return;
    };
    let mut out = String::new();
    for caller in 0..FUNCTIONS {
        for callee in 0..FUNCTIONS {
            let count = total.edges[caller * FUNCTIONS + callee];
            if count > 0 {
                out.push_str(&format!("edge\t{caller}\t{callee}\t{count}\n"));
            }
        }
    }
    for (function, bytes) in PARAMETERS.iter().enumerate() {
        let bytes = bytes.load(std::sync::atomic::Ordering::Relaxed);
        if bytes > 0 {
            out.push_str(&format!("parameters\t{function}\t{bytes}\n"));
        }
    }
    let histograms = [
        ("depth", &total.depth),
        ("recursive", &total.recursive),
        ("deepest", &total.deepest),
        ("deepest_recursive", &total.deepest_recursive),
        ("bytes_every", &total.bytes_every),
        ("bytes_recursive", &total.bytes_recursive),
        ("most_bytes_every", &total.most_bytes_every),
        ("most_bytes_recursive", &total.most_bytes_recursive),
    ];
    for (name, histogram) in histograms {
        for (at, count) in histogram.iter().enumerate() {
            if *count > 0 {
                out.push_str(&format!("{name}\t{at}\t{count}\n"));
            }
        }
    }
    let _ = std::fs::write(path, out);
}
