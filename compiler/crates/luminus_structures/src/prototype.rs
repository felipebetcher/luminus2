//! The instruments of the engine's prototype
//! (`scratchpad/engine-prototype/`): a measure, not part of the compiler.
//! On where `LUMINUS_PROTOTYPE` names a directory, which the net of the
//! measure writes the counts of each process into.
//!
//! A run is one conduct of the core over a block in the engine's order
//! (`begin_run`, `end_run`). Within it the core records the shape the
//! design's `Solution::shape` gives each value it meets (`shape`), each
//! pair of values the language's equation took as one (`equated`), each
//! read of a hole by its head (`read`) and each comparison by the order of
//! values (`ordered`). At the end of the run the values are grouped into
//! classes by the equations, and each read and comparison is classed by
//! the shapes its class holds.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::sync::{Mutex, OnceLock};

/// Whether the instruments are on.
pub fn on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("LUMINUS_PROTOTYPE").is_some())
}

/// What the design's `shape` says of a value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind {
    Hole,
    Head,
    Other,
    Waits,
}

struct Shape {
    kind: Kind,
    /// The head, by content, for a `Head`; what it is, for the rest.
    key: String,
    /// The value written, for examples.
    text: String,
}

#[derive(Default)]
struct Run {
    shapes: HashMap<u64, Shape>,
    parent: HashMap<u64, u64>,
    reads: Vec<(u64, &'static str)>,
    /// A comparison by the order of values: what it served, the two
    /// values, the nodes it walked, and whether it found two distinct
    /// values equal.
    ordered: Vec<(&'static str, u64, u64, u64, bool)>,
}

thread_local! {
    static LABEL: RefCell<String> = const { RefCell::new(String::new()) };
    static RUN: RefCell<Option<Run>> = const { RefCell::new(None) };
    static WALKED: Cell<u64> = const { Cell::new(0) };
}

#[derive(Default)]
struct Counts {
    counts: BTreeMap<String, u64>,
    examples: BTreeMap<String, Vec<String>>,
}

fn counts() -> &'static Mutex<Counts> {
    static COUNTS: OnceLock<Mutex<Counts>> = OnceLock::new();
    COUNTS.get_or_init(|| Mutex::new(Counts::default()))
}

/// Adds `by` to the count `key` of the process.
pub fn count(key: impl Into<String>, by: u64) {
    if !on() {
        return;
    }
    *counts()
        .lock()
        .expect("the counts are not poisoned")
        .counts
        .entry(key.into())
        .or_insert(0) += by;
}

/// Keeps `text` as an example of `key`, the first twelve kept, each with
/// the label of the block it was met in.
pub fn example(key: impl Into<String>, text: impl Into<String>) {
    if !on() {
        return;
    }
    let label = LABEL.with(|label| label.borrow().clone());
    let mut counts = counts().lock().expect("the counts are not poisoned");
    let kept = counts.examples.entry(key.into()).or_default();
    if kept.len() < 12 {
        kept.push(format!("{label}: {}", text.into()));
    }
}

/// Names the block measured next, for its examples.
pub fn label(text: String) {
    LABEL.with(|label| *label.borrow_mut() = text);
}

/// The label of the block measured now.
pub fn current_label() -> String {
    LABEL.with(|label| label.borrow().clone())
}

/// Starts a run: what follows is recorded until `end_run`.
pub fn begin_run() {
    if on() {
        RUN.with(|run| *run.borrow_mut() = Some(Run::default()));
    }
}

/// Whether a run is recorded now.
pub fn in_run() -> bool {
    on() && RUN.with(|run| run.borrow().is_some())
}

/// The shape of `value`.
pub fn shape(value: u64, kind: Kind, key: String, text: String) {
    RUN.with(|run| {
        if let Some(run) = run.borrow_mut().as_mut() {
            run.shapes.entry(value).or_insert(Shape { kind, key, text });
        }
    });
}

/// Whether the shape of `value` is recorded in this run.
pub fn has_shape(value: u64) -> bool {
    RUN.with(|run| {
        run.borrow()
            .as_ref()
            .is_some_and(|run| run.shapes.contains_key(&value))
    })
}

fn root(parent: &mut HashMap<u64, u64>, value: u64) -> u64 {
    let mut at = value;
    while let Some(&up) = parent.get(&at) {
        if up == at {
            break;
        }
        at = up;
    }
    let root = at;
    let mut at = value;
    while let Some(&up) = parent.get(&at) {
        if up == root {
            break;
        }
        parent.insert(at, root);
        at = up;
    }
    root
}

/// That the language's equation took `first` and `second` as one value.
pub fn equated(first: u64, second: u64) {
    RUN.with(|run| {
        if let Some(run) = run.borrow_mut().as_mut() {
            let (a, b) = (root(&mut run.parent, first), root(&mut run.parent, second));
            if a != b {
                run.parent.insert(a, b);
            }
        }
    });
}

/// A read of a hole by its head, which today reads `value`, the value
/// the hole was told first.
pub fn read(value: u64, kind: &'static str) {
    RUN.with(|run| {
        if let Some(run) = run.borrow_mut().as_mut() {
            run.reads.push((value, kind));
        }
    });
}

/// A node walked by the order of values.
pub fn walk() {
    WALKED.with(|walked| walked.set(walked.get() + 1));
}

/// The nodes walked by the order of values so far, on this thread.
pub fn walked() -> u64 {
    WALKED.with(Cell::get)
}

/// A comparison by the order of values of `first` and `second`, for
/// `what`, which walked `cost` nodes and found them equal where `equal`.
pub fn ordered(what: &'static str, (first, second): (u64, u64), cost: u64, equal: bool) {
    RUN.with(|run| {
        if let Some(run) = run.borrow_mut().as_mut() {
            run.ordered.push((what, first, second, cost, equal));
        }
    });
}

/// The kind of two heads of one class, by what makes them one.
fn cause(heads: &[&str]) -> &'static str {
    let has = |prefix: &str| heads.iter().any(|head| head.starts_with(prefix));
    let only = |prefixes: &[&str]| {
        heads
            .iter()
            .all(|head| prefixes.iter().any(|prefix| head.starts_with(prefix)))
    };
    if has("equality") {
        "an `Equal` beside what it stands for"
    } else if has("lambda") {
        "eta: a function beside another head"
    } else if has("proof") {
        "a proof"
    } else if has("natural") || has("offset") || has("word") {
        "a number"
    } else if has("tuple ") && has("variable") {
        "eta of a tuple"
    } else if only(&["variable"]) {
        "two variables: an equation in scope"
    } else if only(&["rigid"]) {
        "two constructors: an equation in scope, or a type of one value"
    } else if has("rigid") && has("variable") {
        "a variable and a constructor: eta of a record, an equation in scope, or a type of one value"
    } else {
        "another"
    }
}

/// What an `Other` value is, by why it does not open.
fn other_kind(key: &str) -> &'static str {
    [
        "a definition not applied",
        "a call that does not open",
        "a call of the block in work",
        "a variable taken apart",
        "a join point",
        "a cast",
        "not read",
    ]
    .into_iter()
    .find(|kind| key.starts_with(kind))
    .unwrap_or("another")
}

/// Ends the run: groups its values into classes and counts.
pub fn end_run() {
    let Some(mut run) = RUN.with(|run| run.borrow_mut().take()) else {
        return;
    };
    let values: Vec<u64> = run
        .shapes
        .keys()
        .copied()
        .chain(run.parent.keys().copied())
        .collect::<HashSet<u64>>()
        .into_iter()
        .collect();
    // Each class by its root: its heads, and how many values of each kind.
    let mut heads: HashMap<u64, Vec<(String, String)>> = HashMap::new();
    // The kinds of `Other` values of each class, by what does not open.
    let mut others: HashMap<u64, Vec<&'static str>> = HashMap::new();
    let mut kinds: HashMap<u64, [u64; 4]> = HashMap::new();
    for &value in &values {
        let root = root(&mut run.parent, value);
        let entry = kinds.entry(root).or_default();
        if let Some(shape) = run.shapes.get(&value) {
            entry[shape.kind as usize] += 1;
            if shape.kind == Kind::Other {
                let why = other_kind(&shape.key);
                let held = others.entry(root).or_default();
                if !held.contains(&why) {
                    held.push(why);
                }
            }
            if shape.kind == Kind::Head {
                let held = heads.entry(root).or_default();
                if !held.iter().any(|(key, _)| *key == shape.key) {
                    held.push((shape.key.clone(), shape.text.clone()));
                }
            }
        }
    }
    let class_of = |root: u64| -> &'static str {
        let held = heads.get(&root).map_or(0, Vec::len);
        let [hole, _, other, waits] = kinds.get(&root).copied().unwrap_or_default();
        match held {
            0 if other > 0 && waits == 0 => "only Other",
            0 if other > 0 => "Other and Waits",
            0 if waits > 0 => "only Waits",
            0 if hole > 0 => "only holes",
            0 => "no shape recorded",
            1 => "one head",
            _ => "two heads or more",
        }
    };
    let mut classes = 0;
    for (&root, held) in &heads {
        classes += 1;
        if held.len() > 1 {
            let keys: Vec<&str> = held.iter().map(|(key, _)| key.as_str()).collect();
            let cause = cause(&keys);
            count(
                format!("1 classes with two heads or more, by cause: {cause}"),
                1,
            );
            let written: Vec<String> = held
                .iter()
                .map(|(key, text)| format!("[{key}] {text}"))
                .collect();
            example(format!("1 two heads: {cause}"), written.join("  ~  "));
            let _ = root;
        }
    }
    count("1 classes with a head", classes);
    for (&root, [hole, head, other, waits]) in &kinds {
        if !heads.contains_key(&root) {
            count(format!("1 classes with no head: {}", class_of(root)), 1);
        }
        count("1 values recorded: hole", *hole);
        count("1 values recorded: head", *head);
        count("1 values recorded: other", *other);
        count("1 values recorded: waits", *waits);
    }
    let reads = std::mem::take(&mut run.reads);
    let mut classes_read = HashSet::new();
    for (value, kind) in reads {
        let root = root(&mut run.parent, value);
        let class = class_of(root);
        count(
            format!("1 reads by head, {kind}: the class holds {class}"),
            1,
        );
        if class == "only Other" {
            let mut why = others.get(&root).cloned().unwrap_or_default();
            why.sort_unstable();
            count(
                format!(
                    "1 reads by head of only Other, {kind}, by what: {}",
                    why.join(", ")
                ),
                1,
            );
        }
        if classes_read.insert((root, kind)) {
            count(
                format!("1 classes read by head, {kind}: the class holds {class}"),
                1,
            );
        }
        if class == "only Other" {
            let text = run.shapes.get(&value).map_or_else(String::new, |shape| {
                format!("[{}] {}", shape.key, shape.text)
            });
            example(format!("1 read of a class of only Other, {kind}"), text);
        }
        if class == "two heads or more" {
            let held: Vec<String> = heads[&root].iter().map(|(key, _)| key.clone()).collect();
            example(
                format!("1 read of a class of two heads, {kind}"),
                held.join("  ~  "),
            );
        }
    }
    let ordered = std::mem::take(&mut run.ordered);
    for (what, first, second, cost, equal) in ordered {
        let one = root(&mut run.parent, first);
        let other = root(&mut run.parent, second);
        let class = if heads.contains_key(&one) || heads.contains_key(&other) {
            "a class with a head"
        } else {
            "a class with no head"
        };
        count(
            format!("3 order of values, {what}, {class}: comparisons"),
            1,
        );
        count(
            format!("3 order of values, {what}, {class}: nodes walked"),
            cost,
        );
        if equal {
            count(
                format!("3 order of values, {what}, {class}: two values equal"),
                1,
            );
        }
    }
}

/// The counts of the process, a line each, then the examples.
pub fn lines() -> String {
    let counts = counts().lock().expect("the counts are not poisoned");
    let mut lines = String::new();
    for (key, count) in &counts.counts {
        lines.push_str(&format!("{key}\t{count}\n"));
    }
    for (key, examples) in &counts.examples {
        for example in examples {
            lines.push_str(&format!("example\t{key}\t{example}\n"));
        }
    }
    lines
}
