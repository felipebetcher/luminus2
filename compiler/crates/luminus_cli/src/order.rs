//! The order of the modules of a run.
//!
//! A module stands after the ones it reaches, and ties go by path
//! (`language/errors.md`, What a run reports). The order is by height,
//! then by path: the height of a module is the longest chain of modules
//! below it. A height depends on what the module reaches and on nothing
//! else of the run, so a module that is added moves no two others
//! against each other, and the modules of one height reach none of each
//! other: they are checked at the same time.
//!
//! The modules that reach one another are one strongly connected part
//! (`luminus_structures::strongly_connected`), found with a stack of its
//! own and none of the thread: a chain of
//! modules as long as the run is a valid program. A part of several
//! modules, or one that reaches itself, is a cycle. The parts come out
//! each after those it reaches, so a height is found as its part is.
//!
//! Time: O(the modules and the paths between them), and the sort of the
//! modules. Space: O(the modules).

use luminus_diagnostics::File;
use luminus_structures::strongly_connected;

use crate::Sources;

/// The order of the modules of a run.
pub(crate) struct Order {
    /// The height of each file.
    pub(crate) height: Vec<u32>,
    /// The files in the order of the run.
    pub(crate) files: Vec<File>,
    /// The place of each file in that order.
    pub(crate) position: Vec<u32>,
    /// The cycles, each as its files along it: each reaches the next,
    /// and the last the first.
    pub(crate) cycles: Vec<Vec<File>>,
    /// Whether each file is on a cycle.
    pub(crate) on_cycle: Vec<bool>,
}

pub(crate) fn order(sources: &Sources) -> Order {
    let count = sources.files().len();
    // The files each file reaches, each once: a file may write a
    // thousand paths to one module.
    let reaches: Vec<Vec<usize>> = (0..count)
        .map(|file| {
            let mut targets: Vec<usize> = sources
                .edges(File::from_index(file))
                .iter()
                .filter_map(|edge| edge.to.map(File::index))
                .collect();
            targets.sort_unstable();
            targets.dedup();
            targets
        })
        .collect();
    let targets = |file: usize| reaches[file].iter().copied();
    let parts = strongly_connected(&reaches);
    let mut part = vec![0u32; count];
    for (number, members) in parts.iter().enumerate() {
        for member in members {
            part[*member] = number as u32;
        }
    }
    // The parts come each after those it reaches, so every part a part
    // reaches has its height.
    let mut height = vec![0u32; count];
    for (number, members) in parts.iter().enumerate() {
        let below = members
            .iter()
            .flat_map(|member| targets(*member))
            .filter(|target| part[*target] != number as u32)
            .map(|target| height[target] + 1)
            .max()
            .unwrap_or(0);
        for member in members {
            height[*member] = below;
        }
    }

    let mut on_cycle = vec![false; count];
    let mut cycles = Vec::new();
    for members in &parts {
        let alone = members.len() == 1;
        if alone && !targets(members[0]).any(|target| target == members[0]) {
            continue;
        }
        for member in members {
            on_cycle[*member] = true;
        }
        cycles.push(cycle(sources, &reaches, members, &part));
    }
    cycles.sort();

    let mut files: Vec<File> = sources.files().collect();
    files.sort_by(|left, right| {
        let key = |file: &File| (height[file.index()], sources.path(*file));
        key(left).cmp(&key(right))
    });
    let mut position = vec![0u32; count];
    for (place, file) in files.iter().enumerate() {
        position[file.index()] = place as u32;
    }
    Order {
        height,
        files,
        position,
        cycles,
        on_cycle,
    }
}

/// One cycle through the first file, by path, of a part: the shortest
/// way back to it, breadth first inside the part. O(the part and its
/// paths).
fn cycle(sources: &Sources, reaches: &[Vec<usize>], members: &[usize], part: &[u32]) -> Vec<File> {
    let first = *members
        .iter()
        .min_by_key(|member| sources.path(File::from_index(**member)))
        .expect("a part has a file");
    let inside = |file: usize| part[file] == part[first];
    let targets = |file: usize| {
        reaches[file]
            .iter()
            .copied()
            .filter(|target| inside(*target))
    };
    // The file each was first reached from.
    let mut from: std::collections::HashMap<usize, usize> = std::collections::HashMap::new();
    let mut queue = std::collections::VecDeque::from([first]);
    let mut last = first;
    'search: while let Some(file) = queue.pop_front() {
        for target in targets(file) {
            if target == first {
                last = file;
                break 'search;
            }
            if let std::collections::hash_map::Entry::Vacant(entry) = from.entry(target) {
                entry.insert(file);
                queue.push_back(target);
            }
        }
    }
    let mut along = vec![File::from_index(last)];
    while last != first {
        last = from[&last];
        along.push(File::from_index(last));
    }
    along.reverse();
    along
}
