//! One round of fixes: which diagnostics of a run are fixed together, and
//! what their edits make of each file.
//!
//! The edits of one diagnostic are taken together or not at all
//! (`language/errors.md`, Fixes). A round goes through the diagnostics in
//! the order they are reported and takes each whose edits meet none taken
//! before and stand in files the round may write; one left out is found
//! again by the check after the round. Two
//! edits meet when they share a byte, or when both insert at one offset,
//! where no order between them is right. Two equal edits are one, so two
//! diagnostics that ask for the same change are both fixed by it. An
//! insertion at the start of a replacement stands before it.
//!
//! It is the rule of `rustfix` (`replace.rs`: parts sorted by their start,
//! `AlreadyReplaced`, and a suggestion restored whole when one of its
//! parts fails), over a sorted map in place of its vector. Choosing is
//! O(e log e) for `e` edits and O(e) in space; a new text is O(its bytes
//! + the edits of its file); where an offset moved to is O(log e).

use std::collections::BTreeMap;

use crate::{Diagnostic, File, Location};

/// An edit a round takes, in the file whose list holds it.
struct Taken {
    start: u32,
    end: u32,
    replacement: String,
    /// How much longer the text before this edit became.
    shift: i64,
}

/// The fixes of one round.
pub struct FixRound {
    /// The edits of each file, in the order of the text.
    files: BTreeMap<File, Vec<Taken>>,
    /// For each diagnostic, in the order given, whether the round fixes it.
    fixed: Vec<bool>,
}

impl FixRound {
    /// The round over the diagnostics of one check, which writes only
    /// the files `writes` holds: a fix with an edit in another file is
    /// not taken.
    #[must_use]
    pub fn choose(diagnostics: &[Diagnostic<Location>], writes: impl Fn(File) -> bool) -> Self {
        // The edits taken, by file, start and end. That order puts an
        // insertion before a replacement that starts where it stands, and
        // makes the two neighbours of a new edit the only ones it can meet.
        let mut taken: BTreeMap<(File, u32, u32), &str> = BTreeMap::new();
        let mut fixed = Vec::with_capacity(diagnostics.len());
        let mut added = Vec::new();
        for diagnostic in diagnostics {
            added.clear();
            let mut whole = !diagnostic.edits.is_empty();
            for edit in &diagnostic.edits {
                if !writes(edit.place.file) {
                    whole = false;
                    break;
                }
                let Location { file, start, end } = edit.place;
                let key = (file, start, end);
                if let Some(same) = taken.get(&key) {
                    if *same == edit.replacement {
                        continue;
                    }
                    whole = false;
                    break;
                }
                let meets = |&(other, other_start, other_end): &(File, u32, u32)| {
                    other == file && other_start < end && start < other_end
                };
                let before = taken
                    .range(..key)
                    .next_back()
                    .is_some_and(|(key, _)| meets(key));
                let after = taken.range(key..).next().is_some_and(|(key, _)| meets(key));
                if before || after {
                    whole = false;
                    break;
                }
                taken.insert(key, &edit.replacement);
                added.push(key);
            }
            if !whole {
                for key in &added {
                    taken.remove(key);
                }
            }
            fixed.push(whole);
        }
        let mut files: BTreeMap<File, Vec<Taken>> = BTreeMap::new();
        for ((file, start, end), replacement) in taken {
            let edits = files.entry(file).or_default();
            let shift = edits.last().map_or(0, |last: &Taken| last.shift_after());
            edits.push(Taken {
                start,
                end,
                replacement: replacement.to_owned(),
                shift,
            });
        }
        Self { files, fixed }
    }

    /// Whether the round fixes the diagnostic at `index` of those it was
    /// chosen over.
    #[must_use]
    pub fn fixes(&self, index: usize) -> bool {
        self.fixed[index]
    }

    /// The files the round changes, in the order of their numbers.
    pub fn files(&self) -> impl Iterator<Item = File> {
        self.files.keys().copied()
    }

    /// The text of a file after the round.
    ///
    /// # Panics
    ///
    /// When an edit does not stand at whole characters of `text`, which is
    /// then not the text the diagnostics were made over.
    #[must_use]
    pub fn apply(&self, file: File, text: &str) -> String {
        let mut out = String::with_capacity(text.len());
        let mut from = 0;
        for edit in self.files.get(&file).map_or(&[][..], Vec::as_slice) {
            out.push_str(&text[from..edit.start as usize]);
            out.push_str(&edit.replacement);
            from = edit.end as usize;
        }
        out.push_str(&text[from..]);
        out
    }

    /// Where the byte at `offset` of a file stands after the round. A byte
    /// an edit took away stands where its replacement starts.
    #[must_use]
    pub fn moved(&self, file: File, offset: u32) -> u32 {
        let edits = self.files.get(&file).map_or(&[][..], Vec::as_slice);
        let count = edits.partition_point(|edit| edit.start <= offset);
        let Some(edit) = count.checked_sub(1).map(|index| &edits[index]) else {
            return offset;
        };
        let moved = if offset < edit.end {
            i64::from(edit.start) + edit.shift
        } else {
            i64::from(offset) + edit.shift_after()
        };
        u32::try_from(moved).expect("a text has fewer than 2^32 bytes")
    }
}

impl Taken {
    /// How much longer the text up to the end of this edit became.
    fn shift_after(&self) -> i64 {
        self.shift + self.replacement.len() as i64 - i64::from(self.end - self.start)
    }
}
