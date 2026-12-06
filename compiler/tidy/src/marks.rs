//! The marks: what excuses a place from a rule, written beside the code
//! it speaks of, so that a move or a rename carries it.
//!
//! A mark is a comment, `// tidy(<rule>[ <argument>]): <reason>`, whose
//! reason may run on over the `//` lines below it. It stands directly
//! above the line of the item it excuses, after that item's `///` lines
//! and attributes. A mark of a module is `//! tidy(...)` among the lines
//! at the top of its file, and `//! tidy(scope <rule>): <reason>` puts the
//! module, or the crate where it stands at the root, in the scope of a
//! rule that is not scoped there by group.
//!
//! The ledger is what the checks tell: each place a rule finds and asks a
//! mark for, and each mark that answered. At the end it refuses a mark of
//! no rule, with no reason, out of its rule's scope or that excused
//! nothing, and holds the marks counted against the counts pinned
//! (`counts.rs`).
//!
//! Time: O(the lines of a file) to read its marks; a question of a mark
//! is O(the marks of its file).

use crate::counts::COUNTS;
use crate::rules::{self, Counted, Place};
use crate::workspace::{Crate, File, Group, Workspace};
use std::collections::{BTreeMap, BTreeSet};

/// A mark as written.
#[derive(Clone, Debug)]
pub struct Mark {
    pub rule: String,
    pub argument: String,
    pub reason: String,
    /// The line of `tidy(`, from 1.
    pub line: usize,
    /// Whether the mark is of its module (`//!`).
    pub module: bool,
    /// Where the line it stands above begins, for a mark of an item: the
    /// first line below its comment that is code.
    pub item: Option<usize>,
    /// What is wrong with how it is written.
    pub malformed: Option<&'static str>,
}

impl Mark {
    /// The mark as its count is keyed: what stands between the brackets
    /// of `tidy(`, after `//! ` for a mark of a module.
    pub fn key(&self) -> String {
        let head = if self.argument.is_empty() {
            self.rule.clone()
        } else {
            format!("{} {}", self.rule, self.argument)
        };
        if self.module {
            format!("//! {head}")
        } else {
            head
        }
    }
}

/// The marks of a text.
pub fn read(text: &str) -> Vec<Mark> {
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    let mut starts = Vec::with_capacity(lines.len());
    let mut at = 0;
    for line in &lines {
        starts.push(at);
        at += line.len();
    }
    let is_item_comment = |line: &str| {
        let line = line.trim_start();
        line.starts_with("//") && !line.starts_with("///") && !line.starts_with("//!")
    };
    let mut marks = Vec::new();
    for (index, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        let (module, head) = if let Some(rest) = trimmed.strip_prefix("// tidy(") {
            (false, rest)
        } else if let Some(rest) = trimmed.strip_prefix("//! tidy(") {
            (true, rest)
        } else {
            continue;
        };
        let mut malformed = None;
        let (inside, reason) = head.split_once("):").unwrap_or_else(|| {
            malformed = Some("a mark is `tidy(<rule>[ <argument>]): <reason>`");
            (head, "")
        });
        let (rule, argument) = inside.split_once(' ').unwrap_or((inside, ""));
        let mut reason = reason.trim().to_owned();
        // The reason runs on over the lines of the same comment below it
        // that begin no mark.
        let prefix = if module { "//!" } else { "//" };
        let mut next = index + 1;
        while let Some(line) = lines.get(next) {
            let line = line.trim();
            let continues = if module {
                line.starts_with("//!")
            } else {
                is_item_comment(line)
            };
            let rest = line.get(prefix.len()..).unwrap_or("").trim();
            if !continues || rest.is_empty() || rest.starts_with("tidy(") {
                break;
            }
            reason.push(' ');
            reason.push_str(rest);
            next += 1;
        }
        let item = if module {
            None
        } else {
            // Past the other marks stacked with it, the line of code.
            while lines.get(next).is_some_and(|line| is_item_comment(line)) {
                next += 1;
            }
            let code = lines.get(next).map_or("", |line| line.trim());
            if code.is_empty() || code.starts_with("#[") || code.starts_with("///") {
                malformed.get_or_insert(
                    "a mark stands directly above the line of the item it excuses, after \
                     its attributes",
                );
                None
            } else {
                Some(starts[next])
            }
        };
        marks.push(Mark {
            rule: rule.to_owned(),
            argument: argument.trim().to_owned(),
            reason,
            line: index + 1,
            module,
            item,
            malformed,
        });
    }
    marks
}

/// A refusal: the rule it is of, and what was found.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Refusal {
    pub rule: String,
    pub found: String,
}

/// What the checks found, the marks that answered them, and the counts.
pub struct Ledger<'w> {
    workspace: &'w Workspace,
    used: BTreeSet<(String, usize)>,
    counted: BTreeMap<(String, Group), u32>,
    pub refusals: Vec<Refusal>,
}

impl<'w> Ledger<'w> {
    pub fn new(workspace: &'w Workspace) -> Ledger<'w> {
        let refusals = workspace
            .refusals
            .iter()
            .map(|found| Refusal {
                rule: "group".to_owned(),
                found: found.clone(),
            })
            .collect();
        Ledger {
            workspace,
            used: BTreeSet::new(),
            counted: BTreeMap::new(),
            refusals,
        }
    }

    /// Refuses what a rule found.
    pub fn refuse(&mut self, rule: &str, found: String) {
        self.refusals.push(Refusal {
            rule: rule.to_owned(),
            found,
        });
    }

    fn take(&mut self, krate: &Crate, file: &File, mark: &Mark) {
        let first = self.used.insert((file.name.clone(), mark.line));
        let each = rules::rule(&mark.rule).is_some_and(|rule| rule.counted == Counted::Excused);
        if first || each {
            *self.counted.entry((mark.key(), krate.group)).or_default() += 1;
        }
    }

    /// Whether a mark of the rule, with the argument, stands above the
    /// item whose line begins at `item`; the mark is taken, and counted
    /// once for each question it answers.
    pub fn excused(
        &mut self,
        krate: &Crate,
        file: &File,
        item: usize,
        rule: &str,
        argument: &str,
    ) -> bool {
        let found = file.marks.iter().find(|mark| {
            !mark.module
                && mark.item == Some(item)
                && mark.rule == rule
                && mark.argument == argument
        });
        match found {
            Some(mark) => {
                self.take(krate, file, mark);
                true
            }
            None => false,
        }
    }

    /// Whether a mark of the rule, with the argument, stands at the top of
    /// the module.
    pub fn module_excused(
        &mut self,
        krate: &Crate,
        file: &File,
        rule: &str,
        argument: &str,
    ) -> bool {
        let found = file
            .marks
            .iter()
            .find(|mark| mark.module && mark.rule == rule && mark.argument == argument);
        match found {
            Some(mark) => {
                self.take(krate, file, mark);
                true
            }
            None => false,
        }
    }

    /// Whether the module, or its crate at the root, opts into the scope of
    /// a rule.
    pub fn opted_in(&self, krate: &Crate, file: &File, rule: &str) -> bool {
        let opts = |file: &File| {
            file.marks
                .iter()
                .any(|mark| mark.module && mark.rule == "scope" && mark.argument == rule)
        };
        opts(file) || krate.files.iter().any(|root| root.is_root() && opts(root))
    }

    /// Whether a mark puts the item whose line begins at `item` in the
    /// scope of a rule.
    pub fn item_opted_in(&self, file: &File, item: usize, rule: &str) -> bool {
        file.marks.iter().any(|mark| {
            !mark.module && mark.item == Some(item) && mark.rule == "scope" && mark.argument == rule
        })
    }

    /// The refusals of the marks themselves and of their counts, after
    /// every check has run.
    pub fn finish(mut self) -> (Vec<Refusal>, BTreeMap<(String, Group), u32>) {
        let workspace = self.workspace;
        for (krate, file) in workspace.files() {
            for mark in &file.marks {
                let at = format!("{}:{}: tidy({})", file.name, mark.line, mark.key());
                if let Some(malformed) = mark.malformed {
                    self.refuse("marks", format!("{at}: {malformed}"));
                    continue;
                }
                if mark.reason.is_empty() {
                    self.refuse("marks", format!("{at}: a mark says why"));
                }
                if mark.rule == "scope" {
                    let place = if mark.module {
                        Place::Module
                    } else {
                        Place::Item
                    };
                    let (name, question) = mark
                        .argument
                        .split_once(' ')
                        .unwrap_or((&mark.argument, ""));
                    let known = question.is_empty()
                        || crate::questions::QUESTIONS
                            .iter()
                            .any(|known| known.rule == name && known.name == question);
                    match rules::rule(name) {
                        Some(rule) if rule.opt_in == Some(place) && known => {
                            *self.counted.entry((mark.key(), krate.group)).or_default() += 1;
                        }
                        _ => self.refuse(
                            "marks",
                            format!(
                                "{at}: no rule of that name takes a {} into its scope by a mark",
                                place.word()
                            ),
                        ),
                    }
                    continue;
                }
                let Some(rule) = rules::rule(&mark.rule) else {
                    self.refuse("marks", format!("{at}: no rule of that name"));
                    continue;
                };
                let place = if mark.module {
                    Place::Module
                } else {
                    Place::Item
                };
                if !rule.places.contains(&place) {
                    self.refuse(
                        "marks",
                        format!("{at}: the rule takes no mark of a {}", place.word()),
                    );
                    continue;
                }
                if !self.used.contains(&(file.name.clone(), mark.line)) {
                    self.refuse(
                        "marks",
                        format!(
                            "{at}: excuses nothing the rule finds here: the place it stood above \
                             no longer needs it, or it is out of the rule's scope"
                        ),
                    );
                }
            }
        }
        let pinned: BTreeMap<(String, Group), u32> = COUNTS
            .iter()
            .map(|(key, group, count)| (((*key).to_owned(), *group), *count))
            .collect();
        let keys: BTreeSet<&(String, Group)> = pinned.keys().chain(self.counted.keys()).collect();
        let mut differ = Vec::new();
        for key in keys {
            let pinned = pinned.get(key).copied().unwrap_or(0);
            let counted = self.counted.get(key).copied().unwrap_or(0);
            if pinned != counted {
                differ.push(format!(
                    "(\"{}\", Group::{:?}, {counted}), pinned at {pinned}",
                    key.0, key.1
                ));
            }
        }
        if !differ.is_empty() {
            self.refuse(
                "counts",
                format!(
                    "the marks counted differ from the counts pinned in `tidy/src/counts.rs`. A \
                     count that went down is lowered there; one that went up is a mark added, \
                     which says why there:\n    {}",
                    differ.join("\n    ")
                ),
            );
        }
        self.refusals.sort();
        (self.refusals, self.counted)
    }
}
