//! The crates of the compiler as the tidy reads them: each with its
//! group and its dependencies, from its manifest, and the text of each
//! `.rs` file under its `src`, with the marks it holds.
//!
//! Time and space: O(the bytes of the sources and the manifests), read
//! once.

use crate::marks::{self, Mark};
use crate::text;
use std::path::{Path, PathBuf};

/// The groups a crate belongs to, which its manifest declares
/// (`[package.metadata.luminus]`, `group`). A rule's scope and the wall
/// between crates are said by group, and never by the name of a crate,
/// so a crate renamed or moved keeps both.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Group {
    /// What every crate may use: the structures, the terms, the levels,
    /// the values, the diagnostics, the store and the backend.
    Base,
    /// The tree of the source.
    Syntax,
    /// The reduced form of the source.
    Source,
    /// The layers of the rules.
    Rules,
    /// The solvers the checker's search asks, which read no term and hold
    /// no wait.
    Solvers,
    /// The checker, which searches and proposes, and what it reads a
    /// block from.
    Checker,
    /// The program, which runs the rest.
    Run,
    /// What keeps the code and measures it.
    Tools,
}

impl Group {
    pub(crate) const ALL: [Group; 8] = [
        Group::Base,
        Group::Syntax,
        Group::Source,
        Group::Rules,
        Group::Solvers,
        Group::Checker,
        Group::Run,
        Group::Tools,
    ];

    /// The word of the group in a manifest.
    pub(crate) fn word(self) -> &'static str {
        match self {
            Group::Base => "base",
            Group::Syntax => "syntax",
            Group::Source => "source",
            Group::Rules => "rules",
            Group::Solvers => "solvers",
            Group::Checker => "checker",
            Group::Run => "run",
            Group::Tools => "tools",
        }
    }

    fn of_word(word: &str) -> Option<Group> {
        Group::ALL.into_iter().find(|group| group.word() == word)
    }
}

/// A source file: its name, the crate and the path in it
/// (`luminus_rules/src/log.rs`), its text, the text blanked of comments
/// and literals, its items and its marks.
pub struct File {
    pub name: String,
    pub(crate) text: String,
    pub code: String,
    pub(crate) items: Vec<text::Item>,
    pub(crate) marks: Vec<Mark>,
}

impl File {
    /// Whether the file is the root of its crate.
    pub(crate) fn is_root(&self) -> bool {
        self.name.ends_with("/src/lib.rs") || self.name.ends_with("/src/main.rs")
    }
}

/// A crate: its name, its group, whether it is the facade of its group,
/// the crates it depends on, and its files.
pub struct Crate {
    pub(crate) name: String,
    pub(crate) group: Group,
    pub(crate) facade: bool,
    pub(crate) dependencies: Vec<String>,
    pub(crate) files: Vec<File>,
}

/// The crates under `crates/`, by name, and what reading them refused.
pub struct Workspace {
    pub crates: Vec<Crate>,
    /// The text of `architecture.md`, whose table of crates is read
    /// against the manifests.
    pub(crate) architecture: String,
    pub(crate) refusals: Vec<String>,
}

impl Workspace {
    /// The crates of the compiler, read from the folder `compiler`.
    pub fn read(compiler: &Path) -> Workspace {
        let mut folders: Vec<PathBuf> = std::fs::read_dir(compiler.join("crates"))
            .expect("the crates are read")
            .flatten()
            .map(|entry| entry.path())
            .filter(|path| path.join("Cargo.toml").is_file())
            .collect();
        folders.sort();
        let mut refusals = Vec::new();
        let mut crates = Vec::new();
        for folder in folders {
            let manifest =
                std::fs::read_to_string(folder.join("Cargo.toml")).expect("a manifest is read");
            let name = folder
                .file_name()
                .expect("a crate has a folder")
                .to_string_lossy()
                .into_owned();
            let metadata = section(&manifest, "[package.metadata.luminus]");
            let group = value(&metadata, "group").and_then(|word| Group::of_word(&word));
            let Some(group) = group else {
                refusals.push(format!(
                    "{name}/Cargo.toml: no group, or one no rule knows: a crate says its group \
                     under [package.metadata.luminus], one of {}",
                    Group::ALL.map(Group::word).join(", ")
                ));
                continue;
            };
            let facade = value(&metadata, "facade").is_some_and(|word| word == "true");
            let dependencies = section(&manifest, "[dependencies]")
                .lines()
                .filter_map(|line| line.split_once('=').map(|(name, _)| name.trim().to_owned()))
                .filter(|name| !name.is_empty() && !name.starts_with('#'))
                .collect();
            let mut paths = Vec::new();
            collect(&folder.join("src"), &mut paths);
            paths.sort();
            let files = paths
                .iter()
                .map(|path| {
                    let text = std::fs::read_to_string(path).expect("a source is read");
                    let code = text::strip(&text);
                    let file_name = format!(
                        "{name}/{}",
                        path.strip_prefix(&folder)
                            .expect("a source is under its crate")
                            .to_string_lossy()
                    );
                    let marks = marks::read(&text);
                    File {
                        name: file_name,
                        items: text::items(&code),
                        text,
                        code,
                        marks,
                    }
                })
                .collect();
            crates.push(Crate {
                name,
                group,
                facade,
                dependencies,
                files,
            });
        }
        let architecture =
            std::fs::read_to_string(compiler.join("architecture.md")).unwrap_or_default();
        Workspace {
            crates,
            architecture,
            refusals,
        }
    }

    /// Each file with its crate.
    pub fn files(&self) -> impl Iterator<Item = (&Crate, &File)> {
        self.crates
            .iter()
            .flat_map(|krate| krate.files.iter().map(move |file| (krate, file)))
    }

    /// The crate of a name.
    pub(crate) fn crate_named(&self, name: &str) -> Option<&Crate> {
        self.crates.iter().find(|krate| krate.name == name)
    }

    /// The facade of a group.
    pub(crate) fn facade_of(&self, group: Group) -> Option<&Crate> {
        self.crates
            .iter()
            .find(|krate| krate.group == group && krate.facade)
    }
}

fn collect(directory: &Path, files: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(directory) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect(&path, files);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            files.push(path);
        }
    }
}

/// The lines of a section of a manifest, up to the next header.
fn section(manifest: &str, header: &str) -> String {
    let mut lines = manifest.lines().skip_while(|line| line.trim() != header);
    lines.next();
    lines
        .take_while(|line| !line.trim_start().starts_with('['))
        .collect::<Vec<_>>()
        .join("\n")
}

/// The value of a key in the lines of a section, its quotes taken off.
fn value(section: &str, key: &str) -> Option<String> {
    section.lines().find_map(|line| {
        let (name, value) = line.split_once('=')?;
        let value = value.split('#').next().unwrap_or("").trim();
        (name.trim() == key).then(|| value.trim_matches('"').to_owned())
    })
}
