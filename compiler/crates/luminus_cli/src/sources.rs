//! The files of a run: each with the path it is named by, its tree, which
//! owns its text, and its lines.
//!
//! A file's number is its place among the files in the order of their
//! paths, so the order of the numbers is the same on every run. Reading
//! and parsing is O(the bytes of the files) over the threads, and what is
//! held is the trees.

use std::path::{Path, PathBuf};

use luminus_diagnostics::{File, Source};
use luminus_structures::Lines;
use luminus_syntax::{SyntaxTree, parse};

use crate::in_parallel;

struct SourceFile {
    path: String,
    tree: SyntaxTree,
    lines: Lines,
}

/// The files of a run.
pub struct Sources {
    files: Vec<SourceFile>,
}

/// Why the files of a run could not be read.
#[derive(Debug)]
pub enum ReadError {
    /// The system refused a path.
    Unreadable { path: String, error: std::io::Error },
    /// A file of 2^32 bytes or more.
    TooLong { path: String },
}

impl std::fmt::Display for ReadError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unreadable { path, error } => write!(formatter, "cannot read {path}: {error}"),
            Self::TooLong { path } => {
                write!(
                    formatter,
                    "{path} has 2^32 bytes or more, and a file has fewer"
                )
            }
        }
    }
}

impl Sources {
    /// The files the paths name: a path that is a directory names every
    /// `.lus` file under it. Each file is there once, in the order of the
    /// paths.
    ///
    /// # Errors
    ///
    /// When a path or a file cannot be read.
    pub fn read(paths: &[PathBuf], threads: usize) -> Result<Self, ReadError> {
        let mut files = Vec::new();
        for path in paths {
            collect(path, true, &mut files)?;
        }
        files.sort();
        files.dedup();
        let read = in_parallel(&files, threads, |path| {
            let shown = path.to_string_lossy().into_owned();
            let bytes = std::fs::read(path).map_err(|error| ReadError::Unreadable {
                path: shown.clone(),
                error,
            })?;
            // A byte that is no UTF-8 becomes U+FFFD, which starts no
            // token, so the lexer reports it where it stands.
            let text = match String::from_utf8(bytes) {
                Ok(text) => text,
                Err(error) => String::from_utf8_lossy(error.as_bytes()).into_owned(),
            };
            SourceFile::new(shown, text)
        });
        Ok(Self {
            files: read.into_iter().collect::<Result<_, _>>()?,
        })
    }

    /// The files of the given paths and texts, in the order given, with
    /// nothing read from disk.
    ///
    /// # Errors
    ///
    /// When a text has 2^32 bytes or more.
    pub fn from_texts(texts: Vec<(String, String)>) -> Result<Self, ReadError> {
        let files = texts
            .into_iter()
            .map(|(path, text)| SourceFile::new(path, text))
            .collect::<Result<_, _>>()?;
        Ok(Self { files })
    }

    /// The files, in the order of their numbers.
    pub fn files(&self) -> impl ExactSizeIterator<Item = File> + use<> {
        (0..self.files.len()).map(File::from_index)
    }

    /// The tree of a file.
    #[must_use]
    pub fn tree(&self, file: File) -> &SyntaxTree {
        &self.files[file.index()].tree
    }
}

impl luminus_diagnostics::Sources for Sources {
    fn source(&self, file: File) -> Source<'_> {
        let file = &self.files[file.index()];
        Source {
            path: &file.path,
            text: file.tree.text(),
            lines: &file.lines,
        }
    }
}

impl SourceFile {
    fn new(path: String, text: String) -> Result<Self, ReadError> {
        let lines = Lines::new(&text);
        match parse(text) {
            Ok(tree) => Ok(Self { path, tree, lines }),
            Err(_) => Err(ReadError::TooLong { path }),
        }
    }
}

/// Adds the files a path names. A path the command names is taken
/// whatever its name; under a directory, only the `.lus` files.
fn collect(path: &Path, named: bool, files: &mut Vec<PathBuf>) -> Result<(), ReadError> {
    let unreadable = |error| ReadError::Unreadable {
        path: path.to_string_lossy().into_owned(),
        error,
    };
    if std::fs::metadata(path).map_err(unreadable)?.is_dir() {
        for entry in std::fs::read_dir(path).map_err(unreadable)? {
            collect(&entry.map_err(unreadable)?.path(), false, files)?;
        }
    } else if named || path.extension().is_some_and(|extension| extension == "lus") {
        files.push(path.to_owned());
    }
    Ok(())
}
