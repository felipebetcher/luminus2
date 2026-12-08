//! The files of a run and the graph of its modules: each file with the
//! path it is named by, its tree, which owns its text, its lines, the
//! name of its module and the modules it reaches.
//!
//! A run is given roots, each a name and a directory, and paths. The
//! files of the paths are read first. Each file is scanned for the paths
//! it writes from a root (`luminus_checker`, `reaches`), which needs
//! its tree alone, and a file such a path ends in is read in turn: a
//! module is loaded when first reached, a wave of files at a time, each
//! wave read, parsed and scanned on every thread. So the whole graph is
//! known before anything is checked, and nothing is read that no path
//! reaches (`language/syntax.md`, Modules and visibility).
//!
//! A step of a path is two questions of the file system, whether
//! `name.lus` is a file and whether `name` is a folder, each asked once
//! for a directory and a name. So a path costs its steps, whatever the
//! directories hold.
//!
//! Every module of roles, a file under the root `std` that declares one
//! (`language/library.md`, Roles), is loaded in every run whoever reaches
//! it: the files under `std` are listed, and those whose bytes hold
//! `#[role` are parsed. A file that no module of roles reaches waits on
//! each, as on the prelude (`waits_on_roles`).
//!
//! The path `std.target` ends in the module the compiler writes for the
//! target of the run (`target.rs`), and a `target.lus` under the root
//! `std` is not read (`language/library.md`, The target).
//!
//! A file's number is the order it was loaded in, which is the same on
//! every run: the files of the paths in the order of their paths, then
//! the modules bare in every file and the modules of roles in the order
//! of their names, then each wave in the order its paths were written.
//!
//! A file a root holds is parsed once in a process, whatever runs reach
//! it: its tree and its lines are kept by its text (`parsed`), and a
//! later run with the same text takes them, with each statement reduced
//! as the first run left it. A tree is made from its text alone, so a
//! file taken is the file parsed. The files of no root, the programs of
//! their runs, are parsed by each run and not kept.
//!
//! Time: O(the bytes of the files loaded) over the threads, each file a
//! root holds parsed once a process, O(the bytes of the files under
//! `std`) to find the modules of roles, and O(1) expected for each step
//! of each path written. Space: the trees, and in the process each tree
//! of a text a root held.

use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::{Arc, LazyLock, Mutex, OnceLock};

use luminus_abstract_syntax::{ReducedFile, Statement};
use luminus_diagnostics::{Code, Diagnostic, File, Location, Message, Source, Value};
use luminus_names::At;
use luminus_names::{Reached, Role, Roles, reaches, roles_declared};
use luminus_structures::Lines;

use crate::in_parallel;
use luminus_backend::Target;
use luminus_structures::{Map, Set};

/// The root whose `prelude` and `fixed_integers` are in scope in every
/// file, and whose files may declare roles.
const LIBRARY: &str = "std";
/// The modules of that root whose `public` names are bare in every file,
/// in the order they are looked in. Each has those before it in scope,
/// and not itself.
const BARE: [&str; 2] = ["prelude", "fixed_integers"];

/// The name the roots of a run are shown under, where an error is about
/// them.
const COMMAND: &str = "<roots>";
/// The module of the root `std` the compiler writes, and the name its
/// file is shown under.
const TARGET: &str = "target";
const TARGET_SHOWN: &str = "<std.target>";

/// A module a file reaches.
pub(crate) struct Edge {
    /// The file reached; none where the path reaches none.
    pub(crate) to: Option<File>,
    /// Where the path is written; none for the modules always in scope.
    pub(crate) place: Option<Range<u32>>,
    /// The path as written, for what is said of a file not checked.
    pub(crate) path: String,
}

struct SourceFile {
    path: String,
    /// Where the file system holds it: none for the module the compiler
    /// writes and for a file given as a text alone.
    real: Option<PathBuf>,
    file: Arc<ReducedFile>,
    lines: Arc<Lines>,
    /// The name of its module: its path from the deepest root that holds
    /// it, or the path it was named by.
    module: String,
    /// Whether a path of the run names it.
    named: bool,
    /// Whether it is the root module of a build (`language/library.md`,
    /// `main`).
    root_module: bool,
    edges: Vec<Edge>,
}

/// A root: a name and a directory.
struct Root {
    name: String,
    /// As given, for the paths shown.
    shown: PathBuf,
    /// As the file system names it.
    directory: PathBuf,
    /// Where it stands in the text of the roots.
    place: Range<u32>,
}

/// The files of a run.
pub struct Sources {
    files: Vec<SourceFile>,
    roots: Vec<Root>,
    /// The roots as written, one on each line, where a run has roots: an
    /// error about a root stands on its line.
    command: Option<(String, Lines)>,
    /// What each path from a root reaches.
    reached: Vec<(String, Reached)>,
    /// The modules bare in every file, in the order they are looked in.
    bare: Vec<File>,
    /// The modules of roles, in the order of their names
    /// (`language/library.md`, Roles).
    roles: Vec<File>,
    /// The errors of the roots and of the paths.
    diagnostics: Vec<Diagnostic<Location>>,
    /// The threads its files are read on, and a run of them checked on.
    threads: usize,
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

/// A file to load: the path it is shown by, and the one the file system
/// names it by.
#[derive(Clone)]
struct Wanted {
    shown: PathBuf,
    real: PathBuf,
    /// Whether it is the module `std.target`, which the compiler writes
    /// and nothing reads from disk.
    written: bool,
}

/// A path a file writes from a root: the names, the root first, and
/// where it stands.
struct Written {
    names: Vec<String>,
    place: Range<u32>,
}

/// What a name is in a directory.
#[derive(Clone, Copy)]
struct Entry {
    file: bool,
    folder: bool,
}

/// The loading of the files of a run.
struct Loader<'run> {
    roots: &'run [Root],
    /// Files read before the waves, by their real path: the modules bare
    /// in every file, whose names the roots are checked against.
    ready: Map<PathBuf, SourceFile>,
    texts: &'run Map<PathBuf, String>,
    target: Target,
    threads: usize,
    files: Vec<SourceFile>,
    /// The number of each file loaded or about to be, by its real path.
    numbers: Map<PathBuf, File>,
    /// The files of the next wave.
    wave: Vec<Wanted>,
    entries: Map<(PathBuf, String), Entry>,
    reached: Map<String, Reached>,
    diagnostics: Vec<Diagnostic<Location>>,
}

impl Sources {
    /// The files the paths name, and every file they reach through the
    /// roots: a path that is a directory names every `.lus` file under
    /// it. A root is a name and a directory. `texts` holds the text of a
    /// file, by its path as the file system names it, where it is not
    /// the one on disk. The run is for `target`. The files are read on
    /// `threads`, and a run of them is checked on as many.
    ///
    /// # Errors
    ///
    /// When a path or a file cannot be read.
    pub fn load(
        roots: &[(String, PathBuf)],
        paths: &[PathBuf],
        texts: &Map<PathBuf, String>,
        target: Target,
        threads: usize,
    ) -> Result<Self, ReadError> {
        let Given {
            mut roots,
            command,
            mut clashes,
        } = read_roots(roots);
        // The modules bare in every file are read first: a root named as
        // one of their `public` names is refused (LUS1013) before any
        // path is followed through it.
        let mut ready = Map::default();
        let mut bare_names = Set::default();
        if let Some(library) = roots.iter().find(|root| root.name == LIBRARY) {
            for name in BARE {
                let file = format!("{name}.lus");
                let real = library.directory.join(&file);
                if !real.is_file() {
                    continue;
                }
                let shown = library.shown.join(&file);
                let text = read_text(texts, &shown, &real)?;
                let shown = shown.to_string_lossy().into_owned();
                let read = SourceFile::new(shown, format!("{LIBRARY}.{name}"), text, Kept::Yes)?;
                for statement in whole_statements(&read.file) {
                    for name in luminus_names::exported(statement) {
                        bare_names.insert(statement.text(name).to_owned());
                    }
                }
                ready.insert(real, read);
            }
        }
        roots.retain(|root| {
            if !bare_names.contains(&root.name) {
                return true;
            }
            let message = Message::new(
                "the root `{name}` is named as a `public` name bare in every file, which it would hide",
            )
            .with("name", Value::Text(root.name.clone()));
            clashes.push((root.place.clone(), message));
            false
        });
        clashes.sort_by_key(|(place, _)| place.start);
        let mut named = Vec::new();
        for path in paths {
            collect(path, true, &mut named)?;
        }
        named.sort();
        let mut loader = Loader {
            roots: &roots,
            ready,
            texts,
            target,
            threads,
            files: Vec::new(),
            numbers: Map::default(),
            wave: Vec::new(),
            entries: Map::default(),
            reached: Map::default(),
            diagnostics: Vec::new(),
        };
        for shown in named {
            let real = std::fs::canonicalize(&shown).map_err(|error| ReadError::Unreadable {
                path: shown.to_string_lossy().into_owned(),
                error,
            })?;
            loader.want(Wanted {
                shown,
                real,
                written: false,
            });
        }
        let named = loader.wave.len();
        // The modules always in scope are loaded whoever reaches them.
        let mut bare = Vec::new();
        if let Some(library) = roots.iter().find(|root| root.name == LIBRARY) {
            for name in BARE {
                if loader.entry(&library.directory, name).file {
                    let file = format!("{name}.lus");
                    let number = loader.want(Wanted {
                        shown: library.shown.join(&file),
                        real: library.directory.join(&file),
                        written: false,
                    });
                    bare.push(number);
                }
            }
        }
        // So are the modules of roles: each file under the root `std` that
        // declares one.
        let mut roles = Vec::new();
        if let Some(library) = roots.iter().find(|root| root.name == LIBRARY) {
            let mut under = Vec::new();
            collect(&library.directory, false, &mut under)?;
            let mut found = Vec::new();
            let target = library.directory.join(format!("{TARGET}.lus"));
            for real in under.into_iter().filter(|real| *real != target) {
                let inside = real
                    .strip_prefix(&library.directory)
                    .expect("a file under a root")
                    .to_owned();
                let shown = library.shown.join(&inside);
                let module = loader.module(&Wanted {
                    shown: shown.clone(),
                    real: real.clone(),
                    written: false,
                });
                if !module.starts_with(&format!("{LIBRARY}.")) {
                    continue;
                }
                let declares = match loader.ready.get(&real) {
                    Some(read) => {
                        !roles_declared(&read.file.statements().collect::<Vec<_>>()).is_empty()
                    }
                    None => {
                        let text = read_text(texts, &shown, &real)?;
                        if !text.contains("#[role") {
                            continue;
                        }
                        let shown = shown.to_string_lossy().into_owned();
                        let read = SourceFile::new(shown, module.clone(), text, Kept::Yes)?;
                        let declares =
                            !roles_declared(&read.file.statements().collect::<Vec<_>>()).is_empty();
                        if declares && !loader.numbers.contains_key(&real) {
                            loader.ready.insert(real.clone(), read);
                        }
                        declares
                    }
                };
                if declares {
                    found.push((
                        module,
                        Wanted {
                            shown,
                            real,
                            written: false,
                        },
                    ));
                }
            }
            found.sort_by(|left, right| left.0.cmp(&right.0));
            roles = found
                .into_iter()
                .map(|(_, wanted)| loader.want(wanted))
                .collect();
        }
        while !loader.wave.is_empty() {
            loader.load_wave()?;
        }
        let Loader {
            mut files,
            reached,
            mut diagnostics,
            ..
        } = loader;
        let names: Vec<String> = bare
            .iter()
            .map(|file| files[file.index()].module.clone())
            .collect();
        for (index, file) in files.iter_mut().enumerate() {
            file.named = index < named;
            // A bare module has those before it in scope, and any other
            // file all of them.
            let own = bare.iter().position(|bare| bare.index() == index);
            let seen = own.unwrap_or(bare.len());
            let implicit = bare[..seen].iter().zip(&names).map(|(to, name)| Edge {
                to: Some(*to),
                place: None,
                path: name.clone(),
            });
            file.edges.splice(0..0, implicit);
        }
        waits_on_roles(&mut files, &roles);
        // An error about a root stands in the file after the last.
        let command_file = File::from_index(files.len());
        diagnostics.extend(clashes.into_iter().map(|(place, message)| {
            Diagnostic::new(
                Code::RootsClash,
                Location {
                    file: command_file,
                    start: place.start,
                    end: place.end,
                },
                message,
            )
            .found_by("syntax.md#modules-and-visibility")
        }));
        let mut reached: Vec<_> = reached.into_iter().collect();
        reached.sort_by(|left, right| left.0.cmp(&right.0));
        Ok(Self {
            files,
            roots,
            command,
            reached,
            bare,
            roles,
            diagnostics,
            threads,
        })
    }

    /// The files of the given paths and texts, in the order given, with
    /// nothing read from disk and no root.
    ///
    /// # Errors
    ///
    /// When a text has 2^32 bytes or more.
    pub fn from_texts(texts: Vec<(String, String)>) -> Result<Self, ReadError> {
        let files = texts
            .into_iter()
            .map(|(path, text)| {
                let mut file = SourceFile::new(path.clone(), path, text, Kept::No)?;
                file.named = true;
                Ok(file)
            })
            .collect::<Result<_, _>>()?;
        Ok(Self {
            files,
            roots: Vec::new(),
            command: None,
            reached: Vec::new(),
            bare: Vec::new(),
            roles: Vec::new(),
            diagnostics: Vec::new(),
            threads: crate::parallel::available_threads(),
        })
    }

    /// The threads a run of these files is checked on.
    #[must_use]
    pub(crate) fn threads(&self) -> usize {
        self.threads
    }

    /// The files, in the order of their numbers.
    pub fn files(&self) -> impl ExactSizeIterator<Item = File> + use<> {
        (0..self.files.len()).map(File::from_index)
    }

    /// A file whose statements the checker reads, with its syntax tree.
    #[must_use]
    pub(crate) fn reduced(&self, file: File) -> &ReducedFile {
        &self.files[file.index()].file
    }

    /// The path a file is shown by.
    #[must_use]
    pub(crate) fn path(&self, file: File) -> &str {
        &self.files[file.index()].path
    }

    /// Where a fix writes a file: a file a path of the run names, which
    /// the file system holds (`language/errors.md`, Fixes). None for any
    /// other: a file only reached, the module the compiler writes, and
    /// the roots.
    #[must_use]
    pub(crate) fn written_at(&self, file: File) -> Option<&Path> {
        let file = self.files.get(file.index())?;
        file.real.as_deref().filter(|_| file.named)
    }

    /// The name of the module a file is.
    #[must_use]
    pub(crate) fn module(&self, file: File) -> &str {
        &self.files[file.index()].module
    }

    /// Checks the run as a build whose root module is the file a path
    /// names: the file that holds `main` (`language/library.md`,
    /// `main`). False where no path names that file.
    pub fn build(&mut self, path: &Path) -> bool {
        let shown = path.to_string_lossy();
        let found = self
            .files
            .iter_mut()
            .find(|file| file.named && file.path == shown);
        match found {
            Some(file) => {
                file.root_module = true;
                true
            }
            None => false,
        }
    }

    /// Whether the file is the root module of a build.
    #[must_use]
    pub(crate) fn root_module(&self, file: File) -> bool {
        self.files
            .get(file.index())
            .is_some_and(|file| file.root_module)
    }

    /// Whether a path of the run names the file.
    #[must_use]
    pub(crate) fn named(&self, file: File) -> bool {
        self.files.get(file.index()).is_none_or(|file| file.named)
    }

    pub(crate) fn edges(&self, file: File) -> &[Edge] {
        &self.files[file.index()].edges
    }

    /// The names of the roots.
    pub(crate) fn roots(&self) -> impl Iterator<Item = &str> {
        self.roots.iter().map(|root| root.name.as_str())
    }

    /// What each path from a root reaches.
    pub(crate) fn reached(&self) -> &[(String, Reached)] {
        &self.reached
    }

    /// The modules bare in a file, in the order they are looked in.
    pub(crate) fn bare(&self, file: File) -> &[File] {
        let own = self.bare.iter().position(|bare| *bare == file);
        &self.bare[..own.unwrap_or(self.bare.len())]
    }

    /// The number of a file among the modules of roles, where it is one.
    pub(crate) fn role_module(&self, file: File) -> Option<u32> {
        self.roles
            .iter()
            .position(|role| *role == file)
            .map(|number| number as u32)
    }

    /// The one declaration of each role of the run, from the syntax of
    /// its modules of roles: the first in the order of their names, then
    /// of the statements. O(the attributes of those modules).
    pub(crate) fn roles(&self) -> Roles {
        Roles::new(self.roles.iter().map(|file| {
            let source = &self.files[file.index()];
            let statements: Vec<_> = source.file.statements().collect();
            (
                file.index() as u32,
                source.module.clone(),
                roles_declared(&statements),
            )
        }))
    }

    /// The declaration that plays a role in the run, where one does: the
    /// name of its module and its statement (`language/library.md`,
    /// Roles). O(the attributes of the modules of roles).
    #[must_use]
    pub fn role_declaration(&self, role: Role) -> Option<(&str, luminus_syntax::Statement<'_>)> {
        let roles = self.roles();
        let (module, statement) = roles.declaration(role)?;
        let file = &self.files[roles.file(module) as usize];
        let tree = file.file.tree();
        let statement = ((statement as usize) < tree.statements().len())
            .then(|| tree.statement(statement as usize))?;
        Some((&file.module, statement))
    }

    /// Whether a file is a module of a root, named by its path from the
    /// root: the module a path of another run reaches, whether or not a
    /// path of this run names it. O(the roots).
    pub(crate) fn rooted(&self, file: File) -> bool {
        let module = &self.files[file.index()].module;
        self.roots.iter().any(|root| {
            module
                .strip_prefix(root.name.as_str())
                .is_some_and(|rest| rest.starts_with('.'))
        })
    }

    /// Whether a file is a module of the library, the root `std`: its
    /// declarations may play roles, and its declared functions are
    /// instructions of the backend.
    pub(crate) fn library(&self, file: File) -> bool {
        self.roots.iter().any(|root| root.name == LIBRARY)
            && self.files[file.index()]
                .module
                .strip_prefix(LIBRARY)
                .is_some_and(|rest| rest.starts_with('.'))
    }

    /// The errors of the roots and of the paths written.
    pub(crate) fn diagnostics(&self) -> &[Diagnostic<Location>] {
        &self.diagnostics
    }
}

impl luminus_diagnostics::Sources for Sources {
    fn source(&self, file: File) -> Source<'_> {
        match (self.files.get(file.index()), &self.command) {
            (Some(file), _) => Source {
                path: &file.path,
                text: file.file.text(),
                lines: &file.lines,
            },
            (None, Some((text, lines))) => Source {
                path: COMMAND,
                text,
                lines,
            },
            (None, None) => unreachable!("a run with no root has no error about one"),
        }
    }
}

/// Whether a file's tree is kept for the runs after its own: a file a
/// root holds is, the program of a run is not.
#[derive(Clone, Copy)]
enum Kept {
    Yes,
    No,
}

/// A text parsed: its tree and its lines, or that it is too long.
type Parsed = Option<(Arc<ReducedFile>, Arc<Lines>)>;

/// Each text of a file a root held that a run of the process parsed,
/// with what it parsed to. A run that asks for a text another run is
/// parsing waits for it. O(1) expected to find a text, past hashing it.
static PARSED: LazyLock<Mutex<Map<String, Arc<OnceLock<Parsed>>>>> =
    LazyLock::new(|| Mutex::new(Map::default()));

/// The tree and the lines of a text. O(its bytes).
fn parse(text: String) -> Parsed {
    let lines = Lines::new(&text);
    let file = ReducedFile::parse(text).ok()?;
    Some((Arc::new(file), Arc::new(lines)))
}

impl SourceFile {
    fn new(path: String, module: String, text: String, kept: Kept) -> Result<Self, ReadError> {
        let parsed = match kept {
            Kept::No => parse(text),
            Kept::Yes => {
                let cell = {
                    let mut parsed = PARSED.lock().expect("no text is parsed under the lock");
                    match parsed.get(&text) {
                        Some(cell) => Arc::clone(cell),
                        None => Arc::clone(parsed.entry(text.clone()).or_default()),
                    }
                };
                cell.get_or_init(|| parse(text)).clone()
            }
        };
        match parsed {
            Some((file, lines)) => Ok(Self {
                path,
                real: None,
                file,
                lines,
                module,
                named: false,
                root_module: false,
                edges: Vec::new(),
            }),
            None => Err(ReadError::TooLong { path }),
        }
    }
}

/// The roots a run was given, read.
struct Given {
    /// The roots, the first of two that clash kept.
    roots: Vec<Root>,
    /// The text they are shown as, one on each line; none with no root.
    command: Option<(String, Lines)>,
    /// What is wrong with them (LUS1013), each with where its root
    /// stands in that text.
    clashes: Vec<(Range<u32>, Message)>,
}

/// The text of a file: the one given for its real path, or the one on
/// disk.
fn read_text(texts: &Map<PathBuf, String>, shown: &Path, real: &Path) -> Result<String, ReadError> {
    if let Some(text) = texts.get(real) {
        return Ok(text.clone());
    }
    let bytes = std::fs::read(real).map_err(|error| ReadError::Unreadable {
        path: shown.to_string_lossy().into_owned(),
        error,
    })?;
    // A byte that is no UTF-8 becomes U+FFFD, which starts no token, so
    // the lexer reports it where it stands.
    Ok(match String::from_utf8(bytes) {
        Ok(text) => text,
        Err(error) => String::from_utf8_lossy(error.as_bytes()).into_owned(),
    })
}

/// Reads the roots of a run: a root that is not a directory, two roots
/// with one name and one directory under two names are clashes.
fn read_roots(given: &[(String, PathBuf)]) -> Given {
    if given.is_empty() {
        return Given {
            roots: Vec::new(),
            command: None,
            clashes: Vec::new(),
        };
    }
    let mut text = String::new();
    let mut roots: Vec<Root> = Vec::new();
    let mut clashes = Vec::new();
    for (name, shown) in given {
        let start = text.len() as u32;
        text.push_str(&format!("--root {name}={}", shown.display()));
        let end = text.len() as u32;
        text.push('\n');
        let named = |text: &str| Value::Text(text.to_owned());
        let message = match std::fs::canonicalize(shown) {
            Ok(directory) if directory.is_dir() => {
                if roots.iter().any(|root| root.name == *name) {
                    Some(Message::new("two roots are named `{name}`").with("name", named(name)))
                } else if let Some(other) = roots.iter().find(|root| root.directory == directory) {
                    Some(
                        Message::new("the directory of `{name}` is the directory of `{other}`")
                            .with("name", named(name))
                            .with("other", named(&other.name)),
                    )
                } else {
                    roots.push(Root {
                        name: name.clone(),
                        shown: shown.clone(),
                        directory,
                        place: start..end,
                    });
                    None
                }
            }
            _ => Some(
                Message::new("the root `{name}` is no directory: {directory}")
                    .with("name", named(name))
                    .with("directory", named(&shown.to_string_lossy())),
            ),
        };
        clashes.extend(message.map(|message| (start..end, message)));
    }
    let lines = Lines::new(&text);
    Given {
        roots,
        command: Some((text, lines)),
        clashes,
    }
}

impl Loader<'_> {
    /// The number of a file, which is loaded with the next wave where it
    /// is new.
    fn want(&mut self, wanted: Wanted) -> File {
        if let Some(file) = self.numbers.get(&wanted.real) {
            return *file;
        }
        let file = File::from_index(self.files.len() + self.wave.len());
        self.numbers.insert(wanted.real.clone(), file);
        self.wave.push(wanted);
        file
    }

    /// What a name is in a directory, asked of the file system once.
    fn entry(&mut self, directory: &Path, name: &str) -> Entry {
        let key = (directory.to_owned(), name.to_owned());
        *self.entries.entry(key).or_insert_with(|| Entry {
            file: directory.join(format!("{name}.lus")).is_file(),
            folder: directory.join(name).is_dir(),
        })
    }

    /// The name of the module a file is: its path from the deepest root
    /// whose directory holds it, or the path it is shown by.
    fn module(&self, wanted: &Wanted) -> String {
        self.under_root(wanted)
            .unwrap_or_else(|| wanted.shown.to_string_lossy().into_owned())
    }

    /// The name of the module of a file a root holds: its path from the
    /// deepest root that holds it. None for a file no root holds.
    fn under_root(&self, wanted: &Wanted) -> Option<String> {
        let deepest = self
            .roots
            .iter()
            .filter(|root| wanted.real.starts_with(&root.directory))
            .max_by_key(|root| root.directory.components().count());
        deepest.and_then(|root| {
            let inside = wanted.real.strip_prefix(&root.directory).ok()?;
            let inside = inside.with_extension("");
            let mut name = root.name.clone();
            for step in inside.components() {
                name.push('.');
                name.push_str(&step.as_os_str().to_string_lossy());
            }
            Some(name)
        })
    }

    /// Reads, parses and scans the files of the wave on every thread,
    /// then follows the paths each writes, which fills the next wave.
    fn load_wave(&mut self) -> Result<(), ReadError> {
        let wave = std::mem::take(&mut self.wave);
        let names: Set<&str> = self.roots.iter().map(|root| root.name.as_str()).collect();
        let modules: Vec<(String, Kept)> = wave
            .iter()
            .map(|wanted| match self.under_root(wanted) {
                Some(module) => (module, Kept::Yes),
                None => (wanted.shown.to_string_lossy().into_owned(), Kept::No),
            })
            .collect();
        let (texts, target) = (self.texts, self.target);
        let ready: Vec<std::sync::Mutex<Option<SourceFile>>> = wave
            .iter()
            .map(|wanted| std::sync::Mutex::new(self.ready.remove(&wanted.real)))
            .collect();
        let items: Vec<_> = wave.iter().zip(&modules).zip(&ready).collect();
        let read = in_parallel(&items, self.threads, |((wanted, (module, kept)), ready)| {
            let read = ready.lock().expect("each file is read once").take();
            let mut file = match read {
                Some(file) => file,
                None => {
                    let text = if wanted.written {
                        crate::target::module(target)
                    } else {
                        read_text(texts, &wanted.shown, &wanted.real)?
                    };
                    let shown = wanted.shown.to_string_lossy().into_owned();
                    SourceFile::new(shown, module.clone(), text, *kept)?
                }
            };
            file.real = (!wanted.written).then(|| wanted.real.clone());
            // A file with a syntax error is not checked, and reaches what
            // its statements that parsed whole write, so that the errors
            // of the files only it reaches are reported too
            // (`language/errors.md`, What a run reports).
            let mut written = Vec::new();
            if !names.is_empty() {
                let statements = whole_statements(&file.file);
                for path in reaches(&statements, &names) {
                    let statement = statements[path.statement as usize];
                    let head = crate::check::bytes_of(statement, path.head);
                    let end = path.steps.last().map_or(head.end, |&last| {
                        crate::check::bytes_of(statement, At::Text(last.text())).end
                    });
                    let text = file.file.text();
                    let names =
                        std::iter::once(text[head.start as usize..head.end as usize].to_owned())
                            .chain(
                                path.steps
                                    .iter()
                                    .map(|&step| statement.text(step).to_owned()),
                            )
                            .collect();
                    written.push(Written {
                        names,
                        place: head.start..end,
                    });
                }
            }
            Ok((file, written))
        });
        // Every file of the wave has its number before a path is
        // followed, since a file a path reaches is numbered after them.
        let first = self.files.len();
        let mut paths = Vec::with_capacity(read.len());
        for outcome in read {
            let (file, written) = outcome?;
            self.files.push(file);
            paths.push(written);
        }
        for (index, written) in paths.into_iter().enumerate() {
            let number = File::from_index(first + index);
            for path in written {
                if let Some(edge) = self.follow(number, path) {
                    self.files[number.index()].edges.push(edge);
                }
            }
        }
        Ok(())
    }

    /// Follows a path from its root, a folder at a time, to the file it
    /// ends in. A path that ends in a folder or names a missing file is
    /// LUS1002, and a name that is both a file and a folder LUS1013. A
    /// root alone is no path: the check says what it is.
    fn follow(&mut self, from: File, written: Written) -> Option<Edge> {
        let roots = self.roots;
        let root = roots.iter().find(|root| root.name == written.names[0])?;
        let steps = &written.names[1..];
        if steps.is_empty() {
            return None;
        }
        if root.name == LIBRARY && steps == [TARGET] {
            let to = self.want(Wanted {
                shown: PathBuf::from(TARGET_SHOWN),
                real: root.directory.join(format!("{TARGET}.lus")),
                written: true,
            });
            let path = format!("{LIBRARY}.{TARGET}");
            self.reached
                .insert(path.clone(), Reached::File(to.index() as u32));
            return Some(Edge {
                to: Some(to),
                place: Some(written.place),
                path,
            });
        }
        let mut path = root.name.clone();
        let mut directory = root.directory.clone();
        let mut shown = root.shown.clone();
        let place = Location {
            file: from,
            start: written.place.start,
            end: written.place.end,
        };
        let named = |text: &str| Value::Text(text.to_owned());
        let broken = |path: String, place: Range<u32>| Edge {
            to: None,
            place: Some(place),
            path,
        };
        for step in steps {
            let entry = self.entry(&directory, step);
            path.push('.');
            path.push_str(step);
            match (entry.file, entry.folder) {
                (true, true) => {
                    self.diagnostics.push(
                        Diagnostic::new(
                            Code::RootsClash,
                            place,
                            Message::new(
                                "`{path}` is both the file `{name}.lus` and the folder `{name}` of \
                             {directory}",
                            )
                            .with("path", named(&path))
                            .with("name", named(step))
                            .with("directory", named(&shown.to_string_lossy())),
                        )
                        .found_by("syntax.md#modules-and-visibility"),
                    );
                    return Some(broken(path, written.place));
                }
                (true, false) => {
                    let file = format!("{step}.lus");
                    let to = self.want(Wanted {
                        shown: shown.join(&file),
                        real: directory.join(&file),
                        written: false,
                    });
                    self.reached
                        .insert(path.clone(), Reached::File(to.index() as u32));
                    return Some(Edge {
                        to: Some(to),
                        place: Some(written.place),
                        path,
                    });
                }
                (false, true) => {
                    self.reached.insert(path.clone(), Reached::Folder);
                    directory.push(step);
                    shown.push(step);
                }
                (false, false) => {
                    self.diagnostics.push(Diagnostic::new(
                        Code::PathReachesNoFile,
                        place,
                        Message::new(
                            "`{path}` names no file: {directory} has no `{name}.lus` and no \
                             folder `{name}`",
                        )
                        .with("path", named(&path))
                        .with("name", named(step))
                        .with("directory", named(&shown.to_string_lossy())),
                    ));
                    return Some(broken(path, written.place));
                }
            }
        }
        self.diagnostics.push(Diagnostic::new(
            Code::PathReachesNoFile,
            place,
            Message::new("`{path}` ends in the folder {directory}: a path ends in a file")
                .with("path", named(&path))
                .with("directory", named(&shown.to_string_lossy())),
        ));
        Some(broken(path, written.place))
    }
}

/// Adds the files a path names. A path the command names is taken
/// whatever its name; under a directory, only the `.lus` files.
/// Each file that no module of roles reaches waits on every module of
/// roles, as on the prelude, so it sees every role
/// (`language/library.md`, Roles). A module of roles, and a file one
/// reaches, sees the roles of what it reaches: so the waits add no
/// cycle. O(the files and their edges).
fn waits_on_roles(files: &mut [SourceFile], roles: &[File]) {
    let mut below_roles = vec![false; files.len()];
    let mut work: Vec<File> = roles.to_vec();
    while let Some(file) = work.pop() {
        if std::mem::replace(&mut below_roles[file.index()], true) {
            continue;
        }
        work.extend(files[file.index()].edges.iter().filter_map(|edge| edge.to));
    }
    let names: Vec<String> = roles
        .iter()
        .map(|file| files[file.index()].module.clone())
        .collect();
    for (index, file) in files.iter_mut().enumerate() {
        if below_roles[index] {
            continue;
        }
        for (role, name) in roles.iter().zip(&names) {
            if !file.edges.iter().any(|edge| edge.to == Some(*role)) {
                file.edges.push(Edge {
                    to: Some(*role),
                    place: None,
                    path: name.clone(),
                });
            }
        }
    }
}

// tidy(bounded): one level for each folder of a path, which the file system bounds by the length of
// a path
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

/// The statements of a file that hold no syntax error, in order.
/// O(the statements and the errors, and the sort of the errors).
fn whole_statements(file: &ReducedFile) -> Vec<Statement<'_>> {
    let tree = file.tree();
    let mut starts: Vec<u32> = tree.errors().iter().map(|error| error.start).collect();
    starts.sort_unstable();
    let mut next = starts.iter().peekable();
    tree.statements()
        .enumerate()
        .filter(|(_, statement)| {
            let bytes = statement.node_bytes(statement.root());
            while next.next_if(|&&start| start < bytes.start).is_some() {}
            !next.peek().is_some_and(|&&start| start < bytes.end)
        })
        .map(|(index, _)| file.statement(index))
        .collect()
}
