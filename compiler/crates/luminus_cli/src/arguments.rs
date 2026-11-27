//! The arguments of the command, read by hand.
//!
//! Time and space: O(the arguments).

use std::path::PathBuf;

use luminus_kernel::{Budget, Limits};

/// How the command is used. A command to come, as `build` or `run`, is one
/// more line here and one more variant of `Command`.
pub const USAGE: &str = "\
usage: luminus check [--root NAME=DIRECTORY]... [--budget NAME=N]...
                     [--records DIRECTORY] [--format text|json]
                     [--deny-warnings] PATH...
       luminus dump core [--root NAME=DIRECTORY]... [--budget NAME=N]...
                         [--records DIRECTORY] PATH...
       luminus codes

check   reports the errors and the warnings of the files; a PATH that is a
        directory names every .lus file under it, and a root names a
        directory whose files a path NAME.folder.file reaches; a budget
        of the run is set to N, NAME one of steps, stack, space,
        unfoldings, operations, merges and splits, and passing one is LUS9002;
        with records, the run keeps a record of each block it checks in
        that directory, and takes a block from its record where what the
        block read is the same: what the run reports is the same
dump core
        checks the files as `check` does, and writes each definition of
        the files the paths name as the core holds it: every call by its
        name, every argument, every constructor with its type
codes   lists every code with what it names and the sections of its rule

exit status: 0 with no error, 1 with an error in the files, 2 on a wrong use
";

/// What a run was asked to do.
pub enum Command {
    Check(Check),
    /// `dump core`, with the arguments of `check`.
    DumpCore(Check),
    Codes,
}

/// The arguments of `check`.
pub struct Check {
    pub format: Format,
    pub deny_warnings: bool,
    /// The roots, each a name and a directory, in the order given.
    pub roots: Vec<(String, PathBuf)>,
    /// The budgets of the run: the default of each, but those given.
    pub limits: Limits,
    /// Where the run keeps its records, if anywhere.
    pub records: Option<PathBuf>,
    pub paths: Vec<PathBuf>,
}

/// The form the diagnostics are written in.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Format {
    Text,
    Json,
}

/// A wrong use of the command, in words.
pub struct WrongUse(pub String);

/// Reads the arguments after the name of the program. An option may stand
/// before or after the paths.
pub fn read(arguments: &[String]) -> Result<Command, WrongUse> {
    let wrong = |text: String| Err(WrongUse(text));
    let Some((command, rest)) = arguments.split_first() else {
        return wrong("no command".to_owned());
    };
    match command.as_str() {
        "codes" if rest.is_empty() => Ok(Command::Codes),
        "codes" => wrong("`codes` takes no argument".to_owned()),
        "dump" => match rest.split_first() {
            Some((core, rest)) if core == "core" => Ok(Command::DumpCore(checked(rest)?)),
            _ => wrong("`dump` takes `core`".to_owned()),
        },
        "check" => Ok(Command::Check(checked(rest)?)),
        other => wrong(format!("unknown command `{other}`")),
    }
}

/// The arguments of `check`, which `dump core` takes too.
fn checked(rest: &[String]) -> Result<Check, WrongUse> {
    let wrong = |text: String| Err(WrongUse(text));
    let mut check = Check {
        format: Format::Text,
        deny_warnings: false,
        roots: Vec::new(),
        limits: Limits::default(),
        records: None,
        paths: Vec::new(),
    };
    let mut rest = rest.iter();
    while let Some(argument) = rest.next() {
        match argument.as_str() {
            "--deny-warnings" => check.deny_warnings = true,
            "--root" => {
                let root = rest.next().and_then(|root| root.split_once('='));
                match root {
                    Some((name, directory)) if !name.is_empty() => {
                        check
                            .roots
                            .push((name.to_owned(), PathBuf::from(directory)));
                    }
                    _ => return wrong("`--root` takes `NAME=DIRECTORY`".to_owned()),
                }
            }
            "--budget" => {
                let budget = rest.next().and_then(|budget| budget.split_once('='));
                let read = budget.and_then(|(name, value)| {
                    Some((Budget::named(name)?, value.parse::<u64>().ok()?))
                });
                match read {
                    Some((budget, value)) => {
                        check.limits = check.limits.with(budget, value);
                    }
                    None => {
                        return wrong(
                            "`--budget` takes `NAME=N`, NAME one of steps, stack, space, \
                             unfoldings, operations, merges and splits"
                                .to_owned(),
                        );
                    }
                }
            }
            "--records" => match rest.next() {
                Some(directory) => check.records = Some(PathBuf::from(directory)),
                None => return wrong("`--records` takes `DIRECTORY`".to_owned()),
            },
            "--format" => {
                check.format = match rest.next().map(String::as_str) {
                    Some("text") => Format::Text,
                    Some("json") => Format::Json,
                    _ => return wrong("`--format` takes `text` or `json`".to_owned()),
                };
            }
            option if option.starts_with('-') => {
                return wrong(format!("unknown option `{option}`"));
            }
            path => check.paths.push(PathBuf::from(path)),
        }
    }
    if check.paths.is_empty() {
        return wrong("`check` takes at least one path".to_owned());
    }
    Ok(check)
}
