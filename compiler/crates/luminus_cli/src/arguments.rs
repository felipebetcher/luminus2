//! The arguments of the command, read by hand.
//!
//! Time and space: O(the arguments).

use std::path::PathBuf;

use luminus_rules::{Budget, Limits};

use luminus_target::Target;

/// The rounds of `--fix` where the command sets none: a bound that only
/// stops a compiler whose fixes bring each other back, as ruff's 100.
// tidy(constant): a bound of the run, which only stops: the rounds of `--fix` where the command
// sets none, `--budget rounds=N`. At it the run says it stopped, and the files hold the last round
// that held
const ROUNDS: u32 = 100;

/// How the command is used. A command to come, as `run`, is one more line
/// here and one more variant of `Command`.
pub(crate) const USAGE: &str = "\
usage: luminus check [--root NAME=DIRECTORY]... [--target TARGET]
                     [--budget NAME=N]... [--format text|json]
                     [--deny-warnings] [--fix] PATH...
       luminus build [--root NAME=DIRECTORY]... [--target TARGET]
                     [--budget NAME=N]... [--format text|json]
                     [--deny-warnings] FILE
       luminus dump core [--root NAME=DIRECTORY]... [--target TARGET]
                         [--budget NAME=N]... PATH...
       luminus dump copies [--root NAME=DIRECTORY]... [--target TARGET]
                           [--budget NAME=N]... FILE
       luminus codes

check   reports the errors and the warnings of the files; a PATH that is a
        directory names every .lus file under it, and a root names a
        directory whose files a path NAME.folder.file reaches; the run is
        for a TARGET, arm64-apple or x86_64-linux, this machine where none
        is given, and the root std holds the module std.target for it; a
        budget of the run is set to N, NAME one of steps, stack, space,
        unfoldings, operations, merges and splits, and passing one is
        LUS9002, or rounds; with --fix, the fixes are applied in rounds to the
        files the paths name, each round checked again, at most rounds
        rounds, 100 where no budget sets it
build   checks FILE as `check` does, as the root module of a build, the
        file that holds `main`; it makes no code yet
dump core
        checks the files as `check` does, and writes each definition of
        the files the paths name as the core holds it: every call by its
        name, every argument, every constructor with its type
dump copies
        checks FILE as `build` does, and writes the copies the build
        runs from `main`, with only what runs left in them, and the
        declared functions they call with their C prototypes
codes   lists every code with what it names and the sections of its rule

exit status: 0 with no error, 1 with an error in the files, 2 on a wrong use
";

/// What a run was asked to do.
pub(crate) enum Command {
    Check(Check),
    /// `build`, with the arguments of `check`, but `--fix` and its
    /// rounds, and one path, the root module.
    Build(Check),
    /// `dump core`, with the arguments of `check`, but `--fix` and its
    /// rounds.
    DumpCore(Check),
    /// `dump copies`, with the arguments of `build`.
    DumpCopies(Check),
    Codes,
}

/// The arguments of `check`.
pub(crate) struct Check {
    pub(crate) format: Format,
    pub(crate) deny_warnings: bool,
    /// The roots, each a name and a directory, in the order given.
    pub(crate) roots: Vec<(String, PathBuf)>,
    /// The machine the run is for.
    pub(crate) target: Target,
    /// The budgets of the run: the default of each, but those given.
    pub(crate) limits: Limits,
    /// Whether the fixes are applied, and in how many rounds at most.
    pub(crate) fix: bool,
    pub(crate) rounds: u32,
    pub(crate) paths: Vec<PathBuf>,
}

/// The form the diagnostics are written in.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Format {
    Text,
    Json,
}

/// A wrong use of the command, in words.
pub(crate) struct WrongUse(pub(crate) String);

/// Reads the arguments after the name of the program. An option may stand
/// before or after the paths.
pub(crate) fn read(arguments: &[String]) -> Result<Command, WrongUse> {
    let wrong = |text: String| Err(WrongUse(text));
    let Some((command, rest)) = arguments.split_first() else {
        return wrong("no command".to_owned());
    };
    match command.as_str() {
        "codes" if rest.is_empty() => Ok(Command::Codes),
        "codes" => wrong("`codes` takes no argument".to_owned()),
        "dump" => match rest.split_first() {
            Some((core, rest)) if core == "core" => {
                let check = checked("dump core", rest)?;
                if check.fix {
                    return wrong("`dump core` takes no `--fix`".to_owned());
                }
                Ok(Command::DumpCore(check))
            }
            Some((copies, rest)) if copies == "copies" => {
                let check = checked("dump copies", rest)?;
                if check.fix {
                    return wrong("`dump copies` takes no `--fix`".to_owned());
                }
                if check.paths.len() != 1 {
                    return wrong("`dump copies` takes one file, the root module".to_owned());
                }
                Ok(Command::DumpCopies(check))
            }
            _ => wrong("`dump` takes `core` or `copies`".to_owned()),
        },
        "check" => Ok(Command::Check(checked("check", rest)?)),
        "build" => {
            let check = checked("build", rest)?;
            if check.fix {
                return wrong("`build` takes no `--fix`".to_owned());
            }
            if check.paths.len() > 1 {
                return wrong("`build` takes one file, the root module".to_owned());
            }
            Ok(Command::Build(check))
        }
        other => wrong(format!("unknown command `{other}`")),
    }
}

/// The arguments of `check`, which `build` and `dump core` take too, the
/// command named for what it says of a wrong use.
fn checked(command: &str, rest: &[String]) -> Result<Check, WrongUse> {
    let wrong = |text: String| Err(WrongUse(text));
    let mut target = None;
    let mut check = Check {
        format: Format::Text,
        deny_warnings: false,
        roots: Vec::new(),
        target: Target::Arm64Apple,
        limits: Limits::default(),
        fix: false,
        rounds: ROUNDS,
        paths: Vec::new(),
    };
    let mut rest = rest.iter();
    while let Some(argument) = rest.next() {
        match argument.as_str() {
            "--deny-warnings" => check.deny_warnings = true,
            "--fix" => check.fix = true,
            "--target" => match rest.next().and_then(|name| Target::named(name)) {
                Some(named) => target = Some(named),
                None => {
                    return wrong("`--target` takes `arm64-apple` or `x86_64-linux`".to_owned());
                }
            },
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
                    let value = value.parse::<u64>().ok()?;
                    if name == "rounds" {
                        return Some((None, value));
                    }
                    Some((Some(Budget::named(name)?), value))
                });
                match read {
                    Some((Some(budget), value)) => {
                        check.limits = check.limits.with(budget, value);
                    }
                    Some((None, value)) => {
                        check.rounds = u32::try_from(value).unwrap_or(u32::MAX);
                    }
                    None => {
                        return wrong(
                            "`--budget` takes `NAME=N`, NAME one of steps, stack, space, \
                             unfoldings, operations, merges, splits and rounds"
                                .to_owned(),
                        );
                    }
                }
            }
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
        return wrong(format!("`{command}` takes at least one path"));
    }
    check.target = match target.or_else(Target::host) {
        Some(target) => target,
        None => {
            return wrong(
                "this machine is no target: name one with `--target arm64-apple` or \
                 `--target x86_64-linux`"
                    .to_owned(),
            );
        }
    };
    Ok(check)
}
