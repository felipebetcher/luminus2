//! What a name of the file and a path stand for, and the statements that
//! bind a name to what a path ends in (`language/syntax.md`, Definitions,
//! Modules and visibility).
//!
//! - **A name the block does not bind** is, in this order: a name a
//!   statement before its own gives the file; a root; a `public` name of
//!   a module bare in the file, the first that has it. Each is one
//!   lookup, as rustc's resolver reads its prelude as the last scope
//!   (`rustc_resolve`, `visit_scopes`).
//! - **A path** is a root or a name that stands for a module, then its
//!   fields, each a step: from a root, the text of the path so far, one
//!   lookup in the table whoever orders the run filled before any file
//!   was checked; from a module, one lookup of the field. It goes on while
//!   it stands on a root, a folder or a module, and ends at a member or a
//!   definition that failed, or where the steps run out. So a module is
//!   never a term: the form gets the member the path ends in.
//! - **A statement that binds a name to what a path ends in** makes no
//!   member: a pattern on a module, each entry the field of its name; and
//!   a definition with no declared type whose value is nothing but a path
//!   that ends in a module, or in a member of another module, its name
//!   that module or that member. Nothing new is defined and nothing
//!   unfolds, so a type exported again is the type.
//!
//! All of it reads the syntax, the names the blocks before give and the
//! modules of the run, each complete before the run: no term and no hole.
//!
//! Time: O(the steps written) for a path, a lookup each; O(the entries)
//! for a pattern on a module.

use std::sync::Arc;

use luminus_checker::Wrong;
use luminus_names::{Export, Failure, Found, Gives, Module, Names, Program, Reached, Stands};
use luminus_syntax::{Expression, Node, Pattern, Postfix, Statement, StatementForm, Token};

/// Where a fault of names stands.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Spot {
    Token(Token),
    Node(Node),
}

/// A fault of names: what is wrong, and where.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Misnamed {
    pub wrong: Wrong,
    pub at: Spot,
}

impl Misnamed {
    fn at_token(wrong: Wrong, token: Token) -> Misnamed {
        Misnamed {
            wrong,
            at: Spot::Token(token),
        }
    }

    fn at_node(wrong: Wrong, node: Node) -> Misnamed {
        Misnamed {
            wrong,
            at: Spot::Node(node),
        }
    }
}

/// What a name the block does not bind stands for.
#[derive(Clone, Copy)]
pub(crate) enum OfFile<'b> {
    /// A name of the file, or a `public` name of a module bare in it.
    Stands(&'b Stands),
    /// A root, at the head of a path.
    Root,
}

/// The names of a file and the modules of its run, as a statement reads
/// them.
#[derive(Clone, Copy)]
pub(crate) struct FileScope<'b> {
    pub names: &'b Names,
    pub program: &'b Program,
    /// The statement the names are read at, by its index among the
    /// statements of the file: a name of the file is seen from the
    /// statement after the one that gives it.
    pub before: u32,
}

impl<'b> FileScope<'b> {
    /// What `written`, a name the block does not bind, stands for: a name
    /// of the file, then a root, then a `public` name of a module bare in
    /// the file. No root is named as a `public` name bare in every file
    /// (LUS1013), so the last two are one scope outside the file.
    pub(crate) fn of_file(self, written: &str) -> Option<OfFile<'b>> {
        if let Some(stands) = self.names.named_before(written, self.before) {
            return Some(OfFile::Stands(stands));
        }
        if self.program.is_root(written) {
            return Some(OfFile::Root);
        }
        self.names.bare(written).map(OfFile::Stands)
    }

    /// What the path from `start`, the name `head`, through the fields
    /// `steps` stands for, and how many of them it took: it follows the
    /// steps while it stands on a root, a folder or a module, and ends at
    /// a member or a definition that failed, or at a module where the
    /// steps run out. O(the steps taken).
    pub(crate) fn through(
        self,
        statement: Statement<'_>,
        (head, start): (Token, OfFile<'b>),
        steps: &[Token],
    ) -> Result<(&'b Stands, usize), Misnamed> {
        let mut standing = match start {
            OfFile::Stands(stands @ Stands::Module(module)) => Standing::Module(stands, module),
            OfFile::Stands(stands) => return Ok((stands, 0)),
            OfFile::Root => Standing::Root(statement.token_text(head).to_owned()),
        };
        let mut taken = 0;
        loop {
            let step = steps.get(taken).copied();
            match standing {
                Standing::Root(mut path) => {
                    // A root or a folder is only the head of a path.
                    let Some(step) = step else {
                        let last = steps.last().copied().unwrap_or(head);
                        return Err(Misnamed::at_token(Wrong::ModuleWhereValueIsAsked, last));
                    };
                    taken += 1;
                    path.push('.');
                    path.push_str(statement.token_text(step));
                    // A path the order of the run did not read is no path
                    // the syntax writes.
                    let unread = Misnamed::at_token(Wrong::Malformed, step);
                    standing = match self.program.reached(&path).ok_or(unread)? {
                        Reached::Folder => Standing::Root(path),
                        Reached::File(file) => match self.program.module(file).ok_or(unread)? {
                            stands @ Stands::Module(module) => Standing::Module(stands, module),
                            _ => return Err(unread),
                        },
                    };
                }
                Standing::Module(reached, module) => {
                    let Some(step) = step else {
                        return Ok((reached, taken));
                    };
                    taken += 1;
                    standing = match field(module, statement, step)? {
                        stands @ Stands::Module(inner) => Standing::Module(stands, inner),
                        stands => return Ok((stands, taken)),
                    };
                }
            }
        }
    }
}

/// Where a path stands before its next step.
enum Standing<'b> {
    /// Under a root: the text of the path so far.
    Root(String),
    /// A module, and what stands for it.
    Module(&'b Stands, &'b Arc<Module>),
}

/// What the field `step` of `module` stands for: LUS1005 where the
/// module has it and does not export it, LUS2011 where it has it not.
fn field<'b>(
    module: &'b Module,
    statement: Statement<'_>,
    step: Token,
) -> Result<&'b Stands, Misnamed> {
    match module.field(statement.token_text(step)) {
        (Found::Public, Some(stands)) => Ok(stands),
        (Found::Private, _) => Err(Misnamed::at_token(Wrong::NotExported, step)),
        _ => Err(Misnamed::at_token(Wrong::NoSuchField, step)),
    }
}

/// The name at the head of `node` and its steps, where `node` is nothing
/// but a path: `name`, or `name.step.step`.
pub(crate) fn path_of(statement: Statement<'_>, node: Node) -> Option<(Token, Vec<Token>)> {
    match statement.expression(node) {
        Expression::Name(name) => Some((name, Vec::new())),
        Expression::Operand { primary, postfixes } => {
            let Expression::Name(name) = statement.expression(primary) else {
                return None;
            };
            let steps = postfixes
                .into_iter()
                .map(|postfix| match statement.postfix(postfix) {
                    Postfix::Field(step) => Some(step),
                    _ => None,
                })
                .collect::<Option<Vec<Token>>>()?;
            Some((name, steps))
        }
        _ => None,
    }
}

/// What a statement that makes no member binds: the names it gives the
/// file, and its fault, where it has one. A name whose field failed is
/// bound to that failure, so what mentions it rests on the fault.
#[derive(Clone)]
pub struct Bound {
    pub exports: Vec<Export>,
    pub fault: Option<Misnamed>,
}

/// What a statement of the top level, the `index`th of its file, binds
/// where it makes no member: the name of each entry of a pattern on a
/// module, or the name of a definition with no declared type whose value
/// is nothing but a path that ends in a module or in a member of another
/// module. None for a statement that defines a member.
pub fn bound(
    statement: Statement<'_>,
    index: u32,
    (names, program): (&Names, &Program),
) -> Option<Bound> {
    let scope = FileScope {
        names,
        program,
        before: index,
    };
    let failed = |fault| Bound {
        exports: Vec::new(),
        fault: Some(fault),
    };
    match statement.statement(statement.root()) {
        StatementForm::Binding { pattern, value, .. } => {
            Some(module_pattern(statement, index, scope, (pattern, value)).unwrap_or_else(failed))
        }
        StatementForm::Definition {
            name,
            public,
            declared_type: None,
            value,
            ..
        } => {
            let stands = match stands_for(statement, scope, value) {
                Ok(Some(stands)) => stands,
                Ok(None) => return None,
                Err(misnamed) => return Some(failed(misnamed)),
            };
            Some(match new_name(statement, scope, name) {
                Ok(()) => Bound {
                    exports: vec![Export {
                        name: statement.token_text(name).to_owned(),
                        statement: index,
                        public,
                        gives: Gives::Alias(stands.clone()),
                    }],
                    fault: None,
                },
                Err(misnamed) => failed(misnamed),
            })
        }
        _ => None,
    }
}

/// What `value` stands for where it is nothing but a path that ends in a
/// module or in a member of another module; none for any other value,
/// which defines a member.
fn stands_for<'b>(
    statement: Statement<'_>,
    scope: FileScope<'b>,
    value: Node,
) -> Result<Option<&'b Stands>, Misnamed> {
    let Some((head, steps)) = path_of(statement, value) else {
        return Ok(None);
    };
    let Some(start) = scope.of_file(statement.token_text(head)) else {
        return Ok(None);
    };
    let of_another = |stands: &Stands| match stands {
        Stands::Member(block, _) => scope.program.home(Arc::as_ptr(block) as usize).is_some(),
        Stands::Module(_) => true,
        Stands::Failed(_) => false,
    };
    match start {
        OfFile::Stands(stands) if steps.is_empty() => Ok(Some(stands).filter(|s| of_another(s))),
        OfFile::Stands(Stands::Member(..) | Stands::Failed(_)) => Ok(None),
        start => {
            let (stands, taken) = scope.through(statement, (head, start), &steps)?;
            Ok((taken == steps.len()).then_some(stands))
        }
    }
}

/// The definition that failed which the name or the path at `node` of
/// the `index`th statement stands for, where it stands for one.
/// O(the steps of the path).
pub(crate) fn failure_at(
    statement: Statement<'_>,
    index: u32,
    node: Node,
    (names, program): (&Names, &Program),
) -> Option<Failure> {
    let scope = FileScope {
        names,
        program,
        before: index,
    };
    let (head, steps) = path_of(statement, node)?;
    let start = scope.of_file(statement.token_text(head))?;
    match scope.through(statement, (head, start), &steps).ok()? {
        (Stands::Failed(failure), _) => Some(failure.clone()),
        _ => None,
    }
}

/// The member of a block before it that the path `head`, then `steps`, of
/// the `index`th statement stands for, by its key in the table of
/// instances (`luminus_names::Key`), where it stands for one. A name the
/// statement's own block binds is not read here: the caller tells those
/// apart. O(the steps of the path).
pub(crate) fn member_at(
    statement: Statement<'_>,
    index: u32,
    (head, steps): (Token, &[Token]),
    (names, program): (&Names, &Program),
) -> Option<luminus_names::Key> {
    let scope = FileScope {
        names,
        program,
        before: index,
    };
    let start = scope.of_file(statement.token_text(head))?;
    match scope.through(statement, (head, start), steps).ok()? {
        (Stands::Member(block, member), taken) if taken == steps.len() => {
            Some((Arc::as_ptr(block) as usize, *member))
        }
        _ => None,
    }
}

/// A pattern on a module at the top level: each entry binds a name of
/// the file to the field of that name, `name = other` binding `other`,
/// and `public` before an entry exports the name the file binds. An entry
/// that is no name, or binds a name again, binds nothing; one whose field
/// fails binds its name to that failure. Its fault is the first, in the
/// order written; a value that is no module is the fault of the whole.
fn module_pattern(
    statement: Statement<'_>,
    index: u32,
    scope: FileScope<'_>,
    (pattern, value): (Node, Node),
) -> Result<Bound, Misnamed> {
    let no_module = Misnamed::at_node(Wrong::StatementNotAllowedHere, value);
    let Pattern::Tuple { fields } = statement.pattern(pattern) else {
        return Err(no_module);
    };
    let Some(Stands::Module(module)) = stands_for(statement, scope, value)? else {
        return Err(no_module);
    };
    let mut exports: Vec<Export> = Vec::new();
    let mut fault = None;
    for entry in fields {
        let entry = statement.entry(entry);
        let Pattern::Name(name) = statement.pattern(entry.value) else {
            let wrong = Wrong::StatementNotAllowedHere;
            fault = fault.or(Some(Misnamed::at_node(wrong, entry.value)));
            continue;
        };
        let written = statement.token_text(name);
        let again = match exports.iter().any(|export| export.name == written) {
            true => Err(Misnamed::at_token(Wrong::DefinedTwice, name)),
            false => new_name(statement, scope, name),
        };
        if let Err(misnamed) = again {
            fault = fault.or(Some(misnamed));
            continue;
        }
        let stands = match field(module, statement, entry.name.unwrap_or(name)) {
            Ok(stands) => stands.clone(),
            Err(misnamed) => {
                fault = fault.or(Some(misnamed));
                Stands::Failed(Failure {
                    module: Arc::from(scope.names.module_name()),
                    statement: index,
                })
            }
        };
        exports.push(Export {
            name: written.to_owned(),
            statement: index,
            public: entry.public,
            gives: Gives::Alias(stands),
        });
    }
    Ok(Bound { exports, fault })
}

/// LUS1007 where a statement before this one gives the file `name`.
fn new_name(statement: Statement<'_>, scope: FileScope<'_>, name: Token) -> Result<(), Misnamed> {
    match scope
        .names
        .named_before(statement.token_text(name), scope.before)
    {
        Some(_) => Err(Misnamed::at_token(Wrong::DefinedTwice, name)),
        None => Ok(()),
    }
}
