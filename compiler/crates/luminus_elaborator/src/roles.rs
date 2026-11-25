//! The one lookup of each role the compiler reads (`language/library.md`,
//! Roles), and the check of a declaration that plays one. The roles, their
//! names and the run's table of their declarations are `luminus_names`'
//! (`roles.rs`).
//!
//! Who plays each role is found three ways, each held once:
//! - the run's table (`Roles`, in `Program`), the module and the statement
//!   of the one declaration of each role, made from the syntax when the
//!   run loads (`declared`): a second declaration is LUS1007 where it is
//!   read (`attributes.rs`), and plays nothing;
//! - the roles a module plays, by its block and member, in its `Names`,
//!   added as each of its blocks is admitted (`Elaborated::roles`);
//! - the roles the block in work plays, in the `Elaboration`.
//!
//! `Elaboration::role` reads them: the file's own, then those of the
//! module the table names, where that module is below the file (`Below`).
//! A module of roles sees the roles of what it reaches; every other file
//! waits on every module of roles, so sees each role.
//!
//! A role the elaborator writes into terms has the type it is read at,
//! written beside its variant as source text (`Expected`). A
//! declaration that plays it is checked against it where it is declared
//! (`fits_expected`), so a declaration of the wrong shape is refused at
//! its attribute and not at a use. A role whose kernel `Known` reads all
//! of it has no text; one whose rule reads less, as an instruction is read
//! by its kind, has both, and each is checked.
//!
//! Time: O(1) for a lookup. The texts are parsed once in a process, and
//! `fits_expected` costs the walk of the text and one conversion.

use std::sync::{Arc, OnceLock};

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_kernel::{Asked, Conversion, Environment, Typed, Value, Wrong};
use luminus_syntax::{BinderForm, Expression, Node, Statement, StatementForm, SyntaxTree};
use luminus_terms::{Block, Member, Read, Stating, Term, Unknown};

use crate::elaboration::{Ck, Elab, Elaboration, Stop, node as at_node};
use crate::expression::{own, role_mention};
use crate::names::Stands;
use crate::scoped::{Scoped, during};
pub use luminus_names::{Role, Roles, declared};
use luminus_structures::Map;

/// The role whose expected type the walk reads, and the member that
/// plays it, which its own name in the text stands for.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Reading {
    role: Role,
    member: Member,
    /// A role the text reads that the run does not play.
    missing: Option<Role>,
}

/// Every expected type, parsed once in a process: an `external` for each
/// part, by its role and its constructor.
struct Texts {
    tree: SyntaxTree,
    statements: Map<(Role, Option<u32>), usize>,
}

fn texts() -> &'static Texts {
    static TEXTS: OnceLock<Texts> = OnceLock::new();
    TEXTS.get_or_init(|| {
        let mut source = String::new();
        let mut statements = Map::default();
        for &role in Role::ALL {
            let Some(expected) = role.expected() else {
                continue;
            };
            let constructors = expected
                .constructors
                .iter()
                .map(|&(number, text)| (Some(number), text));
            for (part, text) in std::iter::once((None, expected.type_)).chain(constructors) {
                statements.insert((role, part), statements.len());
                source.push_str("external expected: ");
                source.push_str(text);
                source.push_str(";\n");
            }
        }
        let tree = luminus_syntax::parse(source).expect("the expected types are short");
        assert!(
            tree.errors().is_empty(),
            "an expected type of a role does not parse: {:?}",
            tree.errors()
        );
        Texts { tree, statements }
    })
}

/// The names of the binders of a role's expected type, in the order its
/// text writes them: what a call the elaborator writes names, read at
/// their places (`expression.rs`, `call_written`). None for a role with
/// no text, or one whose type is no function type.
pub(crate) fn binder_names(role: Role) -> Option<Vec<Option<&'static str>>> {
    role.expected()?;
    let (statement, node) = text(role, None);
    let Expression::Function { binders, .. } = statement.expression(node) else {
        return None;
    };
    Some(
        binders
            .map(|binder| match statement.binder(binder) {
                BinderForm::Binder { name, .. } | BinderForm::Given { name, .. } => {
                    Some(statement.token_text(name))
                }
                BinderForm::Variadic | BinderForm::Error => None,
            })
            .collect(),
    )
}

/// The statement of a part of an expected type, and the node of its type.
fn text(role: Role, part: Option<u32>) -> (Statement<'static>, Node) {
    let texts = texts();
    let index = texts.statements[&(role, part)];
    let statement = texts
        .tree
        .statements()
        .nth(index)
        .expect("each part is a statement");
    let StatementForm::External { declared_type, .. } = statement.statement(statement.root())
    else {
        unreachable!("each part is an `external`");
    };
    (statement, declared_type)
}

/// Checks a member that plays a role against the role's expected type
/// (Agda's `BUILTIN`, `Agda.TypeChecking.Rules.Builtin`, checked against
/// the type its table writes): the walk reads the text by role, the
/// kernel converts it with the declared type, which fills its holes,
/// and the binders of both agree in mark and in whether a call writes
/// them, which is how a call places its entries. Their names are not
/// compared: a call the elaborator writes names the binders of the text,
/// read at the place they have in it (`binder_names`, `expression.rs`,
/// `call_written`), so a declaration names its binders as it likes. A
/// `type` is checked so at its former and at each
/// constructor the text lists, a constructor binder by binder. What does not fit is LUS1015 at the
/// attribute, and a role the text reads that the run does not play is
/// LUS1004 there. Nothing the walk did stays.
///
/// Time: the walk of the text and one conversion, O(the nodes of the two
/// types), for each part.
pub(crate) fn fits_expected(
    check: &mut Ck<'_>,
    role: Role,
    member: Member,
    attribute: Node,
) -> Elab<()> {
    let Some(expected) = role.expected() else {
        return Ok(());
    };
    let mut parts = vec![(None, expected.type_, member)];
    for &(number, text) in expected.constructors {
        let constructor = check
            .run()
            .constructors(None, member)
            .and_then(|constructors| constructors.get(number as usize))
            .map(|constructor| constructor.member);
        let Some(constructor) = constructor else {
            return Err(differs(check, role, attribute, text));
        };
        parts.push((Some(number), text, constructor));
    }
    for (part, written, of) in parts {
        let (fits, missing) = part_fits(check, (role, member), part, of)?;
        if let Some(missing) = missing {
            return Err(not_played(check, role, missing, attribute));
        }
        if !fits {
            return Err(differs(check, role, attribute, written));
        }
    }
    Ok(())
}

/// LUS1004 at the attribute of a role: it reads `missing` beside it,
/// which the run does not play where it is declared.
pub(crate) fn not_played(check: &mut Ck<'_>, role: Role, missing: Role, attribute: Node) -> Stop {
    check.run_mut().error(
        Code::UnknownName,
        at_node(attribute),
        Message::new(
            "the role `{role}` reads the role `{missing}` beside it, which no declaration of this run plays",
        )
        .with("role", Named::Text(role.name().to_owned()))
        .with("missing", Named::Text(missing.name().to_owned())),
    )
}

/// LUS1015: the declaration is not of the type its role is read at.
fn differs(check: &mut Ck<'_>, role: Role, attribute: Node, expected: &str) -> Stop {
    check.run_mut().error(
        Code::AttributeDoesNotFit,
        at_node(attribute),
        Message::new("the role `{role}` is read at `{expected}`, and this declaration is not")
            .with("role", Named::Text(role.name().to_owned()))
            .with("expected", Named::Text(expected.to_owned())),
    )
}

/// Whether the member `of` has the type of a part of the expected type
/// of a role, and a role the text reads that the run does not play.
fn part_fits(
    check: &mut Ck<'_>,
    (role, member): (Role, Member),
    part: Option<u32>,
    of: Member,
) -> Elab<(bool, Option<Role>)> {
    let declared = check
        .run()
        .writer
        .declaration(of)
        .ok_or(Wrong::Malformed)?
        .type_();
    let (statement, node) = text(role, part);
    // What the comparison does is never kept: it only reads whether the
    // two fit.
    let tried = crate::elaboration::attempt(check, |check| {
        let run = check.run_mut();
        let statement = std::mem::replace(&mut run.statement, statement);
        let context = std::mem::take(&mut run.context);
        let reading = Reading {
            role,
            member,
            missing: None,
        };
        let setting = (
            Scoped::STATEMENT.to(crate::scoped::OfStatement::default()),
            Scoped::READING_ROLE.to(Some(reading)),
        );
        let (fits, missing) = during(check, setting, |check| {
            let first = check.run().unknowns.len();
            let fits = compared(check, node, declared, first, part.is_some());
            let missing = check
                .run()
                .scoped
                .reading_role()
                .and_then(|reading| reading.missing);
            (fits, missing)
        });
        let run = check.run_mut();
        run.statement = statement;
        run.context = context;
        Ok(crate::elaboration::Tried::<(), _>::GivenUp((
            matches!(fits, Ok(true)),
            missing,
        )))
    })?;
    Ok(match tried {
        crate::elaboration::Tried::GivenUp(left) => left,
        crate::elaboration::Tried::Kept(()) => (false, None),
    })
}

/// Whether the type a text writes at `node` is the declared type, holes
/// filled, with binders that a call reads alike. A constructor is
/// compared binder by binder and by its result (`by_binders`).
fn compared(
    check: &mut Ck<'_>,
    node: Node,
    declared: Term,
    first: usize,
    constructor: bool,
) -> Elab<bool> {
    let typed = check.declared_type(|check| {
        let typed = crate::expression::type_form(check, node)?;
        let sort = typed.type_();
        Ok::<_, Stop>((typed, sort))
    })?;
    let expected = check.value(&typed)?;
    let declared = check.evaluate(declared, Environment::EMPTY)?;
    let compare = |check: &mut Ck<'_>| -> Elab<Conversion<Unknown>> {
        if constructor {
            by_binders(check, expected, declared)
        } else {
            Ok(check.convert_at_last(expected, declared)?)
        }
    };
    let answer = compare(check)?;
    if matches!(answer, Conversion::Different(_)) {
        return Ok(false);
    }
    // What waited on a hole the comparison filled is taken up, and the
    // two are compared again where the answer waited.
    crate::unify::finish(check, first)?;
    if !matches!(answer, Conversion::Equal) && !matches!(compare(check)?, Conversion::Equal) {
        return Ok(false);
    }
    signatures_agree(check, expected, declared)
}

/// Two function types compared binder by binder, under one variable for
/// each, and then by their results, their kinds aside: the type of a
/// constructor has the kind its rule gives, which no `type` writes.
fn by_binders(
    check: &mut Ck<'_>,
    expected: Value<Unknown>,
    declared: Value<Unknown>,
) -> Elab<Conversion<Unknown>> {
    let (Value::FunctionType(_), Value::FunctionType(_)) =
        (check.weak_head(expected)?, check.weak_head(declared)?)
    else {
        return Ok(check.convert_at_last(expected, declared)?);
    };
    let start = check.reading_starts();
    let mut expected = check.telescope(expected)?;
    let mut declared = check.telescope(declared)?;
    if expected.count() != declared.count() {
        return Ok(check.different_since(start));
    }
    let mut answer = Conversion::Equal;
    for _ in 0..expected.count() {
        let (one, other) = (check.parameter(&expected)?, check.parameter(&declared)?);
        match check.convert_at_last(one, other)? {
            different @ Conversion::Different(_) => return Ok(different),
            Conversion::Equal => {}
            waits => answer = waits,
        }
        let variable = check.bind(&mut declared)?;
        check.give_fitted(&mut expected, variable)?;
    }
    let (one, other) = (check.result(&expected)?, check.result(&declared)?);
    Ok(match check.convert_at_last(one, other)? {
        Conversion::Equal => answer,
        other => other,
    })
}

/// Whether two function types have binders of one mark each, written or
/// left out alike; true of two types that are no function types.
fn signatures_agree(
    check: &mut Ck<'_>,
    expected: Value<Unknown>,
    declared: Value<Unknown>,
) -> Elab<bool> {
    let (Value::FunctionType(_), Value::FunctionType(_)) =
        (check.weak_head(expected)?, check.weak_head(declared)?)
    else {
        return Ok(true);
    };
    let expected = check.telescope(expected)?;
    let declared = check.telescope(declared)?;
    let (expected, declared) = (check.signature(&expected)?, check.signature(&declared)?);
    Ok(expected.len() == declared.len()
        && expected.iter().zip(&declared).all(|(expected, declared)| {
            let written = |sign: &luminus_kernel::Sign| sign.asked == Asked::Written;
            expected.mark == declared.mark && written(expected) == written(declared)
        }))
}

/// A name of the expected type of a role where no binder of the text
/// binds it: the member that plays the role it names, which is the member
/// checked for the role read.
pub(crate) fn mention_in_text(check: &mut Ck<'_>, written: &str) -> Elab<Typed<Unknown>> {
    let reading = check
        .run()
        .scoped
        .reading_role()
        .copied()
        .expect("a text of a role is read");
    let role = Role::of_name(written);
    debug_assert!(
        role.is_some(),
        "the expected type of `{}` names `{written}`, which is no role",
        reading.role.name()
    );
    let role = role.ok_or(Wrong::Malformed)?;
    if role == reading.role {
        return own(check, reading.member);
    }
    match role_mention(check, role)? {
        Some(mention) => Ok(mention),
        None => {
            if let Some(reading) = check.run_mut().scoped.reading_role_mut() {
                reading.missing.get_or_insert(role);
            }
            Err(Wrong::Malformed.into())
        }
    }
}

impl<'s> Elaboration<'s> {
    /// The block and the member that play a role where the walk stands:
    /// of an earlier block of the file, or of the module of roles that
    /// declares it where that module is below the file. None where the
    /// run has no declaration of it that the file sees, or where the
    /// declaration did not stand.
    pub(crate) fn role(&mut self, role: Role) -> Option<(&'s Arc<Block>, Member)> {
        let names: &'s crate::names::Names = self.names;
        let program: &'s crate::names::Program = self.program;
        let (found, read) = names.role_looked_up(program, role);
        if read && !self.roles_read.contains(&role) {
            self.roles_read.push(role);
        }
        found
    }

    /// The role a member plays that a rule asks for by the member it
    /// names (`Known::stating`, `Run::stated`): of the file's own blocks,
    /// or of a module of roles below the file. O(the modules of roles).
    pub(crate) fn stating_role(
        &self,
        stating: Stating,
        named: Option<(&Arc<Block>, Member)>,
    ) -> Option<Role> {
        let key = (
            stating,
            named.map(|(block, member)| (Arc::as_ptr(block) as usize, member)),
        );
        if let Some(role) = self.names.stated.get(&key) {
            return Some(*role);
        }
        let program: &crate::names::Program = self.program;
        (0..program.roles.count()).find_map(|module| {
            if !self.names.header.below.reaches_roles_of(module) {
                return None;
            }
            match program.module(program.roles.file(module))? {
                Stands::Module(found) => found.names.stated.get(&key).copied(),
                _ => None,
            }
        })
    }

    /// The member of the block in work that plays a role, where a
    /// statement before the one in work declared it and it stood.
    pub(crate) fn role_in_work(&self, role: Role) -> Option<Member> {
        self.roles_in_work
            .iter()
            .find(|(played, _)| *played == role)
            .map(|(_, member)| *member)
    }

    /// The role a member plays, of the block in work where `block` is
    /// none: from the roles of its module. O(1) expected, and the roles
    /// of the block in work for one of it.
    pub(crate) fn played_by(&self, block: Option<&Arc<Block>>, member: Member) -> Option<Role> {
        let Some(block) = block else {
            return self
                .roles_in_work
                .iter()
                .find(|(_, its)| *its == member)
                .map(|(role, _)| *role);
        };
        self.names.played(self.program, block, member)
    }
}
