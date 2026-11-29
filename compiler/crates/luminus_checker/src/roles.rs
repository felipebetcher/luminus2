//! Who plays each role (`role_table.rs` holds the roles and the run's
//! table of their declarations), and the one lookup of each.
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
//! An expected type is written in the prelude's names and elaborated
//! where the attribute stands: a `_` stands for a whole type (`-> _`),
//! not for a part inside a field's result, and `size(T)` is written
//! `size_of(layout(T))`. `Layout` is the type and `LayoutOf` the function
//! `layout`.
//!
//! A role the checker writes into terms has the type it is read at,
//! written beside its variant as source text: its names are roles and its
//! own binders, and `_` stands where the compiler reads nothing. A
//! declaration that plays it is checked against it where it is declared
//! (`fits_expected`), so a declaration of the wrong shape is refused at
//! its attribute and not at a use. A role whose `Known` reads all
//! of it has no text; one whose rule reads less, as an instruction is read
//! by its kind, has both, and each is checked.
//!
//! Time: O(1) for a lookup. `declared` is O(the attributes of a file).
//! The texts are parsed once in a process, and `fits_expected` costs the
//! walk of the text and one conversion.

use std::sync::{Arc, OnceLock};

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_rules::terms::{Block, Member, Read, Term};
use luminus_rules::{Asked, Conversion, Environment, Typed, Value, Wrong};
use luminus_syntax::{BinderForm, Expression, Node, Statement, StatementForm, SyntaxTree};

use crate::elaboration::{Elab, Elaboration, Elaborator, Stop, node as at_node};
use crate::expression::{own, role_mention};
use crate::role_table::Role;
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
/// text writes them: what a call the checker writes names, read at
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
/// rules convert it with the declared type, which fills its holes,
/// and the binders of both agree in mark and in whether a call writes
/// them, which is how a call places its entries. Their names are not
/// compared: a call the checker writes names the binders of the text,
/// read at the place they have in it (`binder_names`, `expression.rs`,
/// `call_written`), so a declaration names its binders as it likes. A
/// `type` is checked so at its former and at each
/// constructor the text lists, a constructor binder by binder. What does not fit is LUS1015 at the
/// attribute, and a role the text reads that the run does not play is
/// LUS1004 there. A text that does not elaborate otherwise, as one whose
/// holes leave the kind of its function open, is a fault of this table,
/// LUS9003, so it fails every program that loads the library, never
/// passing for a declaration that does not fit. The constructors of a
/// type the rules read by their place are its names in its order
/// (`names_fit`). Nothing the walk did stays.
///
/// Time: the walk of the text and one conversion, O(the nodes of the two
/// types), for each part.
pub(crate) fn fits_expected(
    check: &mut Elaborator<'_>,
    role: Role,
    member: Member,
    attribute: Node,
) -> Elab<()> {
    names_fit(check, role, member, attribute)?;
    let Some(expected) = role.expected() else {
        return Ok(());
    };
    let mut parts = vec![(None, expected.type_, member)];
    for &(number, text) in expected.constructors {
        let constructor = check
            .elaboration
            .constructors(None, member)
            .and_then(|constructors| constructors.get(number as usize))
            .map(|constructor| constructor.member);
        let Some(constructor) = constructor else {
            return Err(differs(check, role, attribute, text));
        };
        parts.push((Some(number), text, constructor));
    }
    for (part, written, of) in parts {
        let (fits, missing) = part_fits(check, (role, member, attribute), part, of)?;
        if let Some(missing) = missing {
            return Err(not_played(check, role, missing, attribute));
        }
        if !fits {
            return Err(differs(check, role, attribute, written));
        }
    }
    Ok(())
}

/// The constructors of the type that plays a role, by name in the order
/// the rules read them by their place, where no shape tells two of them
/// apart (`luminus_rules`, `enumerations.rs`, `layout_node.rs`): the one
/// table of each, so a library that reorders, renames or adds one is
/// refused at its attribute and no answer follows its order. None for a
/// role whose constructors no rule reads by their place.
fn constructor_names(role: Role) -> Option<&'static [&'static str]> {
    use luminus_rules::enumerations;
    Some(match role {
        Role::Sign => enumerations::Sign::NAMES,
        Role::Width => enumerations::Width::NAMES,
        Role::Precision => enumerations::Precision::NAMES,
        Role::Bool => enumerations::Bool::NAMES,
        Role::Integer => enumerations::IntegerForm::NAMES,
        Role::Result => enumerations::ResultSide::NAMES,
        Role::Layout => luminus_rules::LayoutNode::<Value>::NAMES,
        Role::Scalar => luminus_rules::ScalarKind::<Value>::NAMES,
        _ => return None,
    })
}

/// Whether a role's constructors are read by their place.
pub(crate) fn reads_constructors(role: Role) -> bool {
    constructor_names(role).is_some()
}

/// LUS1015 where the constructors of the type that plays a role are not
/// those the rules read it by, in its order (`constructor_names`).
fn names_fit(check: &mut Elaborator<'_>, role: Role, member: Member, attribute: Node) -> Elab<()> {
    let Some(names) = constructor_names(role) else {
        return Ok(());
    };
    let declared = check
        .elaboration
        .constructors(None, member)
        .map(|constructors| {
            constructors
                .iter()
                .map(|constructor| constructor.name.clone())
                .collect::<Vec<_>>()
        });
    let fits = declared.is_some_and(|declared| {
        declared.len() == names.len()
            && declared
                .iter()
                .zip(names)
                .all(|(declared, name)| declared.as_deref() == Some(*name))
    });
    if fits {
        return Ok(());
    }
    Err(check.elaboration.error_found_by(
        Code::AttributeDoesNotFit,
        "library.md#roles",
        at_node(attribute),
        Message::new(
            "the role `{role}` reads its constructors by their place: they are `{names}`, in this order",
        )
        .with("role", Named::Text(role.name().to_owned()))
        .with("names", Named::Text(names.join("`, `"))),
    ))
}

/// LUS1004 at the attribute of a role: it reads `missing` beside it,
/// which the run does not play where it is declared.
pub(crate) fn not_played(
    check: &mut Elaborator<'_>,
    role: Role,
    missing: Role,
    attribute: Node,
) -> Stop {
    check.elaboration.error_found_by(
        Code::UnknownName,
        "library.md#roles",
        at_node(attribute),
        Message::new(
            "the role `{role}` reads the role `{missing}` beside it, which no declaration of this run plays",
        )
        .with("role", Named::Text(role.name().to_owned()))
        .with("missing", Named::Text(missing.name().to_owned())),
    )
}

/// LUS1015: the declaration is not of the type its role is read at.
fn differs(check: &mut Elaborator<'_>, role: Role, attribute: Node, expected: &str) -> Stop {
    check.elaboration.error_found_by(
        Code::AttributeDoesNotFit,
        "library.md#roles",
        at_node(attribute),
        Message::new("the role `{role}` is read at `{expected}`, and this declaration is not")
            .with("role", Named::Text(role.name().to_owned()))
            .with("expected", Named::Text(expected.to_owned())),
    )
}

/// Whether the member `of` has the type of a part of the expected type
/// of a role, and a role the text reads that the run does not play.
fn part_fits(
    check: &mut Elaborator<'_>,
    (role, member, attribute): (Role, Member, Node),
    part: Option<u32>,
    of: Member,
) -> Elab<(bool, Option<Role>)> {
    let declared = check
        .writer()
        .declaration(of)
        .ok_or(Wrong::Malformed)?
        .type_();
    let (statement, node) = text(role, part);
    // What the comparison does is never kept: it only reads whether the
    // two fit.
    let tried = crate::elaboration::attempt(check, |check| {
        let run = &mut check.elaboration;
        let statement = std::mem::replace(&mut run.statement, statement);
        let of_statement = std::mem::take(&mut run.of_statement);
        let context = std::mem::take(&mut run.context);
        run.reading_role = Some(Reading {
            role,
            member,
            missing: None,
        });
        let first = crate::elaboration::unknowns(check).len();
        let fits = compared(check, node, declared, first, part.is_some());
        let run = &mut check.elaboration;
        let missing = run.reading_role.take().and_then(|reading| reading.missing);
        // A text that does not elaborate, but for a role it reads that
        // the run does not play, is a fault of the table, whatever the
        // declaration is: none.
        let fits = match fits {
            Ok(Fit::TextUnread) if missing.is_none() => None,
            fits => Some(matches!(fits, Ok(Fit::Fits))),
        };
        run.statement = statement;
        run.of_statement = of_statement;
        run.context = context;
        Ok(crate::elaboration::Tried::<(), _>::GivenUp((fits, missing)))
    })?;
    let (fits, missing) = match tried {
        crate::elaboration::Tried::GivenUp(left) => left,
        crate::elaboration::Tried::Kept(()) => (Some(false), None),
    };
    let Some(fits) = fits else {
        let text = role.expected().map_or("", |expected| expected.type_);
        return Err(check.elaboration.error(
            Code::CompilerFault,
            at_node(attribute),
            Message::new("the expected type of the role `{role}` does not elaborate: `{text}`")
                .with("role", Named::Text(role.name().to_owned()))
                .with("text", Named::Text(text.to_owned())),
        ));
    };
    Ok((fits, missing))
}

/// How the type a text writes compares with a declared type.
enum Fit {
    Fits,
    Differs,
    /// The text itself does not elaborate.
    TextUnread,
}

/// Whether the type a text writes at `node` is the declared type, holes
/// filled, with binders that a call reads alike, or whether the text
/// does not elaborate at all. A constructor is compared binder by binder
/// and by its result (`by_binders`).
fn compared(
    check: &mut Elaborator<'_>,
    node: Node,
    declared: Term,
    first: usize,
    constructor: bool,
) -> Elab<Fit> {
    let Ok(typed) = crate::definition::declared_driven(check, |check| {
        crate::expression::type_form(check, node)
    }) else {
        return Ok(Fit::TextUnread);
    };
    let expected = check.value(&typed)?;
    let declared = check.evaluate(declared, Environment::EMPTY)?;
    let compare = |check: &mut Elaborator<'_>| -> Elab<Conversion> {
        if constructor {
            by_binders(check, expected, declared)
        } else {
            Ok(crate::unify::converted_at_last(check, expected, declared)?)
        }
    };
    let answer = compare(check)?;
    if answer.differs() {
        return Ok(Fit::Differs);
    }
    // What waited on a hole the comparison filled is taken up, and the
    // two are compared again where the answer waited.
    crate::unify::finish(check, first)?;
    if !matches!(answer, Conversion::Equal) && !matches!(compare(check)?, Conversion::Equal) {
        return Ok(Fit::Differs);
    }
    Ok(match signatures_agree(check, expected, declared)? {
        true => Fit::Fits,
        false => Fit::Differs,
    })
}

/// Two function types compared binder by binder, under one variable for
/// each, and then by their results, their kinds aside: the type of a
/// constructor has the kind its rule gives, which no `type` writes.
fn by_binders(check: &mut Elaborator<'_>, expected: Value, declared: Value) -> Elab<Conversion> {
    let (Value::FunctionType(_), Value::FunctionType(_)) =
        (check.weak_head(expected)?, check.weak_head(declared)?)
    else {
        return Ok(crate::unify::converted_at_last(check, expected, declared)?);
    };
    let start = check.reading_starts();
    let (expected_type, declared_type) = (expected, declared);
    let mut expected = check.telescope(expected)?;
    let mut declared = check.telescope(declared)?;
    if expected.count() != declared.count() {
        return Ok(check.different_since(start, expected_type, declared_type));
    }
    let mut answer = Conversion::Equal;
    for _ in 0..expected.count() {
        let (one, other) = (check.parameter(&expected)?, check.parameter(&declared)?);
        match crate::unify::converted_at_last(check, one, other)? {
            different @ Conversion::Apart(_) => return Ok(different),
            Conversion::Equal => {}
            waits => answer = check.and(answer, waits),
        }
        let variable = check.bind(&mut declared)?;
        crate::unify::give_fitted(check, &mut expected, variable)?;
    }
    let (one, other) = (check.result(&expected)?, check.result(&declared)?);
    let next = crate::unify::converted_at_last(check, one, other)?;
    Ok(check.and(answer, next))
}

/// Whether two function types have binders of one mark each, written or
/// left out alike; true of two types that are no function types.
fn signatures_agree(check: &mut Elaborator<'_>, expected: Value, declared: Value) -> Elab<bool> {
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
            let written = |sign: &luminus_rules::Sign| sign.asked == Asked::Written;
            expected.mark == declared.mark && written(expected) == written(declared)
        }))
}

/// A name of the expected type of a role where no binder of the text
/// binds it: the member that plays the role it names, which is the member
/// checked for the role read.
pub(crate) fn mention_in_text(check: &mut Elaborator<'_>, written: &str) -> Elab<Typed> {
    let reading = check
        .elaboration
        .reading_role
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
            if let Some(reading) = &mut check.elaboration.reading_role {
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
        // A role of a module of roles below is one the block rests on.
        let below = program
            .roles
            .declaration(role)
            .is_some_and(|(module, _)| names.header.below.reaches_roles_of(module));
        if !names.roles.contains_key(&role) && below && !self.roles_read.contains(&role) {
            self.roles_read.push(role);
        }
        crate::outside::role(names, program, role)
    }

    /// The members of the file, of the module of each block of another
    /// file and of the modules of roles below by the row a rule asks them
    /// by, as the check is given them.
    pub(crate) fn rows_in_force(&self) -> luminus_rules::RowsInForce<'s> {
        let names: &'s crate::names::Names = self.names;
        names.rows_in_force(self.program)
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
        self.names.role_of(block, member).or_else(|| {
            self.program
                .home(Arc::as_ptr(block) as usize)
                .and_then(|module| module.names.role_of(block, member))
        })
    }
}

/// What the rows the rules asked rest on, read where the walk is between
/// two of its rules (`Check::take_rows_asked`): each role a row read of a
/// module of roles below the file is read, and an instance of a judgment
/// none answers may be one whose declaration failed, which what asked
/// then rests on, as at the stage of the table. O(the rows asked), each
/// a lookup in the modules of roles.
pub(crate) fn rows_told(check: &mut Elaborator<'_>) -> Vec<luminus_rules::StatedRow> {
    use luminus_rules::StatedRow;
    use luminus_rules::terms::Stating;
    let asked = check.take_rows_asked();
    for &row in &asked {
        let run = &mut check.elaboration;
        let role = match row {
            StatedRow::Stating(Stating::Instance(judgment), Some(former)) => {
                let Some(role) = Role::instancing(judgment) else {
                    continue;
                };
                let Some((trait_block, trait_member)) = run.role(role) else {
                    continue;
                };
                let slot = (
                    (Arc::as_ptr(trait_block) as usize, trait_member),
                    (former.block(), former.member()),
                );
                if let crate::resolve::InTable::RestsOn(name, failure) = run.instance(slot) {
                    crate::resolve::untyped(run, name, failure);
                }
                continue;
            }
            StatedRow::Stating(Stating::View, Some(_)) => Role::View,
            StatedRow::Content => Role::Content,
            StatedRow::List => Role::List,
            StatedRow::Stating(..) => {
                let Some((block, member)) = run.rows_in_force().member(row) else {
                    continue;
                };
                let Some(role) = run.played_by(Some(block), member) else {
                    continue;
                };
                role
            }
        };
        run.role(role);
    }
    asked
}

/// The arguments of a value that is a call of the member that plays one
/// of `roles`, read where `stands` says (`shapes.rs`): through its
/// bindings, as every reader that steps a value is
/// (`Check::read_through`), where a call of a declared member is rigid
/// and a call of a definition waits, and both are read. A reader of a
/// former's role through a definition that names it gives the weak head.
/// None for any other value. The one reader of whether a value is a call
/// of a role's member (`luminus_cli/tests/structure.rs`, `DECIDERS`).
/// O(the bindings on the way and the roles).
pub(crate) fn library_call(
    check: &mut Elaborator<'_>,
    stands: crate::shapes::Stands,
    value: Value,
    roles: &[Role],
) -> Elab<Option<Vec<Value>>> {
    let read = |check: &mut Elaborator<'_>| {
        let through = check.read_through(value)?;
        played_call(check, through, roles)
    };
    match stands {
        crate::shapes::Stands::AsItStands => read(check),
        crate::shapes::Stands::WhereTheStepStands => crate::heads::where_it_stands(check, read),
    }
}

/// The arguments of `value`, read through, where it is a call of the
/// member that plays one of `roles`, rigid or waiting.
fn played_call(
    check: &mut Elaborator<'_>,
    value: Value,
    roles: &[Role],
) -> Elab<Option<Vec<Value>>> {
    let (block, member, arguments) = match (value, check.shape(value)?.0) {
        (_, luminus_rules::Shape::Rigid(mentioned, Some(arguments))) => {
            (mentioned.block, mentioned.member, arguments)
        }
        (Value::Neutral(neutral), _) => match crate::equality::called(check, neutral) {
            Some(call) => call,
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    let Some(block) = block else {
        return Ok(None);
    };
    if !roles
        .iter()
        .any(|&role| crate::roles::plays(check, block, member, role))
    {
        return Ok(None);
    }
    let mut values = Vec::with_capacity(arguments.count() as usize);
    for position in 0..arguments.count() {
        values.push(check.argument_at(arguments, position)?);
    }
    Ok(Some(values))
}

/// Whether a member is the one a role names.
pub(crate) fn plays(
    check: &mut Elaborator<'_>,
    block: &std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
    role: Role,
) -> bool {
    check
        .elaboration
        .role(role)
        .is_some_and(|(played, its)| std::sync::Arc::ptr_eq(played, block) && its == member)
}
