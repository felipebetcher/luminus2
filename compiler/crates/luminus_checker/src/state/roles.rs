//! Who plays each role (`source/role_table.rs` holds the roles and the run's
//! table of their declarations), and the one lookup of each.
//!
//! Who plays each role is found three ways, each held once:
//! - the run's table (`Roles`, in `Program`), the module and the statement
//!   of the one declaration of each role, made from the syntax when the
//!   run loads (`declared`): a second declaration is LUS1007 where it is
//!   read (`state/attributes.rs`), and plays nothing;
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
use luminus_rules::terms::{Block, Member, Target};
use luminus_rules::{Asked, EliminationShape, Fresh, HeadShape, Typed, Value, Wrong};
use luminus_syntax::{BinderForm, Expression, Node, Statement, StatementForm, SyntaxTree};

use crate::search::equality::Call;
use crate::source::role_table::Role;
use crate::state::elaboration::{Elab, Elaboration, Elaborator, Stop, node as at_node};
use luminus_structures::Map;

/// The role whose expected type the walk reads, and the member that
/// plays it, which its own name in the text stands for.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Reading {
    pub(crate) role: Role,
    pub(crate) member: Member,
    /// A role the text reads that the run does not play.
    pub(crate) missing: Option<Role>,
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
/// their places (`walk/expression.rs`, `call_written`). None for a role with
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
pub(crate) fn text(role: Role, part: Option<u32>) -> (Statement<'static>, Node) {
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
pub(crate) fn names_fit(
    check: &mut Elaborator<'_>,
    role: Role,
    member: Member,
    attribute: Node,
) -> Elab<()> {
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
pub(crate) fn differs(
    check: &mut Elaborator<'_>,
    role: Role,
    attribute: Node,
    expected: &str,
) -> Stop {
    check.elaboration.error_found_by(
        Code::AttributeDoesNotFit,
        "library.md#roles",
        at_node(attribute),
        Message::new("the role `{role}` is read at `{expected}`, and this declaration is not")
            .with("role", Named::Text(role.name().to_owned()))
            .with("expected", Named::Text(expected.to_owned())),
    )
}

/// Whether two function types have binders of one mark each, written or
/// left out alike; true of two types that are no function types.
pub(crate) fn signatures_agree(
    check: &mut Elaborator<'_>,
    expected: Value,
    declared: Value,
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
        let names: &'s crate::source::names::Names = self.names;
        let program: &'s crate::source::names::Program = self.program;
        // A role of a module of roles below is one the block rests on.
        let below = program
            .roles
            .declaration(role)
            .is_some_and(|(module, _)| names.header.below.reaches_roles_of(module));
        if !names.roles.contains_key(&role) && below && !self.roles_read.contains(&role) {
            self.roles_read.push(role);
        }
        crate::source::outside::role(names, program, role)
    }

    /// The members of the file, of the module of each block of another
    /// file and of the modules of roles below by the row a rule asks them
    /// by, as the check is given them.
    pub(crate) fn rows_in_force(&self) -> luminus_rules::RowsInForce<'s> {
        let names: &'s crate::source::names::Names = self.names;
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
                if let crate::state::resolve::InTable::RestsOn(name, failure) = run.instance(slot) {
                    crate::state::resolve::untyped(run, name, failure);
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

/// The arguments of `value`, read through, where it is a call of the
/// member that plays one of `roles`, rigid or waiting.
pub(crate) fn played_call(
    check: &mut Elaborator<'_>,
    value: Value,
    roles: &[Role],
) -> Elab<Option<Vec<Value>>> {
    let (block, member, arguments) = match (value, check.shape(value)?.0) {
        (_, luminus_rules::Shape::Rigid(mentioned, Some(arguments))) => {
            (mentioned.block, mentioned.member, arguments)
        }
        (Value::Neutral(neutral), _) => match crate::state::roles::called(check, neutral) {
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
        .any(|&role| crate::state::roles::plays(check, block, member, role))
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

/// A mention of a member of the block in work.
pub(crate) fn own(check: &mut Elaborator<'_>, member: Member) -> Elab<Typed> {
    // A definition of a cycle walked again stands for the definition
    // with a fuel there (`walk/measure.rs`, `again_part`).
    let member = check
        .elaboration
        .cycles
        .renamed
        .iter()
        .find(|(of, _)| *of == member)
        .map_or(member, |(_, fueled)| *fueled);
    Ok(check.mention(Fresh::NEW, Target::Own(member))?)
}

/// The member that plays a role, as the checker mentions it for a term it
/// writes itself, whatever the file binds the role's name to. None where
/// the run has none the file sees (`state/roles.rs`).
pub(crate) fn role_mention(check: &mut Elaborator<'_>, role: Role) -> Elab<Option<Typed>> {
    if let Some(member) = check.elaboration.role_in_work(role) {
        return own(check, member).map(Some);
    }
    match check.elaboration.role(role) {
        Some((block, member)) => crate::state::resolve::member(check, block, member).map(Some),
        None => Ok(None),
    }
}

/// The member and the arguments of a call of a definition, where a
/// neutral is one.
pub(crate) fn called<'s>(
    check: &luminus_rules::Check<'s>,
    neutral: luminus_rules::Neutral,
) -> Option<Call<'s>> {
    let shape = check.neutral(neutral);
    let (HeadShape::Definition(mentioned), Some(EliminationShape::Apply(arguments))) =
        (shape.head, shape.elimination)
    else {
        return None;
    };
    // The call eliminates the head itself, or the head alone.
    if let Some(of) = shape.of
        && check.neutral(of).elimination.is_some()
    {
        return None;
    }
    Some((mentioned.block, mentioned.member, arguments))
}
