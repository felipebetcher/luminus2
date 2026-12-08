//! Who plays each role, and the one lookup of each; the roles and the
//! run's table of their declarations are `luminus_names`.
//!
//! Who plays each role is found three ways, each held once:
//! - the run's table (`Roles`, in `Program`), the module and the statement
//!   of the one declaration of each role, made from the syntax when the
//!   run loads (`declared`): a second declaration is LUS1007 where it is
//!   read (`attributes.rs`), and plays nothing;
//! - the roles a module plays, by its block and member, in its `Names`,
//!   added as each of its blocks is admitted (`CheckedBlock::roles`);
//! - the roles the block in work plays, in its members (`members.rs`).
//!
//! `Members::played` reads them: the file's own, then those of the
//! module the table names, where that module is below the file (`Below`).
//! A module of roles sees the roles of what it reaches; every other file
//! waits on every module of roles, so sees each role.
//!
//! An expected type is written in the prelude's names and checked_block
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

use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::TypingReads;
use luminus_rules::ValueForm;
use std::sync::{Arc, OnceLock};

use luminus_abstract_syntax::{Declaring, Node, ReducedFile, Statement};
use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_rules::terms::{Block, Member, Target};
use luminus_rules::{Asked, EliminationShape, Fresh, Typed, Value};

use crate::checker::{Answered as _, Checker, Stop, Stopping};
use crate::members::Members;
use luminus_names::names::Place;
use luminus_names::role_table::{ConstructorsRead, Role};
use luminus_structures::Map;

/// Every expected type, parsed once in a process: an `external` for each
/// part, by its role and its constructor.
struct Texts {
    file: ReducedFile,
    // tidy(table): an answer read again: the statement of the expected type of each part, parsed
    // once in a process from the texts the compiler holds, which nothing changes
    statements: Map<(Role, Option<luminus_rules::terms::ConstructorNumber>), usize>,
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
        let file = ReducedFile::parse(source).expect("the expected types are short");
        assert!(
            file.syntax_errors().is_empty(),
            "an expected type of a role does not parse: {:?}",
            file.syntax_errors()
        );
        Texts { file, statements }
    })
}

/// The names of the binders of a role's expected type, in the order its
/// text writes them: what a call the checker writes names, read at
/// their places (`luminus_checker`, `written.rs`, `call_written`). None for a role with
/// no text, or one whose type is no function type.
pub fn binder_names(role: Role) -> Option<Vec<Option<&'static str>>> {
    role.expected()?;
    let (statement, node) = text(role, None);
    let (binders, _) = statement.expression(node).function()?.signature()?;
    Some(
        binders
            .map(|binder| {
                statement
                    .binder(binder)
                    .name()
                    .map(|name| statement.text(name))
            })
            .collect(),
    )
}

/// The statement of a part of an expected type, and the node of its type.
pub fn text(
    role: Role,
    part: Option<luminus_rules::terms::ConstructorNumber>,
) -> (Statement<'static>, Node) {
    let texts = texts();
    let index = texts.statements[&(role, part)];
    let statement = texts.file.statement(index);
    let declared_type = match statement.statement(statement.root()).declaring() {
        Some(Declaring::External { declared_type, .. }) => declared_type,
        Some(Declaring::Declaration { .. } | Declaring::Definition { .. }) | None => {
            unreachable!("each part is an `external`")
        }
    };
    (statement, declared_type)
}

/// LUS1015 where the constructors of the type that plays a role are not
/// those the rules read it by, in its order (`Role::constructors_read`).
pub fn names_fit(
    check: &mut Checker<'_>,
    role: Role,
    member: Member,
    attribute: Place,
) -> Stopping<()> {
    let names = match role.constructors_read() {
        None => return Ok(()),
        Some(ConstructorsRead::Named(names)) => names,
        Some(ConstructorsRead::One) => {
            if check
                .members
                .constructors(None, member)
                .is_some_and(|constructors| constructors.len() == 1)
            {
                return Ok(());
            }
            return Err(check.error_found_by(
                Code::AttributeDoesNotFit,
                "library.md#roles",
                attribute,
                Message::new("the role `{role}` reads the one constructor of its type: it has one")
                    .with("role", Named::Text(role.name().to_owned())),
            ));
        }
    };
    let declared = check
        .members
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
    Err(check.error_found_by(
        Code::AttributeDoesNotFit,
        "library.md#roles",
        attribute,
        Message::new(
            "the role `{role}` reads its constructors by their place: they are `{names}`, in this order",
        )
        .with("role", Named::Text(role.name().to_owned()))
        .with("names", Named::Text(names.join("`, `"))),
    ))
}

/// LUS1004 at the attribute of a role: it reads `missing` beside it,
/// which the run does not play where it is declared.
pub fn not_played(check: &mut Checker<'_>, role: Role, missing: Role, attribute: Place) -> Stop {
    check.error_found_by(
        Code::UnknownName,
        "library.md#roles",
        attribute,
        Message::new(
            "the role `{role}` reads the role `{missing}` beside it, which no declaration of this run plays",
        )
        .with("role", Named::Text(role.name().to_owned()))
        .with("missing", Named::Text(missing.name().to_owned())),
    )
}

/// LUS1015: the declaration is not of the type its role is read at.
pub fn differs(check: &mut Checker<'_>, role: Role, attribute: Place, expected: &str) -> Stop {
    check.error_found_by(
        Code::AttributeDoesNotFit,
        "library.md#roles",
        attribute,
        Message::new("the role `{role}` is read at `{expected}`, and this declaration is not")
            .with("role", Named::Text(role.name().to_owned()))
            .with("expected", Named::Text(expected.to_owned())),
    )
}

/// Whether two function types have binders of one mark each, written or
/// left out alike; true of two types that are no function types.
pub fn signatures_agree(
    rules: &mut luminus_rules::Check<'_>,
    expected: Value,
    declared: Value,
) -> Stopping<bool> {
    let (Some(_), Some(_)) = (
        rules.converting().settled_head(expected)?.function_type(),
        rules.converting().settled_head(declared)?.function_type(),
    ) else {
        return Ok(true);
    };
    let expected = rules.converting().telescope(expected)?;
    let declared = rules.converting().telescope(declared)?;
    let (expected, declared) = (
        rules.converting().signature(&expected)?,
        rules.converting().signature(&declared)?,
    );
    Ok(expected.len() == declared.len()
        && expected.iter().zip(&declared).all(|(expected, declared)| {
            let written = |sign: &luminus_rules::Sign| sign.asked == Asked::Written;
            expected.mark == declared.mark && written(expected) == written(declared)
        }))
}

/// The member that plays a role where the walk stands: of an earlier
/// block of the file or of a module of roles below it (`block` is that
/// block), or of the block in work, where a statement before the one in
/// work declared it and it stood (`block` is none). Made only by the one
/// lookup (`Members::played`), and read by which of three a caller
/// says (`needed`, `offered`, `proved`). Two are one member where they
/// are one block and one member (`key`). Two words and a tag, `Copy`.
#[derive(Clone, Copy, Debug)]
pub struct Played<'s> {
    block: Option<&'s Arc<Block>>,
    member: Member,
}

impl PartialEq for Played<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}

impl Eq for Played<'_> {}

impl std::hash::Hash for Played<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

impl<'s> Played<'s> {
    /// The member, of its block.
    #[must_use]
    pub fn member(self) -> Member {
        self.member
    }

    /// Its block, none for the block in work, as a mention names it.
    #[must_use]
    pub fn block(self) -> Option<&'s Arc<Block>> {
        self.block
    }

    /// The one spelling of which member it is: the address of its block,
    /// 0 for the block in work, and the member.
    #[must_use]
    pub fn key(self) -> (usize, Member) {
        (
            crate::checker::address(self.block).unwrap_or(0),
            self.member,
        )
    }

    /// Whether a member of a block, none for the block in work, is this
    /// one. Private: a reader asks `plays` of a member it read, or
    /// `played_call` of a value, which log the role as the block reads it.
    #[must_use]
    fn is(self, block: Option<&Arc<Block>>, member: Member) -> bool {
        self.member == member && self.in_block(block)
    }

    /// Whether a block, none for the block in work, is its block: that of
    /// a constructor of the type it is.
    #[must_use]
    pub fn in_block(self, block: Option<&Arc<Block>>) -> bool {
        match (self.block, block) {
            (Some(played), Some(block)) => Arc::ptr_eq(played, block),
            (None, None) => true,
            (Some(_), None) | (None, Some(_)) => false,
        }
    }

    /// The constructors of the type it is, where it is a `type`.
    #[must_use]
    pub fn constructors<'r>(
        self,
        members: &'r Members<'s>,
    ) -> Option<&'r [luminus_names::names::Constructor]> {
        members.constructors(self.block, self.member)
    }

    /// The target a term the checker writes mentions it by: imported from
    /// its block, or the member of the block in work, which a definition
    /// of a cycle walked again stands for with its fuel (`own_target`).
    pub fn target(self, check: &mut Checker<'s>) -> Target {
        self.of_its_block(check, self.member)
    }

    /// The target of another member of its block, as a constructor of the
    /// type it is.
    pub fn of_its_block(self, check: &mut Checker<'s>, member: Member) -> Target {
        match self.block {
            Some(block) => check.rules.import(block, member),
            None => own_target(check, member),
        }
    }
}

/// A role a form needs that no declaration plays where the walk stands:
/// what LUS1004 says of it.
#[derive(Clone, Copy, Debug)]
pub struct NotPlayed {
    role: Role,
    why: Unplayed,
}

/// Why no declaration plays a role where the walk stands.
#[derive(Clone, Copy, Debug)]
enum Unplayed {
    /// The run declares it nowhere.
    Undeclared,
    /// Its module of roles is not below the file (library.md, Roles: a
    /// module of roles reads the roles of the modules it reaches).
    Unreached,
    /// The file declares it, at the statement in work or after it
    /// (library.md, Roles: a module of roles reads its own from the
    /// statement after the one that declares them).
    Later,
    /// Its declaration did not stand.
    Failed,
}

impl NotPlayed {
    pub const CODE: Code = Code::UnknownName;
    pub const SECTION: &'static str = "library.md#roles";

    /// What is said, naming the form that needs the role.
    #[must_use]
    pub fn message(self, form: &str) -> Message {
        let text = match self.why {
            Unplayed::Undeclared => {
                "{form} reads the role `{name}`, which no declaration of this run plays"
            }
            Unplayed::Unreached => {
                "{form} reads the role `{name}`, whose declaration is in a module this file does \
                 not reach"
            }
            Unplayed::Later => {
                "{form} reads the role `{name}`, which this file declares only after it"
            }
            Unplayed::Failed => "{form} reads the role `{name}`, whose declaration did not stand",
        };
        Message::new(text)
            .with("form", Named::Text(form.to_owned()))
            .with("name", Named::Text(self.role.name().to_owned()))
    }
}

impl<'s> Members<'s> {
    /// The one lookup of the member that plays a role where the walk
    /// stands: of the block in work, then of an earlier block of the file
    /// or of the module of roles that declares it where that module is
    /// below the file. A role of a module of roles below is one the block
    /// rests on, and is noted (`roles_read`). None where the run has no
    /// declaration of it that the file sees, or where the declaration did
    /// not stand. O(the roles of the block in work) and O(1).
    fn played(&mut self, role: Role) -> Option<Played<'s>> {
        if let Some(&(_, member)) = self
            .roles_in_work()
            .iter()
            .find(|(played, _)| *played == role)
        {
            return Some(Played {
                block: None,
                member,
            });
        }
        let names: &'s luminus_names::names::Names = self.names();
        let program: &'s luminus_names::names::Program = self.program();
        let below = program
            .roles
            .declaration(role)
            .is_some_and(|(module, _)| names.header().below.reaches_roles_of(module));
        if !names.roles().contains_key(&role) && below {
            self.role_read(role);
        }
        let (block, member) = luminus_names::outside::role(names, program, role)?;
        Some(Played {
            block: Some(block),
            member,
        })
    }

    /// Whether a member of a block, none for the block in work, is the
    /// one that plays a role: a role offered, which a member plays not
    /// where none does.
    pub(crate) fn plays(&mut self, block: Option<&Arc<Block>>, member: Member, role: Role) -> bool {
        self.offered(role)
            .is_some_and(|played| played.is(block, member))
    }

    /// A role a reader may find played or not, and says itself what none
    /// means: another answer, a path not taken, or a wait.
    pub fn offered(&mut self, role: Role) -> Option<Played<'s>> {
        self.played(role)
    }

    /// A role played wherever the walk holds what the caller holds: a
    /// member of the role `by`, which is `role` itself or one whose row
    /// names `role` (`Role::names`), so a declaration of `by` was checked
    /// against `role` where it stood. None of it is a fault of the
    /// compiler, as the reader read `by` wrong.
    pub fn proved(&mut self, role: Role, by: Role) -> Result<Played<'s>, luminus_rules::Wrong> {
        debug_assert!(
            by == role || by.names().contains(&role),
            "the row of `{}` does not name `{}`",
            by.name(),
            role.name()
        );
        self.played(role)
            .ok_or_else(luminus_rules::Wrong::malformed)
    }

    /// The members of the file, of the module of each block of another
    /// file and of the modules of roles below by the row a rule asks them
    /// by, as the check is given them.
    fn rows_in_force(&self) -> luminus_rules::RowsInForce<'s> {
        let names: &'s luminus_names::names::Names = self.names();
        names.rows_in_force(self.program())
    }

    /// The role a member plays, of the block in work where `block` is
    /// none: from the roles of its module. O(1) expected, and the roles
    /// of the block in work for one of it.
    pub fn played_by(&self, block: Option<&Arc<Block>>, member: Member) -> Option<Role> {
        let Some(block) = block else {
            return self
                .roles_in_work()
                .iter()
                .find(|(_, its)| *its == member)
                .map(|(role, _)| *role);
        };
        self.names().role_of(block, member).or_else(|| {
            self.program()
                .home(Arc::as_ptr(block) as usize)
                .and_then(|module| module.names().role_of(block, member))
        })
    }
}

/// The lookups of a role that read the statement in work beside the
/// members, and say where none plays it.
impl<'s, C> Checker<'s, C> {
    /// A role a form of the language needs: LUS1004 at `at`, naming the
    /// form, where the run plays none the file sees
    /// (`language/library.md`, Roles: "A role the run needs that no
    /// declaration plays is LUS1004, naming the form that needs it").
    pub fn needed(
        &mut self,
        role: Role,
        at: impl crate::checker::Where,
        form: &'static str,
    ) -> Result<Played<'s>, Stop> {
        match self.needed_by_proof(role) {
            Ok(played) => Ok(played),
            Err(not_played) => Err(self.error_found_by(
                NotPlayed::CODE,
                NotPlayed::SECTION,
                at,
                not_played.message(form),
            )),
        }
    }

    /// A role a proof the search makes needs, which says LUS1004 as the
    /// failure of its hole where none plays it (`NotPlayed`): the hole is
    /// where the form stands.
    pub fn needed_by_proof(&mut self, role: Role) -> Result<Played<'s>, NotPlayed> {
        let statement_index = self.here.statement_index();
        self.members.played(role).ok_or_else(|| {
            let header = self.members.names().header();
            let why = match self.members.program().roles.declaration(role) {
                None => Unplayed::Undeclared,
                Some((module, statement)) if header.role_module == Some(module) => {
                    if statement >= statement_index {
                        Unplayed::Later
                    } else {
                        Unplayed::Failed
                    }
                }
                Some((module, _)) if !header.below.reaches_roles_of(module) => Unplayed::Unreached,
                Some(_) => Unplayed::Failed,
            };
            NotPlayed { role, why }
        })
    }
}

/// What the rows the rules asked rest on, read where the walk is between
/// two of its rules (`Check::take_rows_asked`): each role a row read of a
/// module of roles below the file is read, and an instance of a judgment
/// none answers may be one whose declaration failed, which what asked
/// then rests on, as at the stage of the table. O(the rows asked), each
/// a lookup in the modules of roles.
pub fn rows_told(check: &mut Checker<'_>) -> Vec<luminus_rules::StatedRow> {
    use luminus_rules::StatedRow;
    use luminus_rules::terms::Stating;
    let asked = check.rules.take_rows_asked();
    for &row in &asked {
        let role = match row {
            StatedRow::Stating(Stating::Instance(judgment), Some(former)) => {
                let Some(role) = Role::instancing(judgment) else {
                    continue;
                };
                let Some(trait_) = check.members.offered(role) else {
                    continue;
                };
                let slot = (trait_.key(), (former.block(), former.member()));
                if let crate::resolve::InTable::RestsOn(name, failure) =
                    check.members.instance(slot)
                {
                    check.here.mentions(name, failure);
                }
                continue;
            }
            StatedRow::Stating(Stating::View, Some(_)) => Role::View,
            // A row a role answers alone rests on that role, answered or
            // not.
            row if let Some(role) = Role::answering(row) => role,
            StatedRow::Alone(_) => continue,
            StatedRow::Stating(..) => {
                let Some((block, member)) =
                    check.members.rows_in_force().member(row).answer().flatten()
                else {
                    continue;
                };
                let Some(role) = check.members.played_by(Some(block), member) else {
                    continue;
                };
                role
            }
        };
        check.members.offered(role);
    }
    asked
}

/// The arguments of `value`, read through, where it is a call of the
/// member that plays one of `roles`: rigid, or waiting as a definition
/// does or as a member with no body does at an unknown. The one
/// comparison of a value with a role's member.
// tidy(decides shape): a call of a role's member read through its bindings, before a definition
// unfolds
// tidy(decides roles_called): the one finder of a call of the member that plays a role
// tidy(as_it_stands): an unknown is no call of a member yet: `call_read` reads it by the order
// written (`answered_in_order_written`), and unification keeps its pair waiting (`under_number`)
pub fn played_call(
    check: &mut Checker<'_>,
    value: Value,
    roles: &[Role],
) -> Result<Option<Vec<Value>>, luminus_rules::Wrong> {
    let (block, member, arguments) = match (
        value.as_it_stands(),
        check.typing().shape(value)?.0.member_applied(),
    ) {
        (_, Some((mentioned, Some(arguments)))) => (mentioned.block, mentioned.member, arguments),
        (ValueForm::Neutral(neutral), _) => match crate::roles::called(&check.rules, neutral) {
            Some(call) => call,
            None => match called_with_no_body(check, neutral)? {
                Some(call) => call,
                None => return Ok(None),
            },
        },
        _ => return Ok(None),
    };
    if !roles
        .iter()
        .any(|&role| crate::roles::plays(check, block, member, role))
    {
        return Ok(None);
    }
    let mut values = Vec::with_capacity(arguments.count() as usize);
    for position in 0..arguments.count() {
        values.push(check.rules.converting().argument_at(arguments, position)?);
    }
    Ok(Some(values))
}

/// Whether a member of a block, none for the block in work, is the one
/// that plays a role: a role offered, which a member plays not where none
/// does.
pub fn plays(
    check: &mut Checker<'_>,
    block: Option<&Arc<Block>>,
    member: Member,
    role: Role,
) -> bool {
    check.members.plays(block, member, role)
}

/// The target of a member of the block in work: a definition of a cycle
/// walked again stands for the definition with a fuel there
/// (`luminus_checker`, `walked_again.rs`, `again_part`).
fn own_target(check: &Checker<'_>, member: Member) -> Target {
    Target::Own(check.cycles.fueled(member))
}

/// A mention of a member of the block in work.
pub fn own(check: &mut Checker<'_>, member: Member) -> Stopping<Typed> {
    let target = own_target(check, member);
    Ok(check.typing().mention(Fresh::NEW, target)?)
}

/// The member that plays a role, as the checker mentions it for a term it
/// writes itself, whatever the file binds the role's name to.
pub fn role_mention<'s>(check: &mut Checker<'s>, played: Played<'s>) -> Stopping<Typed> {
    let target = played.target(check);
    Ok(check.typing().mention(Fresh::NEW, target)?)
}

/// The member and the arguments of a call of a definition, where a
/// neutral is one.
pub fn called<'s>(
    check: &luminus_rules::Check<'s>,
    neutral: luminus_rules::Neutral,
) -> Option<Call<'s>> {
    let shape = check.neutral(neutral);
    let (Some(mentioned), Some(arguments)) = (
        shape.head.definition(),
        shape.elimination.and_then(EliminationShape::arguments),
    ) else {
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

/// The member and the arguments of a call of a member with no body that
/// waits, as an external's at an unknown: a head nothing opens, applied
/// to the arguments and eliminated no further.
// tidy(decides shape): the member at the head of a call nothing opens, read as a mention
fn called_with_no_body<'s>(
    check: &mut Checker<'s>,
    neutral: luminus_rules::Neutral,
) -> Result<Option<Call<'s>>, luminus_rules::Wrong> {
    let shape = check.rules.neutral(neutral);
    let (Some(head), Some(arguments), None) = (
        shape.head.member(),
        shape.elimination.and_then(EliminationShape::arguments),
        shape.of,
    ) else {
        return Ok(None);
    };
    Ok(match check.typing().shape(head)?.0.member_applied() {
        Some((mentioned, None)) => Some((mentioned.block, mentioned.member, arguments)),
        _ => None,
    })
}

/// A call: the block of its member, none for the block in work, the
/// member and the arguments.
pub type Call<'s> = (
    Option<&'s std::sync::Arc<luminus_rules::terms::Block>>,
    luminus_rules::terms::Member,
    luminus_rules::Arguments,
);
