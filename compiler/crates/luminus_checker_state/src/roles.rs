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
//! - the roles the block in work plays, in the `CheckerState`.
//!
//! `CheckerState::role` reads them: the file's own, then those of the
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

use std::sync::{Arc, OnceLock};

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_reduced::{BinderForm, Expression, Node, ReducedFile, Statement, StatementForm};
use luminus_rules::terms::{Block, Member, Target};
use luminus_rules::{Asked, EliminationShape, Fresh, HeadShape, Typed, Value};

use crate::checker::{Answered as _, Checker, CheckerState, Stop, Stopping, node as at_node};
use luminus_names::role_table::Role;
use luminus_structures::Map;

/// Every expected type, parsed once in a process: an `external` for each
/// part, by its role and its constructor.
struct Texts {
    file: ReducedFile,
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
/// their places (`luminus_checker`, `expression.rs`, `call_written`). None for a role with
/// no text, or one whose type is no function type.
pub fn binder_names(role: Role) -> Option<Vec<Option<&'static str>>> {
    role.expected()?;
    let (statement, node) = text(role, None);
    let (Expression::Function { binders, .. } | Expression::FunctionType { binders, .. }) =
        statement.expression(node)
    else {
        return None;
    };
    Some(
        binders
            .map(|binder| match statement.binder(binder) {
                BinderForm::Binder { name, .. } | BinderForm::Given { name, .. } => {
                    Some(statement.text(name))
                }
                BinderForm::Variadic | BinderForm::Error => None,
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
        Role::List => enumerations::ListForm::NAMES,
        Role::Content => enumerations::ContentForm::NAMES,
        Role::Bound => enumerations::BoundForm::NAMES,
        Role::Natural => enumerations::NaturalForm::NAMES,
        Role::Option => enumerations::OptionForm::NAMES,
        Role::Decision => enumerations::DecisionForm::NAMES,
        Role::InvariantKind => enumerations::InvariantKind::NAMES,
        Role::Kept => enumerations::KeptForm::NAMES,
        Role::Layout => luminus_rules::LayoutNode::<Value>::NAMES,
        Role::Scalar => luminus_rules::ScalarKind::<Value>::NAMES,
        Role::Unit
        | Role::Empty
        | Role::Equal
        | Role::Equivalent
        | Role::Quotient
        | Role::Objective
        | Role::Splits
        | Role::Capturable
        | Role::NoSize
        | Role::Plain
        | Role::NoMask
        | Role::OneValue
        | Role::Depth
        | Role::Nodes
        | Role::Computes
        | Role::Gives
        | Role::StaticCell
        | Role::Obligations
        | Role::ThreadId
        | Role::FirstThread
        | Role::Mask
        | Role::Signal
        | Role::Device
        | Role::FixedInteger
        | Role::Part
        | Role::Rational
        | Role::NaturalSum
        | Role::TruncatedDifference
        | Role::Half
        | Role::QuotientCount
        | Role::RemainderCount
        | Role::NaturalProduct
        | Role::PowerOfTwo
        | Role::NaturalLessOrEqual
        | Role::SignedDifference
        | Role::NaturalOf
        | Role::IntegerOf
        | Role::NaturalTotalQuotient
        | Role::NaturalTotalRemainder
        | Role::IntegerTotalQuotient
        | Role::IntegerTotalRemainder
        | Role::FlooredQuotient
        | Role::Modulo
        | Role::IntegerMinimum
        | Role::IntegerMaximum
        | Role::Frozen
        | Role::Thread
        | Role::Array
        | Role::Shell
        | Role::NamedPiece
        | Role::Effects
        | Role::Event
        | Role::Exited
        | Role::Access
        | Role::Fractional
        | Role::Freezable
        | Role::Divisible
        | Role::Shelled
        | Role::Forgettable
        | Role::Sliceable
        | Role::Reinterpretable
        | Role::EqualContentsGiveEqualArrays
        | Role::Opened
        | Role::Fence
        | Role::Load
        | Role::Store
        | Role::CompareExchange
        | Role::ReadModifyWrite
        | Role::RiseLoad
        | Role::RiseStore
        | Role::SequentialLoad
        | Role::SequentialStore
        | Role::SequentialCompareExchange
        | Role::SequentialReadModifyWrite
        | Role::Resolve
        | Role::WaitsOn
        | Role::Observe
        | Role::Observed
        | Role::Waited
        | Role::Observable
        | Role::Progress
        | Role::Progressed
        | Role::Pointer
        | Role::Byte
        | Role::Unaligned
        | Role::Pack
        | Role::Unpack
        | Role::Float
        | Role::LayoutOf
        | Role::Allocate
        | Role::Read
        | Role::MoveOut
        | Role::Write
        | Role::AddressOf
        | Role::DecideAddressEqual
        | Role::DecideAddressNotEqual
        | Role::TokenBounded
        | Role::TokensApart
        | Role::TokensAgree
        | Role::BelowFrozen
        | Role::Placed
        | Role::View
        | Role::ViewEqual
        | Role::ViewDiffer
        | Role::ViewNotDiffer
        | Role::ViewInRange
        | Role::ViewInjective
        | Role::Symmetry
        | Role::Transitivity
        | Role::Congruence
        | Role::Not
        | Role::ArrayLength
        | Role::Frame
        | Role::FrameCell
        | Role::Alloca
        | Role::Held
        | Role::EndCell
        | Role::Text
        | Role::TextOf
        | Role::TextAddress
        | Role::TextFrozen
        | Role::ConstantAddress
        | Role::ConstantFrozen
        | Role::ReadAt
        | Role::MoveOutAt
        | Role::WriteAt
        | Role::IndexOf
        | Role::AtCell
        | Role::AtOffset
        | Role::Outer
        | Role::Retype
        | Role::Full
        | Role::Filled
        | Role::DecideNot
        | Role::Accessible
        | Role::EveryNaturalIsAccessible
        | Role::NaturalFirstPairsAreAccessible
        | Role::Length
        | Role::Append
        | Role::Take
        | Role::Drop
        | Role::Update
        | Role::Contents
        | Role::ContentAt
        | Role::FilledCells
        | Role::Solid
        | Role::ValueWithoutArrayIsFilled
        | Role::PrependKeepsCellsFilled
        | Role::Lexicographic
        | Role::Replicate
        | Role::NaturalDifference
        | Role::NaturalQuotient
        | Role::NaturalRemainder
        | Role::NaturalLess
        | Role::IntegerSum
        | Role::IntegerNegation
        | Role::IntegerDifference
        | Role::IntegerProduct
        | Role::IntegerQuotient
        | Role::IntegerRemainder
        | Role::IntegerLess
        | Role::IntegerLessOrEqual
        | Role::Absurd
        | Role::Convert
        | Role::FixedIntegerSum
        | Role::FixedIntegerDifference
        | Role::FixedIntegerProduct
        | Role::FixedIntegerQuotient
        | Role::FixedIntegerRemainder
        | Role::FixedIntegerMinimum
        | Role::FixedIntegerMaximum
        | Role::FixedIntegerLess
        | Role::FixedIntegerLessOrEqual
        | Role::PartFraction
        | Role::PartQuotient
        | Role::PartInverse
        | Role::PartSum
        | Role::PartProduct
        | Role::PartLess
        | Role::PartLessOrEqual
        | Role::PartTop
        | Role::PartBottom
        | Role::PartHalf
        | Role::PartRest
        | Role::PartTopIsPositive
        | Role::PartBottomIsPositive
        | Role::PartFractionKeepsRatio
        | Role::PartsOfEqualCrossProductsAreEqual
        | Role::RationalTop
        | Role::RationalBottom
        | Role::RationalFraction
        | Role::RationalSum
        | Role::RationalProduct
        | Role::RationalNegation
        | Role::RationalDivided
        | Role::RationalInverse
        | Role::RationalDifference
        | Role::RationalLess
        | Role::RationalLessOrEqual
        | Role::RationalBottomIsPositive
        | Role::RationalFractionKeepsRatio
        | Role::RationalsOfEqualCrossProductsAreEqual
        | Role::DecideNaturalLess
        | Role::DecideNaturalLessOrEqual
        | Role::DecideNaturalEqual
        | Role::DecideIntegerLess
        | Role::DecideIntegerLessOrEqual
        | Role::DecideIntegerEqual
        | Role::DecideFixedIntegerLess
        | Role::DecideFixedIntegerLessOrEqual
        | Role::DecideFixedIntegerEqual
        | Role::DecideFixedIntegerNotEqual
        | Role::DecidePartLess
        | Role::DecidePartLessOrEqual
        | Role::DecidePartEqual
        | Role::FromBits
        | Role::FloatLiteral
        | Role::Vector
        | Role::LaneCount
        | Role::Lane
        | Role::Splat
        | Role::Insert
        | Role::Rep
        | Role::RepCells
        | Role::FixedIntegerBytes
        | Role::AddressRep
        | Role::Valid
        | Role::ToBytes
        | Role::CellsAsArray
        | Role::Bounded
        | Role::HeldBounded
        | Role::BytesOf
        | Role::Number
        | Role::Piece
        | Role::AddressAs
        | Role::FromNumbers
        | Role::Numbers
        | Role::NumbersAtReadAsInteger
        | Role::NumberAt
        | Role::NumberAtReadsAsByte
        | Role::Whole
        | Role::SizeOf
        | Role::BitsOf
        | Role::FloatSum
        | Role::FloatDifference
        | Role::FloatProduct
        | Role::FloatQuotient
        | Role::Before
        | Role::BeforeOrSame
        | Role::Same
        | Role::DecideBefore
        | Role::DecideBeforeOrSame
        | Role::DecideSame
        | Role::DecideNotSame
        | Role::Order
        | Role::DecidableOrder
        | Role::DecidableEquality
        | Role::Addition
        | Role::Monoid
        | Role::Subtraction
        | Role::Multiplication
        | Role::Division
        | Role::Remainder
        | Role::Less
        | Role::LessOrEqual
        | Role::Minimum
        | Role::Maximum
        | Role::SumOf
        | Role::DifferenceOf
        | Role::ProductOf
        | Role::QuotientOf
        | Role::RemainderOf => return None,
    })
}

/// Whether a role's constructors are read by their place.
pub fn reads_constructors(role: Role) -> bool {
    constructor_names(role).is_some() || of_one_constructor(role)
}

/// Whether the rules read the type that plays a role as a type of one
/// constructor (`ConstructorNumber::ONLY`), which its role then checks.
fn of_one_constructor(role: Role) -> bool {
    matches!(role, Role::NamedPiece)
}

/// LUS1015 where the constructors of the type that plays a role are not
/// those the rules read it by, in its order (`constructor_names`).
pub fn names_fit(
    check: &mut Checker<'_>,
    role: Role,
    member: Member,
    attribute: Node,
) -> Stopping<()> {
    if of_one_constructor(role) {
        if check
            .state
            .constructors(None, member)
            .is_some_and(|constructors| constructors.len() == 1)
        {
            return Ok(());
        }
        return Err(check.state.error_found_by(
            Code::AttributeDoesNotFit,
            "library.md#roles",
            at_node(attribute),
            Message::new("the role `{role}` reads the one constructor of its type: it has one")
                .with("role", Named::Text(role.name().to_owned())),
        ));
    }
    let Some(names) = constructor_names(role) else {
        return Ok(());
    };
    let declared = check.state.constructors(None, member).map(|constructors| {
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
    Err(check.state.error_found_by(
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
pub fn not_played(check: &mut Checker<'_>, role: Role, missing: Role, attribute: Node) -> Stop {
    check.state.error_found_by(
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
pub fn differs(check: &mut Checker<'_>, role: Role, attribute: Node, expected: &str) -> Stop {
    check.state.error_found_by(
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
pub fn signatures_agree(
    check: &mut Checker<'_>,
    expected: Value,
    declared: Value,
) -> Stopping<bool> {
    let (Some(_), Some(_)) = (
        check.weak_head(expected)?.function_type(),
        check.weak_head(declared)?.function_type(),
    ) else {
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

impl<'s> CheckerState<'s> {
    /// The block and the member that play a role where the walk stands:
    /// of an earlier block of the file, or of the module of roles that
    /// declares it where that module is below the file. None where the
    /// run has no declaration of it that the file sees, or where the
    /// declaration did not stand.
    pub fn role(&mut self, role: Role) -> Option<(&'s Arc<Block>, Member)> {
        let names: &'s luminus_names::names::Names = self.names;
        let program: &'s luminus_names::names::Program = self.program;
        // A role of a module of roles below is one the block rests on.
        let below = program
            .roles
            .declaration(role)
            .is_some_and(|(module, _)| names.header().below.reaches_roles_of(module));
        if !names.roles().contains_key(&role) && below && !self.roles_read.contains(&role) {
            self.roles_read.push(role);
        }
        luminus_names::outside::role(names, program, role)
    }

    /// The members of the file, of the module of each block of another
    /// file and of the modules of roles below by the row a rule asks them
    /// by, as the check is given them.
    pub(crate) fn rows_in_force(&self) -> luminus_rules::RowsInForce<'s> {
        let names: &'s luminus_names::names::Names = self.names;
        names.rows_in_force(self.program)
    }

    /// The member of the block in work that plays a role, where a
    /// statement before the one in work declared it and it stood.
    pub fn role_in_work(&self, role: Role) -> Option<Member> {
        self.roles_in_work
            .iter()
            .find(|(played, _)| *played == role)
            .map(|(_, member)| *member)
    }

    /// The role a member plays, of the block in work where `block` is
    /// none: from the roles of its module. O(1) expected, and the roles
    /// of the block in work for one of it.
    pub fn played_by(&self, block: Option<&Arc<Block>>, member: Member) -> Option<Role> {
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
                .and_then(|module| module.names().role_of(block, member))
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
    let asked = check.take_rows_asked();
    for &row in &asked {
        let run = &mut check.state;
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
                    crate::resolve::mentioned(run, name, failure);
                }
                continue;
            }
            StatedRow::Stating(Stating::View, Some(_)) => Role::View,
            // A row a role answers alone rests on that role, answered or
            // not.
            row if let Some(role) = Role::answering(row) => role,
            StatedRow::Alone(_) => continue,
            StatedRow::Stating(..) => {
                let Some((block, member)) = run.rows_in_force().member(row).answer().flatten()
                else {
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
pub fn played_call(
    check: &mut Checker<'_>,
    value: Value,
    roles: &[Role],
) -> Stopping<Option<Vec<Value>>> {
    let (block, member, arguments) = match (value, check.shape(value)?.0) {
        (_, luminus_rules::Shape::Rigid(mentioned, Some(arguments))) => {
            (mentioned.block, mentioned.member, arguments)
        }
        (Value::Neutral(neutral), _) => match crate::roles::called(check, neutral) {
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
pub fn plays(
    check: &mut Checker<'_>,
    block: &std::sync::Arc<luminus_rules::terms::Block>,
    member: luminus_rules::terms::Member,
    role: Role,
) -> bool {
    check
        .state
        .role(role)
        .is_some_and(|(played, its)| std::sync::Arc::ptr_eq(played, block) && its == member)
}

/// A mention of a member of the block in work.
pub fn own(check: &mut Checker<'_>, member: Member) -> Stopping<Typed> {
    // A definition of a cycle walked again stands for the definition
    // with a fuel there (`luminus_checker`, `measure.rs`, `again_part`).
    let member = check
        .state
        .cycles
        .renamed
        .iter()
        .find(|(of, _)| *of == member)
        .map_or(member, |(_, fueled)| *fueled);
    Ok(check.mention(Fresh::NEW, Target::Own(member))?)
}

/// The member that plays a role, as the checker mentions it for a term it
/// writes itself, whatever the file binds the role's name to. None where
/// the run has none the file sees (`roles.rs`).
pub fn role_mention(check: &mut Checker<'_>, role: Role) -> Stopping<Option<Typed>> {
    if let Some(member) = check.state.role_in_work(role) {
        return own(check, member).map(Some);
    }
    match check.state.role(role) {
        Some((block, member)) => crate::resolve::member(check, block, member).map(Some),
        None => Ok(None),
    }
}

/// The member and the arguments of a call of a definition, where a
/// neutral is one.
pub fn called<'s>(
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

/// A call: the block of its member, none for the block in work, the
/// member and the arguments.
pub type Call<'s> = (
    Option<&'s std::sync::Arc<luminus_rules::terms::Block>>,
    luminus_rules::terms::Member,
    luminus_rules::Arguments,
);
