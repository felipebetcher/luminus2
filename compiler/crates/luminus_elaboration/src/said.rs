//! What the core says of a block, as a compiler says it: the core
//! proposes the block (`proposed.rs`), and what it found is written as the
//! names the block gives the file (`luminus_names::Elaborated`) and as the
//! diagnostics of the language (`language/errors.md`), each at its place.
//! The run reads nothing of today's elaborator or kernel: the names of the
//! blocks before are those the core gave.
//!
//! - **The code of a fault** is written once, in `code_of`, from the list
//!   of codes (`luminus_diagnostics`, `language/errors.md`). A fault kind
//!   that no one code says, a form no rule reads yet, and a run that gives
//!   no verdict are said apart (`Unsayable`), never under a code.
//! - **A block the checker refuses** after the core froze it is LUS7001:
//!   the checker is the kernel there, refusing what the elaborator
//!   accepted.
//! - **The names** each statement gives are its member, where the block
//!   was admitted, or its failure; a `type` gives its constructors, a
//!   lemma that states a rule its rule, and a `#[role(name)]` its role.
//!   The core finds the list each definition goes down by
//!   (`termination.rs`), and no list of a join point (`frame.rs`,
//!   Termination).
//!
//! Time: the core's proposal, and O(the statements and members of the
//! block) to write what it says.

use std::sync::Arc;

use luminus_checker::{EntriesWrong, Fault, Procedure, Wrong};
use luminus_diagnostics::{Code, Diagnostic, Message, Value};
use luminus_names::{
    At, Constructor, Elaborated, Export, Gives, Names, NoRule, NotChecked, Place, Program, Unsaid,
    Unsayable,
};
use luminus_syntax::{Expression, Node, Postfix, Statement, StatementForm, Token};
use luminus_terms::{Block, Judgment, Member};

use crate::Syntax;
use crate::frame::{Frame, Laying, name_token};
use crate::proposed::{Ended, Erred, propose};

/// What the core says of the block of the statements `block` among
/// `statements`, read under the names of the blocks before it and the
/// modules of the run: what it gives the names of the file, and its
/// diagnostics. The core runs in the order drawn from `drawn`, or the
/// engine's where none: every order says the same. A run that panics is
/// said stopped for the block.
#[must_use]
pub fn elaborate(
    statements: &[Statement<'_>],
    block: &[u32],
    (names, program): (&Names, &Program),
    drawn: Option<u64>,
) -> Elaborated {
    let frame = Frame::of(statements, block, (names, program));
    let syntax = Syntax {
        statements,
        frame: &frame,
        names,
        program,
    };
    let mut said = Said::default();
    // What each statement that makes no member binds, or its fault.
    for &index in block {
        let Some(bound) = frame.bound(index) else {
            continue;
        };
        match &bound.fault {
            Some(misnamed) => {
                let at = match misnamed.at {
                    crate::Spot::Token(token) => At::Token(token),
                    crate::Spot::Node(node) => At::Node(node),
                };
                said.fault(
                    Place {
                        statement: index,
                        at,
                    },
                    &misnamed.wrong,
                );
            }
            None => said.exports.extend(bound.exports.iter().cloned()),
        }
    }
    let admitted = match frame.members.is_empty() {
        true => None,
        false => proposed(syntax, block, drawn, &mut said),
    };
    // The names each statement that makes a member gives: its member where
    // the block was admitted, or its failure, seen from its first statement.
    // A name is `public` where its forward declaration or its definition
    // says so.
    for &index in block {
        let statement = statements[index as usize];
        if frame.bound(index).is_some() || frame.gives_again(index) {
            continue;
        }
        let (Some(name), Some(public)) = (name_token(statement), public(statement)) else {
            continue;
        };
        let name = statement.token_text(name);
        if let Some(given) = said.exports.iter_mut().find(|given| given.name == name) {
            given.public |= public;
            continue;
        }
        said.exports.push(Export {
            name: name.to_owned(),
            statement: index,
            public,
            gives: Gives::Own(admitted.as_ref().and(frame.named(index))),
        });
    }
    debug_assert!(
        admitted.is_some()
            || frame.members.is_empty()
            || !(said.diagnostics.is_empty()
                && said.unsaid.is_empty()
                && said.not_checked.is_empty()),
        "a block not admitted says why"
    );
    // A fault two members meet at one place is one error there.
    let mut seen = luminus_structures::Set::default();
    said.diagnostics
        .retain(|diagnostic| seen.insert((diagnostic.code, diagnostic.place)));
    let mut seen = luminus_structures::Set::default();
    said.unsaid
        .retain(|unsaid| seen.insert((unsaid.why.clone(), unsaid.place)));
    let whole =
        said.diagnostics.is_empty() && said.unsaid.is_empty() && said.not_checked.is_empty();
    let (types, roles) = match &admitted {
        Some(admitted) => (types_of(syntax, admitted), frame.roles(statements)),
        None => (Vec::new(), Vec::new()),
    };
    let rules = std::mem::take(&mut said.rules);
    let (instances, instances_failed) = instances_said(syntax, admitted.is_some(), &mut said);
    let whole = whole
        && said.diagnostics.is_empty()
        && said.unsaid.is_empty()
        && said.not_checked.is_empty();
    Elaborated {
        block: admitted,
        whole,
        exports: said.exports,
        types,
        shapes: Vec::new(),
        places: frame
            .members
            .iter()
            .map(|laid| member_place(syntax, laid.statement))
            .collect(),
        diagnostics: said.diagnostics,
        not_checked: std::mem::take(&mut said.not_checked),
        reads: Vec::new(),
        names_read: Vec::new(),
        rules,
        roles,
        roles_read: Vec::new(),
        instances,
        instances_failed,
        symbols: symbols_of(syntax, &said.symbols),
        unsaid: said.unsaid,
    }
}

/// The externals of the block that cross to C with a C type of their
/// own, each with its symbol: the string after `=` where one is written,
/// else the name, said at that token. A declared function of the library
/// is an instruction of the backend's table, and no symbol of C
/// (`language/compilation.md`, Declared functions).
fn symbols_of(
    syntax: Syntax<'_>,
    found: &[(Member, luminus_terms::crossing::Prototype)],
) -> Vec<luminus_names::ExternalSymbol> {
    if syntax.names.header.library {
        return Vec::new();
    }
    found
        .iter()
        .filter_map(|(member, prototype)| {
            let laid = syntax.frame.members[member.index()];
            let statement = syntax.statements[laid.statement as usize];
            let StatementForm::External { name, symbol, .. } =
                statement.statement(statement.root())
            else {
                return None;
            };
            let written = match symbol {
                Some(symbol) => luminus_syntax::string_bytes(statement.token_text(symbol)),
                None => statement.token_text(name).as_bytes().to_vec(),
            };
            Some(luminus_names::ExternalSymbol {
                symbol: written,
                prototype: Some(prototype.clone()),
                member: Some(*member),
                place: Place {
                    statement: laid.statement,
                    at: At::Token(symbol.unwrap_or(name)),
                },
            })
        })
        .collect()
}

/// What the block says as it is written.
#[derive(Default)]
struct Said {
    exports: Vec<Export>,
    diagnostics: Vec<Diagnostic<Place>>,
    unsaid: Vec<Unsaid<Place>>,
    not_checked: Vec<NotChecked>,
    rules: Vec<luminus_names::Stood>,
    instances: Vec<(luminus_names::Slot, Member)>,
    /// The declared functions of the block admitted that cross to C.
    symbols: Vec<(Member, luminus_terms::crossing::Prototype)>,
}

impl Said {
    /// Says a fault at `place`: under its code, or apart.
    fn fault(&mut self, place: Place, wrong: &Wrong) {
        match code_of(wrong) {
            Ok(code) => self.diagnostics.push(Diagnostic::new(
                code,
                place,
                Message::new("{fault}").with("fault", Value::Text(wrong_name(wrong))),
            )),
            Err(why) => self.unsaid.push(Unsaid { place, why }),
        }
    }

    fn stopped(&mut self, place: Place, why: String) {
        self.unsaid.push(Unsaid {
            place,
            why: Unsayable::Stopped(why),
        });
    }
}

/// The core's run over the block, said into `said`: the block, where the
/// checker admitted what the core froze.
fn proposed(
    syntax: Syntax<'_>,
    block: &[u32],
    drawn: Option<u64>,
    said: &mut Said,
) -> Option<Arc<Block>> {
    let first = member_place(syntax, block[0]);
    let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        propose(syntax, block, drawn, crate::measure::STEPS)
    }));
    let proposed = match run {
        Ok(proposed) => proposed,
        Err(panic) => {
            let message = panic
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| panic.downcast_ref::<&str>().map(|said| (*said).to_owned()))
                .unwrap_or_default();
            said.stopped(first, format!("panicked: {message}"));
            return None;
        }
    };
    // Each instance keeps the slot its run found, however the run ended.
    said.instances = proposed.instances;
    let answer = match proposed.ended {
        Ended::Faulted(fault) => {
            said.stopped(first, format!("the engine faulted: {fault}"));
            return None;
        }
        Ended::Bounded => {
            said.stopped(first, "bounded".to_owned());
            return None;
        }
        Ended::Unexplained => {
            said.stopped(first, "refused, explanation stopped".to_owned());
            return None;
        }
        Ended::Unanswered => {
            said.stopped(first, "no verdict".to_owned());
            return None;
        }
        Ended::Unrooted(erred) => {
            say_erred(syntax, &erred, first, said);
            return None;
        }
        Ended::Answered(answer) => answer,
    };
    for (index, erred) in answer.erred.iter().enumerate() {
        let laid = syntax.frame.members[index];
        for erred in erred {
            say_erred(syntax, erred, member_place(syntax, laid.statement), said);
        }
    }
    // A refused block has an error at a member for each root
    // (`faults.rs`), said above.
    if answer.refused {
        return None;
    }
    let Some(frozen) = answer.block else {
        said.stopped(first, "froze no block".to_owned());
        return None;
    };
    match answer.admitted {
        Some(Ok(())) => {}
        // A block a member erred in is refused for that error; the checker
        // refusing it says nothing more.
        Some(Err(_)) if answer.erred.iter().any(|erred| !erred.is_empty()) => return None,
        Some(Err(described)) => {
            said.diagnostics.push(Diagnostic::new(
                Code::KernelRefuses,
                first,
                Message::new("the checker refuses the block the core froze: {why}")
                    .with("why", Value::Text(described)),
            ));
            return None;
        }
        None => {
            said.stopped(first, "the checker was not asked".to_owned());
            return None;
        }
    }
    said.rules = answer.rules;
    said.symbols = answer.symbols;
    Some(frozen)
}

/// The instances a block gives the names, each by its slot, and those
/// that failed, each with its slot where its type stood, its name and its
/// statement.
type InstancesSaid = (
    Vec<(luminus_names::Slot, Member)>,
    Vec<(Option<luminus_names::Slot>, String, u32)>,
);

/// The table of instances the block gives the names (`language/tokens.md`,
/// The table of instances): where it was admitted, each instance its run
/// found by its slot, and of two at one slot the second is LUS1007 at its
/// attribute. Where it was not, each definition written `#[instance]`
/// keeps its place in the table, so that a binder that looks there rests
/// on it: at the slot its run found, or at any where it found none. A slot
/// at a member of the block itself names what failed with it, which no
/// binder after can name.
fn instances_said(syntax: Syntax<'_>, admitted: bool, said: &mut Said) -> InstancesSaid {
    let attribute = |member: Member| {
        let statement = syntax.frame.members[member.index()].statement;
        let node = crate::attributes::instance(syntax.statements[statement as usize])?;
        Some((statement, node))
    };
    if !admitted {
        let found = std::mem::take(&mut said.instances);
        let failed = syntax
            .frame
            .members
            .iter()
            .enumerate()
            .filter_map(|(index, laid)| {
                let member = Member::of_index(index);
                attribute(member)?;
                let slot = found
                    .iter()
                    .find(|&&(_, at)| at == member)
                    .map(|&(slot, _)| slot)
                    .or_else(|| written_slot(syntax, laid.statement));
                if slot.is_some_and(|((trait_, _), (former, _))| trait_ == 0 || former == 0) {
                    return None;
                }
                let statement = syntax.statements[laid.statement as usize];
                let name = crate::frame::name_given(statement)?;
                Some((slot, name.to_owned(), laid.statement))
            })
            .collect();
        return (Vec::new(), failed);
    }
    let mut instances: Vec<(luminus_names::Slot, Member)> = Vec::new();
    for (slot, member) in std::mem::take(&mut said.instances) {
        if !instances.iter().any(|(at, _)| *at == slot) {
            instances.push((slot, member));
            continue;
        }
        if let Some((statement, node)) = attribute(member) {
            let place = Place {
                statement,
                at: At::Node(node),
            };
            said.fault(place, &Wrong::DefinedTwice);
        }
    }
    (instances, Vec::new())
}

/// The slot an `#[instance]` of a block that failed names
/// (`language/tokens.md`, Coherence): the trait at the head of its declared
/// type, of the result of the function it is, or of the value `T(F).(…)`
/// it is, and the former at the head of the trait's first argument, each
/// a path of the file that stands for a member of a block before. Its type
/// may not have stood, but the names it writes do, and they are what the
/// language files it by. A name its own block binds gives the address
/// zero, which nothing outside the block can ask once it failed. None
/// where the type is not so written: nothing then tells which slot it is
/// at.
fn written_slot(syntax: Syntax<'_>, index: u32) -> Option<luminus_names::Slot> {
    let statement = syntax.statements[index as usize];
    let (declared, constructed) = match statement.statement(statement.root()) {
        StatementForm::Definition {
            declared_type: Some(type_),
            ..
        }
        | StatementForm::External {
            declared_type: type_,
            ..
        } => (type_, false),
        StatementForm::Definition { value, .. } => (value, true),
        _ => return None,
    };
    let (type_, constructed) = match statement.expression(declared) {
        Expression::Function { result, .. } => (result?, false),
        _ => (declared, constructed),
    };
    let ((head, steps), arguments) = applied_path(statement, type_, constructed)?;
    let first = statement.entry(arguments?.into_iter().next()?);
    if first.name.is_some() {
        return None;
    }
    let ((former, former_steps), _) = applied_path(statement, first.value, false)?;
    let key = |(head, steps): (Token, &[Token])| {
        let written = statement.token_text(head);
        let own = steps.is_empty()
            && syntax.frame.members.iter().any(|laid| {
                crate::frame::name_given(syntax.statements[laid.statement as usize])
                    == Some(written)
            });
        if own {
            return Some((0, Member::of_index(0)));
        }
        crate::paths::member_at(
            statement,
            index,
            (head, steps),
            (syntax.names, syntax.program),
        )
    };
    Some((key((head, &steps))?, key((former, &former_steps))?))
}

/// A path as written: the name at its head, then its fields.
type Path = (Token, Vec<Token>);

/// The path at the head of a type written `path` or `path(arguments)`,
/// and its arguments; with `.(…)` after it where `constructed`, a value
/// of that type.
fn applied_path<'t>(
    statement: Statement<'t>,
    node: Node,
    constructed: bool,
) -> Option<(Path, Option<luminus_syntax::Children<'t>>)> {
    match statement.expression(node) {
        Expression::Name(name) if !constructed => Some(((name, Vec::new()), None)),
        Expression::Operand { primary, postfixes } => {
            let Expression::Name(name) = statement.expression(primary) else {
                return None;
            };
            let mut steps = Vec::new();
            let mut arguments = None;
            let mut built = false;
            for postfix in postfixes {
                match statement.postfix(postfix) {
                    Postfix::Field(step) if arguments.is_none() && !built => steps.push(step),
                    Postfix::Call(entries) if arguments.is_none() && !built => {
                        arguments = Some(entries);
                    }
                    Postfix::UnnamedConstructor(_) if constructed && !built => built = true,
                    _ => return None,
                }
            }
            (built == constructed).then_some(((name, steps), arguments))
        }
        _ => None,
    }
}

/// Says a member's error, at its place or at `member`.
fn say_erred(syntax: Syntax<'_>, erred: &Erred, member: Place, said: &mut Said) {
    match erred {
        Erred::Fault(fault) if rests_on_failure(fault) => {
            // It says nothing of its own: it rests on the failure, said
            // where it failed.
            let place = fault_place(syntax, fault).unwrap_or(member);
            let statement = syntax.statements[place.statement as usize];
            let failure = match (fault.wrong, place.at) {
                // The instance that failed at the slot the table read.
                (Wrong::RestsOnInstance(trait_, former), _) => {
                    match syntax.names.instance_at(syntax.program, (trait_, former)) {
                        luminus_names::InstanceAt::RestsOn(_, failure) => Some(failure.clone()),
                        _ => None,
                    }
                }
                (_, At::Node(node)) => crate::paths::failure_at(
                    statement,
                    place.statement,
                    node,
                    (syntax.names, syntax.program),
                ),
                (_, At::Token(_)) => None,
            };
            let written = syntax.statements[member.statement as usize];
            said.not_checked.push(NotChecked {
                name: crate::frame::name_given(written)
                    .unwrap_or_default()
                    .to_owned(),
                mentions: match place.at {
                    At::Node(node) => statement.token_text(statement.first_token(node)),
                    At::Token(token) => statement.token_text(token),
                }
                .to_owned(),
                statement: member.statement,
                failure,
            });
        }
        Erred::Fault(fault) => {
            said.fault(fault_place(syntax, fault).unwrap_or(member), &fault.wrong)
        }
        Erred::Engine(refusal) => said.unsaid.push(Unsaid {
            place: member,
            why: Unsayable::Stopped(format!("the engine refused: {refusal}")),
        }),
        Erred::Rule { no_rule, at } => {
            let place = Token::from_word(at.token).map_or(member, |token| Place {
                statement: at.statement,
                at: At::Token(token),
            });
            let what = match no_rule {
                NoRule::Refused(refused) => wrong_name(refused),
                NoRule::HeadElsewhere => wrong_name(no_rule),
            };
            said.diagnostics.push(Diagnostic::new(
                Code::LemmaIsNoRuleOfComputation,
                place,
                Message::new("{fault}").with("fault", Value::Text(what)),
            ));
        }
    }
}

/// Whether a fault is a mention of a definition that failed and left no
/// type, on which its block rests.
fn rests_on_failure(fault: &Fault) -> bool {
    matches!(fault.wrong, Wrong::Unwritten(form) if form == crate::features::names::FAILED_NAME)
        || matches!(fault.wrong, Wrong::RestsOnInstance(..))
}

/// The code the language says a fault kind under, or why none is said
/// (`language/errors.md`, the list of codes in `luminus_diagnostics`). A
/// kind gets a code only where every fault of it is that code's rule.
pub fn code_of(wrong: &Wrong) -> Result<Code, Unsayable> {
    let uncoded = || Err(Unsayable::Uncoded(wrong_name(wrong)));
    Ok(match wrong {
        Wrong::Attribute | Wrong::KnownShape(_) => Code::AttributeDoesNotFit,
        Wrong::UnknownAttribute => Code::UnknownAttribute,
        Wrong::NotExported => Code::NameNotPublic,
        Wrong::NoSuchField | Wrong::NotAFieldAddress => Code::NoSuchField,
        Wrong::Unbound => Code::UnknownName,
        Wrong::DeclarationWithoutDefinition => Code::DeclarationWithoutDefinition,
        Wrong::DefinedTwice => Code::NameDefinedTwice,
        Wrong::ModuleWhereValueIsAsked => Code::ModuleWhereValueIsAsked,
        Wrong::StatementNotAllowedHere => Code::StatementNotAllowedHere,
        Wrong::Mismatch { .. } | Wrong::ValuesApart | Wrong::GoalRepeated => Code::TypeMismatch,
        Wrong::NamesDisagree => Code::NamesOfPathsDisagree,
        Wrong::Entries(entries) => match entries {
            EntriesWrong::Count => Code::WrongNumberOfArguments,
            EntriesWrong::NoBinderOfThatName => Code::NoBinderOfThatName,
            EntriesWrong::GivenTwice => Code::EntryMissingOrGivenTwice,
            EntriesWrong::OutOfOrder => Code::EntryOutOfOrder,
            EntriesWrong::WithoutName => Code::EntryWithoutName,
            EntriesWrong::NotAFunction => Code::CallOfWhatIsNoFunction,
        },
        Wrong::HoleWhereItRuns => Code::HoleInRuntimePosition,
        Wrong::TupleWhereATypeGoes => Code::TupleValueWhereTypeIsExpected,
        Wrong::NotInductive => Code::MatchOnTypeWithoutConstructors,
        Wrong::MissingBranch => Code::ConstructorHasNoBranch,
        Wrong::Bound => Code::BudgetPassed,
        Wrong::DoesNotFit => Code::IntegerLiteralDoesNotFit,
        Wrong::PartNotAboveZero => Code::PartWrittenWithZero,
        Wrong::NoRule => Code::LemmaIsNoRuleOfComputation,
        Wrong::Level(_) => Code::UniverseCycle,
        Wrong::MarkDoesNotFit | Wrong::KeyOutOfPlace | Wrong::ChosenInProgram => {
            Code::MarkDoesNotFit
        }
        Wrong::BareType => Code::BareType,
        Wrong::NothingGives => Code::DeclaredValueNothingGives,
        Wrong::OpenedPassed => Code::StepInvariantDoesNotAdmit,
        Wrong::NotHeldByProof => Code::FieldNotObjective,
        Wrong::DataOutOfProof => Code::DataTakenOutOfProof,
        Wrong::NotOfSort => Code::ClassArgumentDoesNotFit,
        Wrong::NotPositive { .. } => Code::NotStrictlyPositive,
        Wrong::MayNotEnd => Code::MayNotEndInErasedPosition,
        Wrong::NoTermWhereNothingRuns | Wrong::CalledThroughNotKnown => Code::CallIsNoTerm,
        Wrong::DefaultWhereItRuns => Code::DefaultDoesNotFit,
        Wrong::UndecidedPath => Code::ConstantWrittenOnUndecidedPath,
        Wrong::NotClosed => Code::TermNotClosed,
        Wrong::Stuck => Code::ConstantIsStuck,
        Wrong::CheckerMemoryEscapes => Code::ComputedValueCannotReachRuntime,
        Wrong::InstanceGrows => Code::InstanceGrows,
        Wrong::NoLayout => Code::NoLayout,
        Wrong::ArrayCrosses => Code::ArrayCrossesByValue,
        Wrong::Promoted => Code::PromotedArgument,
        Wrong::ErasesRead => Code::InstanceErasesBinderRead,
        Wrong::SeveralAnswer => Code::SeveralTokensAnswer,
        Wrong::NoToken => Code::NoAccessHere,
        Wrong::Usage { .. } | Wrong::PartLeft => Code::UsageDoesNotMatchClass,
        Wrong::Captured { .. } => Code::CaptureOfRuntimeVariable,
        Wrong::CapturedFact { .. } => Code::CaptureOfFactNotObjective,
        Wrong::ErasedRuns => Code::ErasedDefinitionUsedAtRuntime,
        Wrong::NothingToLookAt => Code::MatchWithNothingToLookAt,
        Wrong::NotACall => Code::RecursionNotStructural,
        Wrong::NotSmaller => Code::CannotProveItEnds,
        Wrong::FrameMarkOutOfPlace { .. } => Code::FrameMarkOutOfPlace,
        Wrong::Undecided => Code::CannotInfer,
        Wrong::NotDecided(procedure) => match procedure {
            Procedure::Arithmetic => Code::ArithmeticHoleFails,
            Procedure::Products => Code::ArithmeticHoleNotDecided,
            Procedure::Equality => Code::EqualityHoleFails,
            Procedure::Judgment(judgment) => match judgment {
                Judgment::Objective | Judgment::Capturable => Code::ObjectiveFails,
                Judgment::Splits => Code::AccessNotWhole,
                Judgment::NoSize => Code::NoSizeFails,
                Judgment::Plain => Code::ValidFails,
                Judgment::NoMask => Code::OfItsThreadStored,
                Judgment::Depth => Code::DepthNotBelowLevel,
            },
        },
        Wrong::Unwritten(form) => return Err(Unsayable::Unwritten((*form).to_owned())),
        // No error of its own: it rests on the instance that failed
        // (`rests_on_failure`).
        Wrong::RestsOnInstance(..) => {
            return Err(Unsayable::Unwritten("a slot an instance that failed is at".to_owned()));
        }
        Wrong::Unread(tag) => return Err(Unsayable::Unread(format!("{tag:?}"))),
        Wrong::Missing(missing) => return Err(Unsayable::Unread(format!("{missing:?}"))),
        // A certificate the checker refuses: what the elaborator wrote
        // wrong.
        Wrong::Unrefuted
        // What the elaborator wrote wrong, which no program the language
        // allows can make the checker find.
        | Wrong::FormerType
        | Wrong::ConstructorResult
        | Wrong::Malformed
        | Wrong::Undeclared
        | Wrong::Position
        | Wrong::ActionNotStated
        | Wrong::ActionNotWitnessed
        | Wrong::ProofNotShown
        | Wrong::NewValueInside
        | Wrong::KindDiffers
        // Kinds whose code the language does not settle yet.
        | Wrong::NotAType
        | Wrong::Cut
        | Wrong::Mend
        | Wrong::Hypothesis
        | Wrong::NeverFits
        | Wrong::JoinPoint
        | Wrong::Refused(_)
        | Wrong::NoNumber
        | Wrong::MarksDiffer => return uncoded(),
    })
}

/// The place a fault was found at, in the source: its token, its node, or
/// the field of a constructor that is not positive.
pub(crate) fn fault_place(syntax: Syntax<'_>, fault: &Fault) -> Option<Place> {
    if let Some(at) = fault.token() {
        return Some(Place {
            statement: at.statement,
            at: At::Token(Token::from_word(at.token)?),
        });
    }
    let at_field = || match (fault.wrong, fault.member) {
        (Wrong::NotPositive { field }, Some(member)) => field_node(syntax, member, field),
        _ => None,
    };
    let at = fault.node().or_else(at_field)?;
    Some(Place {
        statement: at.statement,
        at: At::Node(Node::from_word(at.node)?),
    })
}

/// The node of the field at `field` among the fields of the constructor
/// `member`, or of its result where none is given.
fn field_node(
    syntax: Syntax<'_>,
    member: Member,
    field: Option<u32>,
) -> Option<luminus_terms::SourcePlace> {
    let laid = syntax.frame.members.get(member.index())?;
    let Laying::Constructor { node, .. } = laid.kind else {
        return None;
    };
    let statement = syntax.statements[laid.statement as usize];
    let declared = statement.constructor(node);
    let at = match field {
        Some(field) => declared.fields.into_iter().flatten().nth(field as usize)?,
        None => declared.result.unwrap_or(node),
    };
    Some(crate::holes::place_of(laid.statement, at))
}

/// Where a statement is said: at the name it gives, or at its start.
fn member_place(syntax: Syntax<'_>, statement: u32) -> Place {
    let written = syntax.statements[statement as usize];
    Place {
        statement,
        at: name_token(written).map_or(At::Node(written.root()), At::Token),
    }
}

/// Whether a statement that gives a name gives it `public`.
fn public(statement: Statement<'_>) -> Option<bool> {
    match statement.statement(statement.root()) {
        StatementForm::Definition { public, .. }
        | StatementForm::Declaration { public, .. }
        | StatementForm::External { public, .. } => Some(public),
        _ => None,
    }
}

/// The constructors of each `type` of the block admitted, in the order of
/// the formers.
fn types_of(syntax: Syntax<'_>, block: &Arc<Block>) -> Vec<(Arc<Block>, Member, Vec<Constructor>)> {
    let members = &syntax.frame.members;
    let mut types: Vec<(Arc<Block>, Member, Vec<Constructor>)> = Vec::new();
    for (index, laid) in members.iter().enumerate() {
        match laid.kind {
            Laying::Former { .. } => {
                types.push((Arc::clone(block), Member::of_index(index), Vec::new()));
            }
            Laying::Constructor { former, node, .. } => {
                let statement = syntax.statements[laid.statement as usize];
                let declared = statement.constructor(node);
                let constructor = Constructor {
                    name: declared
                        .name
                        .map(|name| statement.token_text(name).to_owned()),
                    member: Member::of_index(index),
                    public: declared.public,
                };
                if let Some((_, _, constructors)) =
                    types.iter_mut().find(|(_, of, _)| *of == former)
                {
                    constructors.push(constructor);
                }
            }
            Laying::Definition | Laying::External => {}
        }
    }
    types
}

/// The name of what was wrong, with no value it holds.
pub(crate) fn wrong_name(wrong: &dyn std::fmt::Debug) -> String {
    let written = format!("{wrong:?}");
    let end = written
        .find(|c: char| !c.is_alphanumeric())
        .unwrap_or(written.len());
    written[..end].to_owned()
}
