//! The statements of a block, into the members of a frozen block.
//!
//! Each statement is checked_block in the order of the file: its declared
//! type, then its body against it, or its body and the type found for it
//! written back. A member is reserved when its type is known, so the type
//! of a member mentions only the members before it. A definition that
//! fails gives one error; where it has a type it stays in the block as an
//! assumed member of that type, so that what mentions it is still
//! checked, and where it has none what mentions it is listed as not
//! checked (`language/errors.md`, What a run reports). A failed member
//! keeps the block from being admitted (`Check::failed`).
//!
//! Each statement ends in the rules (`Check::statement_ends`, or
//! `statement_fails`), given the body of each definition it wrote: they
//! write it, settle the count of uses, and give back what their logs hold
//! for the searches here. Whether each definition is an action is stated
//! when the block ends, from the reasons the rules found in each body
//! (`luminus_checker_asking`, `actions.rs`), and how each cycle of calls ends as it closes
//! (`luminus_checker_state`, `termination.rs`). A member is decided as soon as it has a type where
//! the type alone says: an action, or an erased function. The block is
//! written once: the end of the block decides each binding that waited
//! for the answer (`luminus_checker_asking`, `actions.rs`).
//!
//! `check_block` gives an `CheckedBlock`: the frozen block, the names it gives,
//! the place of each member, its diagnostics and what was not checked.
//!
//! Where the block ends the rules run every judgment it owes there
//! (`Check::block_ends`), which takes the check: what they refuse is said
//! here, over the check that ended (`Judged`), and the rules freeze the
//! block and admit it, stating the levels the check kept, or refuse it
//! (`Judged::admit`): a block where an error was said is refused by the
//! rules' note of the errors said (`ErrorsSaid`), which every error said
//! passes, and one whose lemma states no rule by the admission, which
//! asks each lemma (`Lemmas`). A refusal of the admission where nothing
//! was said is LUS7001 at the member refused, and a lemma that states no
//! rule LUS2051. The check writes a site on each sort and on each
//! mention of a block that has a level, and none on a mention of a block
//! with none. A cycle of levels is LUS2006 at the place the site that
//! closes it was written (`admission_refused`).
//!
//! The kinds of the function types that read a `type` while it lacks
//! constructors are found when it has its last one, in place, and what
//! branched on one waited for it (`Forming::ends`).
//!
//! A declaration that plays a role a rule reads
//! (`#[role(name)]`) is stated so in its block, and a shape the rule does
//! not read is LUS1015 at the attribute (`state_role`); a role with an
//! expected type is checked against the type the role is read at
//! (`expected_types.rs`, `fits_expected`).
//!
//! The shape of a `type` and of its constructors is not judged here: the
//! rules of a declaration answer as each is declared
//! (`Check::declare_former`, `Forming`). A `type` with a declared type,
//! written on its definition or on its forward declaration, is proposed
//! with the class the sort of that type writes where `type` writes none
//! (`Check::class_declared`), and the rule of its former says whether it
//! stands at that type.
//!
//! Time: the walk of each statement, once, the freeze of the block, and
//! its admission (`Judged::admit`), which asks each lemma of it whether
//! it states a rule; for that, the place of each block of another
//! module the block reads, one lookup each. Space: the builder and the
//! region of the check, which the next block uses again.

use luminus_checker_state::checker::{Answered as _, Reading as _};
use std::sync::Arc;

use luminus_diagnostics::{Code, Diagnostic, Message, Value as Named};
use luminus_reduced::{BinderForm, Expression, Name, Node, Postfix, Statement, StatementForm};
use luminus_rules::terms::{
    Acts, Block, Declaration, FreezeError, Instruction, Kind, Known, Member, NumberOf, Operation,
    Read, Site, TagWidth,
};
use luminus_rules::{
    Admissions, Check, Fresh, Limits, NotFrozen, Refused, Region, RuleRefused, Typed, Value, Wrong,
};

use crate::ends::finish;
use crate::expression::{check_against, infer, not_built};
use crate::functions::function;
use crate::layer::Walking;
use crate::signatures::{as_written, binders_to};
use luminus_checker_report::blame::{blame, said};
use luminus_checker_state::checker::{
    Checker, CheckerState, Own, Stop, Stopping, Written, name as at_name, node as at_node,
};
use luminus_checker_state::context::PushedFrame;
use luminus_checker_state::layer::CheckerLayer;
use luminus_checker_state::resolve::{no_field, stands_for};
use luminus_checker_state::roles::own;
use luminus_names::blocks::BlockSource;
use luminus_names::marks::{Marking, marking};
use luminus_names::names::{
    At, CheckedBlock, Constructor, Export, Failure, Found, Gives, Names, NotChecked, Place,
    Program, Standing, Stands,
};
use luminus_names::role_table::Role;
use luminus_structures::{Map, Set, TrailedMap};

/// The end of a statement of the block: the rules end it with the bodies
/// it wrote (`Check::statement_ends`), or as failed; what the count of
/// uses refuses is said, the cycles the bodies close are closed, and the
/// roles it owes are stated. An error said is what keeps the block from
/// standing (`check_block`). Whether its walk stood.
pub(crate) fn statement_ends(
    check: &mut Walking<'_>,
    outcome: Stopping<()>,
    diagnostics: usize,
    declared: usize,
) -> bool {
    // What the rows the statement asked rest on is its own.
    luminus_checker_state::roles::rows_told(check);
    state_budget(check, declared);
    let bodies = check.logs.bodies.take();
    let (walked, ended) = match outcome {
        Ok(()) => {
            crate::root_module::defined(check);
            (
                true,
                check.rules.statement_ends(&bodies).map_err(Stop::from),
            )
        }
        Err(stop) => (false, Err(stop)),
    };
    let ended = match ended {
        Ok(ended) => ended,
        Err(stop) => {
            check.logs.known_owed.clear();
            let stop = match check.rules.statement_fails() {
                Ok(()) => stop,
                Err(wrong) => Stop::from(wrong),
            };
            let root = check.state.statement().root();
            luminus_checker_report::blame::blame_ended(check, stop, at_node(root));
            debug_assert!(
                check.state.said().len() > diagnostics
                    || check.state.statement_facts().mentions_untyped().is_some(),
                "a statement that fails says why"
            );
            return walked;
        }
    };
    let root = check.state.statement().root();
    luminus_checker_report::usage::said(check, ended.faults, at_node(root));
    check.state.holds_found(ended.not_ending, ended.asked);
    let mentions = match ended.mentions {
        Ok(mentions) => mentions,
        Err(wrong) => {
            said(check, wrong, at_node(root));
            Vec::new()
        }
    };
    check.state.add_reasons(ended.reasons);
    let written: Vec<Member> = bodies.iter().map(luminus_rules::Defined::member).collect();
    // Each cycle of calls that is whole now is closed.
    luminus_checker_state::termination::bodies_written(check, &written, mentions);
    // A definition the rules know is checked by its body, which
    // unfolds once its cycle is closed.
    for (role, member) in check.logs.known_owed.take() {
        if let Err(stop) = state_role(check, Some(role), Some(member)) {
            luminus_checker_report::blame::blame_ended(check, stop, at_node(root));
        }
    }
    walked
}

/// Checks one block of a file, given the statements of the file, the
/// names the blocks before it gave and the modules of the run, which
/// hold every module the file reaches. A block that stands is admitted
/// before it is shared, and states what its check kept of its levels. It
/// answers with the region of its check, for the next block.
#[must_use]
pub fn check_block<'s>(
    statements: &'s [Statement<'s>],
    source: &BlockSource,
    names: &'s Names,
    program: &'s Program,
    region: Region,
    limits: Limits,
    admissions: &'s mut Admissions,
) -> (CheckedBlock, Region) {
    let first = statements[source.statements[0] as usize];
    // The levels of the block are what its rules ask of them.
    let ranks = luminus_levels::LeastRanks::new(limits.steps);
    // The rules of the lemmas of the blocks of the file before this one
    // and of the modules below that state one; the members of the file,
    // of the modules of the blocks it reads and of the modules of roles
    // below by the row a rule asks them by.
    let mut rules_check = Check::new(
        region,
        limits,
        ranks,
        luminus_rules::InForceForBlock {
            rules: names.rules_in_force(program),
            rows: names.rows_in_force(program),
        },
    );
    let errors_said = rules_check
        .errors_said()
        .expect("a check made now has lent nothing");
    let mut check = Walking::new(luminus_checker_tokens::layer::Tokens::new(
        luminus_checker_search::layer::Searching::new(luminus_checker_asking::layer::Asking::new(
            Checker {
                rules: rules_check,
                state: CheckerState::new(
                    (statements, first),
                    (names, program),
                    (admissions, errors_said),
                    &luminus_checker_search::deciders::DECIDED,
                ),
            },
        )),
    ));
    // The operations of numbers the block stands on, before anything is
    // said.
    crate::operators::read_number_operations(&mut check);
    let mut exports = Vec::new();
    for &index in &source.statements {
        check.start_statement(statements[index as usize], index);
        // No reading is open between two top-level statements.
        check.forget_met();
        // Each statement spends within the budgets of the run, and its
        // `budget(n)` raises them from the attribute on.
        let run = check.state.admissions().limits();
        check.within(run);
        let diagnostics = check.state.said().len();
        let declared = check.state.places().len();
        let outcome = statement(&mut check, &mut exports);
        statement_ends(&mut check, outcome, diagnostics, declared);
        // A definition alone in its cycle with no list is walked again,
        // its function as one that calls itself (`measure.rs`, `again`).
        crate::measure::again_owed(&mut check, statements);
    }
    undefined(&mut check);
    // What the checker searches where the block ends, which the rules
    // hold where it ends: how each cycle left open ends, and which
    // definitions are actions.
    luminus_checker_state::termination::block_ends(&mut check);
    luminus_checker_asking::actions::settle(&mut check);
    luminus_checker_state::roles::rows_told(&mut check);
    let (
        Checker {
            rules: block_check,
            state,
        },
        mut walked,
    ) = check.into_parts();
    let mut ended = Checker {
        rules: block_check.block_ends(),
        state,
    };
    block_end_said(&mut ended, &mut walked, statements);
    // Where the block said an error, or a definition mentions a name with
    // no type, what the admission refuses was said already: the rules
    // refuse it, and nothing more is said of it.
    let reported =
        !walked.logs.not_checked.is_empty()
            || ended.state.said().iter().any(|diagnostic| {
                diagnostic.code.severity() == luminus_diagnostics::Severity::Error
            });
    let shapes = std::mem::take(&mut walked.shapes);
    let sites_made = luminus_rules::Reads::sites_made(&ended.rules).to_vec();
    // Each `type` that nothing binds, with its constructors, is set apart
    // in a block of its own where it mentions no other member, and is
    // that shape's block of the run (`Check::shape_apart`).
    // What the lemmas of the block are asked against, where it is
    // admitted (`Lemmas`): the place of each block of another module it
    // reads, one lookup for each.
    let header = names.header();
    let elsewhere = luminus_rules::Reads::writer(&ended.rules)
        .imports()
        .map(|block| Arc::as_ptr(block) as usize)
        .filter(|address| !names.holds(*address))
        .filter_map(|address| {
            let module = program.home(address)?;
            let (height, name) = module.order();
            let place = module.names().order().get(&address).copied().unwrap_or(0);
            Some((address, ((height, Arc::<str>::from(name)), place)))
        })
        .collect();
    let lemmas = luminus_rules::Lemmas {
        file: names.rules(),
        beyond: program.rules(),
        module: (header.height, Arc::from(header.name.as_str())),
        file_blocks: names.order(),
        elsewhere,
    };
    let Checker {
        rules: judged,
        state,
    } = ended;
    let mut run = state.into_ended();
    let (frozen, region) = judged.admit(run.admissions, &shapes, run.errors_said, &lemmas);
    let set_apart: Vec<(Arc<Block>, Vec<Member>)> = frozen
        .as_ref()
        .answer()
        .map(|frozen| frozen.set_apart.clone())
        .unwrap_or_default()
        .into_iter()
        .map(|at| (Arc::clone(&shapes[at].1), shapes[at].0.clone()))
        .collect();
    // A block of no member is none, and stands where the rules admit it.
    let stood = frozen
        .as_ref()
        .answer()
        .is_some_and(|frozen| frozen.shown.admitted.as_ref().answer().is_some());
    let frozen = (!run.places.is_empty()).then_some(frozen);
    let roles_read = std::mem::take(&mut run.roles_read);
    let roles = std::mem::take(&mut run.roles);
    let instances = std::mem::take(&mut run.instances);
    let numbers = std::mem::take(&mut run.numbers);
    let instances_failed = std::mem::take(&mut run.instances_failed)
        .into_iter()
        .map(|(name, statement)| (name.to_owned(), statement))
        .collect();
    // A row of a `match` reached on several paths is walked on each, and
    // says there what it says once.
    let mut diagnostics = std::mem::take(&mut run.diagnostics);
    let mut said = Set::default();
    diagnostics.retain(|diagnostic| said.insert((diagnostic.code, diagnostic.place)));
    let mut rules = Vec::new();
    let mut whole = stood;
    // The members that stay are numbered anew, and what names them follows.
    let mut members: Vec<Option<Member>> = Vec::new();
    let block = match frozen {
        None => None,
        Some(Ok(frozen)) => {
            let sites = frozen.sites;
            members = frozen.members;
            run.places = std::mem::take(&mut run.places)
                .into_iter()
                .zip(&members)
                .filter_map(|(place, kept)| kept.map(|_| place))
                .collect();
            for export in &mut exports {
                if let Gives::Own(member) = &mut export.gives {
                    *member = member.and_then(|member| members[member.index()]);
                }
            }
            // A block that stands is admitted before it is shared: it
            // states the levels its check kept, with the ranks found
            // here, and each lemma of it states a rule, or the admission
            // says why not.
            let shown = frozen.shown;
            let admitted = match shown.admitted {
                Ok(admitted) => {
                    rules = shown.rules;
                    Some(admitted)
                }
                Err(refused) => {
                    if let Some((member, refused)) = &shown.no_rule {
                        diagnostics.push(no_rule(names, refused, run.places[member.index()]));
                    } else if !reported {
                        diagnostics.extend(admission_refused(
                            refused,
                            shown.blamed,
                            &run.places,
                            &sites_made,
                            &sites,
                        ));
                    }
                    None
                }
            };
            Some((shown.block, admitted))
        }
        Some(Err(NotFrozen::Open)) => {
            whole = false;
            diagnostics.push(Diagnostic::new(
                Code::CompilerFault,
                run.places[0],
                Message::new("the checker left an unknown open in a block that stands"),
            ));
            None
        }
        Some(Err(NotFrozen::Refused(FreezeError::TooLarge))) => {
            whole = false;
            diagnostics.push(
                Diagnostic::new(
                    Code::BudgetPassed,
                    run.places[0],
                    Message::new(
                        "the block holds more members or imports, or nests under more \
                         binders, than a block holds",
                    ),
                )
                .found_by("errors.md#limits"),
            );
            None
        }
        Some(Err(NotFrozen::Refused(_))) => {
            whole = false;
            diagnostics.push(Diagnostic::new(
                Code::CompilerFault,
                run.places[0],
                Message::new("the checker left a block it cannot freeze"),
            ));
            None
        }
    };
    let types = match &block {
        Some((block, _)) => types_of(&run.own_types, (block, &members), &set_apart),
        None => Vec::new(),
    };
    // A block that stood is the one admitted; one that did not holds no
    // admission.
    let standing = match block {
        Some((_, Some(admitted))) if whole => Standing::Stands(Some(admitted)),
        Some((block, _)) => Standing::Failed(Some(block)),
        None if whole => Standing::Stands(None),
        None => Standing::Failed(None),
    };
    let checked_block = CheckedBlock {
        standing,
        exports,
        types,
        shapes: set_apart.into_iter().map(|(block, _)| block).collect(),
        places: run.places,
        diagnostics,
        not_checked: walked.logs.not_checked.into_vec(),
        symbols: run
            .symbols
            .into_iter()
            .map(|symbol| luminus_names::names::ExternalSymbol {
                member: symbol
                    .member
                    .and_then(|member| members.get(member.index()).copied().flatten()),
                ..symbol
            })
            .collect(),
        roles,
        roles_read,
        instances,
        operations: numbers,
        instances_failed,
        rules,
    };
    (checked_block, region)
}

/// The constructors of each `type` of a block, by the block and the
/// member its former is once frozen: the block, or the block a `type`
/// that nothing binds was set apart in. In the order of the formers.
fn types_of(
    own_types: &Map<Member, Vec<Constructor>>,
    (block, members): (&Arc<Block>, &[Option<Member>]),
    set_apart: &[(Arc<Block>, Vec<Member>)],
) -> Vec<(Arc<Block>, Member, Vec<Constructor>)> {
    let place = |member: Member| -> Option<(&Arc<Block>, Member)> {
        if let Some(Some(kept)) = members.get(member.index()) {
            return Some((block, *kept));
        }
        set_apart.iter().find_map(|(apart, group)| {
            let at = group.iter().position(|of| *of == member)?;
            Some((apart, apart.members().nth(at)?))
        })
    };
    let mut formers: Vec<&Member> = own_types.keys().collect();
    formers.sort_unstable_by_key(|former| former.index());
    formers
        .into_iter()
        .filter_map(|former| {
            let (block, at) = place(*former)?;
            let constructors = own_types[former]
                .iter()
                .filter_map(|constructor| {
                    let (_, member) = place(constructor.member)?;
                    Some(Constructor {
                        member,
                        ..constructor.clone()
                    })
                })
                .collect();
            Some((Arc::clone(block), at, constructors))
        })
        .collect()
}

/// What is said of a lemma that states a rule of computation and is
/// none (LUS2051).
fn no_rule(names: &Names, refused: &RuleRefused, place: Place) -> Diagnostic<Place> {
    let why = match refused {
        RuleRefused::NoPattern => "its left side is no call of a definition on patterns".to_owned(),
        RuleRefused::ConditionNoGoal(binder) => format!(
            "binder {} of the lemma is not named by its left side, so it is a condition, and \
             its type is no goal: no proposition, and for a rule of a goal of no class `ghost`",
            binder + 1
        ),
        RuleRefused::StatusesDisagree => "its right side is below its left side only where a \
                                          member is compared otherwise than another rule of \
                                          its file compares it, so reading the two might not end"
            .to_owned(),
        RuleRefused::MayNotEnd => "its right side is not below its left side in the order of \
                                   the rules, so reading it might not end"
            .to_owned(),
        RuleRefused::Overlaps(block, member) => {
            let other = names.entries().iter().find(|(_, named)| {
                matches!(&named.stands, Stands::Member(of, at) if Arc::ptr_eq(of, block) && at == member)
            });
            let name = other.map_or("itself", |(name, _)| name.as_str());
            format!(
                "a term that its left side and the left side of `{name}` both read is read \
                 two ways that do not convert"
            )
        }
        RuleRefused::OfJudgment => "its goal is a judgment read off a type, which an \
                                    `#[instance]` at a former states"
            .to_owned(),
        RuleRefused::DoesNotJoin => "its left side computes, by the definitions, to a value \
                                     that does not convert with its right side"
            .to_owned(),
        RuleRefused::OfAnotherFile => "its left side is a call of a definition of another \
                                       module: a rule is stated in the file of that \
                                       definition, and a lemma about it states `Equal`"
            .to_owned(),
        RuleRefused::Bound(budget) => {
            return Diagnostic::new(
                Code::BudgetPassed,
                place,
                luminus_checker_state::checker::passed("the check of the rule", *budget),
            )
            .found_by("errors.md#limits");
        }
    };
    Diagnostic::new(
        Code::LemmaIsNoRuleOfComputation,
        place,
        Message::new("{why}").with("why", Named::Text(why)),
    )
}

/// What a refusal of the rules is reported as: a cycle of levels at
/// the place its site was written (LUS2006), a budget where the check
/// reached its bound, a defect of the compiler at the member refused
/// otherwise, and nothing where the block mentions a block refused
/// before it.
pub(crate) fn admission_refused(
    refused: Refused,
    blamed: Option<Site>,
    places: &[Place],
    sites_made: &[(Site, luminus_rules::Spot)],
    sites: &[Option<Site>],
) -> Option<Diagnostic<Place>> {
    let place = *match refused.member {
        Some(member) => places.get(member.index()),
        None => places.first(),
    }?;
    Some(match refused.reason {
        Wrong::NotAdmitted => return None,
        Wrong::Level => {
            // The site of the block, back to the site the walk wrote.
            let written = blamed.and_then(|site| {
                let index = sites.iter().position(|copy| *copy == Some(site))?;
                let (_, spot) = sites_made
                    .iter()
                    .find(|(written, _)| written.index() == index)?;
                Place::of_spot(*spot)
            });
            let place = written.unwrap_or(place);
            Diagnostic::new(Code::UniverseCycle, place, Message::new(""))
                .found_by("theory.md#universes")
        }
        Wrong::Bound(budget) => Diagnostic::new(
            Code::BudgetPassed,
            place,
            luminus_checker_state::checker::passed("the admission of the block", budget),
        )
        .found_by("errors.md#limits"),
        Wrong::Unanswered => Diagnostic::new(
            Code::UnknownName,
            place,
            Message::new(
                "a rule reads here a role of the library that no declaration before this one plays: a module of roles reads its own roles from the statement after the one that declares them",
            ),
        )
        .found_by("library.md#roles"),
        Wrong::InstanceGrows(at) => Diagnostic::new(
            Code::InstanceGrows,
            Place::of_spot(at).unwrap_or(place),
            Message::new(
                "this argument grows from a binder that reaches it again around the cycle: each \
                 turn would need a copy of its own",
            ),
        ),
        // Every other refusal is a defect of the compiler, said by the name
        // the rules give it.
        reason @ (Wrong::Malformed(_) | Wrong::Undeclared | Wrong::Misplaced | Wrong::PartDropped | Wrong::LeftOpen | Wrong::ConstantNotClosed | Wrong::Failed | Wrong::Recursion | Wrong::MayNotEnd | Wrong::Position | Wrong::Mismatch | Wrong::Unfitted | Wrong::NotRefuted | Wrong::Unread | Wrong::NotAType | Wrong::NotAFunction | Wrong::ArgumentCount | Wrong::FunctionUnexpected | Wrong::BinderCount | Wrong::Kind | Wrong::Mark | Wrong::KeyOutOfPlace | Wrong::CopyFails(_) | Wrong::NotAnInductive | Wrong::UnnamedInCell | Wrong::BranchCount | Wrong::MissingBranch(_) | Wrong::HypothesisType | Wrong::NeverFits | Wrong::SequenceUnexpected | Wrong::Positivity | Wrong::OfItsThreadStored | Wrong::FieldCount | Wrong::TupleUnexpected | Wrong::NoCell | Wrong::NotAFieldAddress | Wrong::CellType | Wrong::View | Wrong::Cut | Wrong::Mend | Wrong::Tag | Wrong::NotARecord | Wrong::RecordMatched | Wrong::FormerType | Wrong::ConstructorResult | Wrong::ProofNotShown | Wrong::KnownShape | Wrong::NoNumber | Wrong::DoesNotFit | Wrong::PartNotAboveZero | Wrong::NotForgettable | Wrong::WrongMain | Wrong::ErasedWriteToOuter | Wrong::ListUnexpected | Wrong::NoRule | Wrong::NotStatedAsRead | Wrong::ActionNotStated | Wrong::ActionNotWitnessed | Wrong::NewValueInsideExpression | Wrong::Given(_) | Wrong::Fault(_)) => Diagnostic::new(
            Code::AdmissionRefused,
            place,
            Message::new("the rules do not admit the block where it ends: {reason}")
                .with("reason", Named::Text(format!("{reason:?}"))),
        )
        .found_by("README.md#what-is-trusted"),
    })
}

/// Says what a member is by its type, as soon as it has one: an action
/// where the type takes or gives a value used once, and none where the
/// type is of an erased function, which runs nothing. Any other member is
/// decided when the block ends.
pub(crate) fn decide_by_type(check: &mut Walking<'_>, member: Member, type_: Value) {
    let decided = match check.acts_by_type(type_) {
        Ok(true) => Some(true),
        Ok(false) => match check.telescope(type_) {
            Ok(telescope) if telescope.kind() == Some(Kind::Erased) => Some(false),
            _ => None,
        },
        Err(_) => None,
    };
    if let Some(decided) = decided {
        let acts = match decided {
            // An action by its type alone has a reason of its own.
            true => Acts::Yes {
                rank: std::num::NonZeroU32::MIN,
            },
            false => Acts::No,
        };
        check.rules.state_acts(member, acts);
    }
}

/// A forward declaration with no definition is an error, and its name is
/// assumed at its type.
fn undefined(check: &mut Walking<'_>) {
    let (run, writer) = check.below.state_and_rules();
    let mut left: Vec<(Member, u32)> = run
        .own()
        .values()
        .filter(|own| !own.defined)
        .filter_map(|own| Some((own.member?, own.statement)))
        .collect();
    left.sort_unstable();
    for &(member, _) in &left {
        writer.failed(member);
        let place = run.places()[member.index()];
        run.say(Diagnostic::new(
            Code::DeclarationWithoutDefinition,
            place,
            Message::new(""),
        ));
    }
}

/// A new member, at the place its errors are reported.
pub(crate) fn reserve(check: &mut Walking<'_>, at: At) -> Member {
    let (run, writer) = check.below.state_and_rules();
    let place = run.place(at);
    run.reserved_at(place);
    writer.reserve_member()
}

/// Refuses a name that the file or the block already defines.
fn new_name<'s>(check: &mut Walking<'s>, name: Name) -> Stopping<&'s str> {
    let run = &mut check.below.state;
    let written = run.statement().text(name);
    let now = run.statement_index();
    let earlier = run.own().contains_key(written)
        || run
            .names()
            .entries()
            .get(written)
            .is_some_and(|named| named.statement < now);
    if earlier {
        return Err(run.error_found_by(
            Code::NameDefinedTwice,
            "syntax.md#definitions",
            at_name(name),
            Message::new("`{name}` is defined before")
                .with("name", Named::Text(written.to_owned())),
        ));
    }
    Ok(written)
}

fn statement<'s>(check: &mut Walking<'s>, exports: &mut Vec<Export>) -> Stopping<()> {
    let first = luminus_checker_state::checker::unknowns(check).made();
    let run = &check.below.state;
    let (statement, index) = (run.statement(), run.statement_index());
    let export = |name: &str, public: bool, member: Option<Member>| Export {
        name: name.to_owned(),
        statement: index,
        public,
        gives: Gives::Own(member),
    };
    match statement.statement(statement.root()) {
        StatementForm::Binding { pattern, value, .. } => {
            module_pattern(check, exports, pattern, value)
        }
        StatementForm::Definition {
            name,
            public,
            declared_type: None,
            value,
            ..
        } if !check.state.own().contains_key(statement.text(name))
            && let Some(stands) = stands_for(check, value)? =>
        {
            // The name is the module, or the field of a module, that the
            // path ends in.
            let written = new_name(check, name)?;
            exports.push(Export {
                name: written.to_owned(),
                statement: index,
                public,
                gives: Gives::Alias(stands.clone()),
            });
            Ok(())
        }
        StatementForm::Declaration {
            name,
            public,
            declared_type,
        } => {
            let written = new_name(check, name)?;
            let reserved = reserve(check, at_name(name));
            // Its attributes are the definition's, and stand where the
            // definition may have them (`language/syntax.md`, Attributes).
            let target = definition_target(check, written);
            let attributes = luminus_checker_state::attributes::read(
                check,
                statement.attributes(statement.root()),
                target,
                luminus_checker_state::attributes::Ahead::default(),
            );
            // The attributes read, or the stop of reading them, which is
            // said below.
            let (read, unread) = match attributes {
                Ok(read) => (Some(read), None),
                Err(stop) => (None, Some(stop)),
            };
            let ahead = read
                .as_ref()
                .map_or_else(Default::default, |read| read.ahead);
            let instance = read.as_ref().and_then(|read| read.instance);
            let role = read.as_ref().and_then(|read| read.role);
            let logged = read
                .as_ref()
                .and_then(|read| read.log.as_ref().map(|(node, _)| *node));
            // The declaration stands with its type where only an
            // attribute failed: the two are two places. The type, or the
            // stop of the declaration, which passes up where the
            // statement ends.
            let declared = signature(check, reserved, declared_type, first).and_then(|declared| {
                check.rules.declare(reserved, &declared.0)?;
                Ok(declared)
            });
            let (declared, type_) = match declared {
                Ok((typed, type_)) => (Ok(typed), Some(type_)),
                Err(stop) => (Err(stop), None),
            };
            let placed = match (&read, type_) {
                (Some(attributes), Some(type_)) => declared_kind(check, type_).and_then(|kind| {
                    luminus_checker_state::attributes::placed(check, attributes, &kind)
                }),
                (None, _) => unread.map_or(Ok(()), Err),
                (Some(_), None) => Ok(()),
            };
            // A log is read where its former is defined.
            let (declared, type_) = match (declared, type_, logged) {
                (Ok(_), Some(_), Some(node)) => (
                    Err(not_built(
                        check,
                        node,
                        "`log` before a forward declaration",
                        "syntax.md#definitions",
                    )),
                    None,
                ),
                (declared, type_, _) => (declared, type_),
            };
            let member = match type_ {
                Some(type_) => {
                    decide_by_type(check, reserved, type_);
                    Some(reserved)
                }
                None => {
                    check.rules.failed(reserved);
                    None
                }
            };
            if let (Some(member), Some(role)) = (member, role) {
                check.logs.known_owed.push((role, member));
            }
            // An attribute that failed is said, and the declaration
            // stands with its type, which its definition is checked
            // against: the two are two places.
            if let Err(stop) = placed {
                luminus_checker_report::blame::blamed(check, stop, at_name(name))?;
            }
            // An instance counts from the declaration on.
            let outcome = declared.map(|_| ());
            let outcome = state_instance(check, instance, name, member, outcome);
            check.state.name_own(
                written,
                Own {
                    statement: index,
                    member,
                    defined: member.is_none(),
                    ahead,
                },
            );
            exports.push(export(written, public, member));
            untyped(check, written, outcome)
        }
        StatementForm::External {
            attributes,
            name,
            public,
            declared_type,
            symbol,
        } => {
            let attributes = luminus_checker_state::attributes::read(
                check,
                attributes,
                luminus_checker_state::attributes::Target::External,
                luminus_checker_state::attributes::Ahead::default(),
            );
            let written = new_name(check, name)?;
            let attributes = match attributes {
                Ok(attributes) => attributes,
                Err(stop) => {
                    // It failed and left no type: its name is bound to
                    // nothing.
                    exports.push(export(written, public, None));
                    return Err(stop);
                }
            };
            // A mark before the type says how the name holds the value.
            let (mark, constant, unmarked) = crate::constructors::marked_type(check, declared_type);
            if constant {
                return Err(check.state.error_found_by(
                    Code::MarkDoesNotFit,
                    "values.md#constants-and-keys",
                    luminus_checker_state::checker::node(declared_type),
                    Message::new("a declared value is no key: `constant` stands at the head of the type of a binder or of a result"),
                ));
            }
            let declared = declared(check, unmarked, first, None).and_then(|(typed, type_)| {
                let what = top_level_class(check, type_, true, mark, declared_type)?;
                luminus_checker_state::attributes::placed(check, &attributes, &what)?;
                let stated = luminus_checker_state::attributes::stated_of_external(
                    check,
                    &attributes,
                    type_,
                )?;
                Ok((typed, type_, stated))
            });
            let (member, declared) = match declared {
                Ok((typed, type_, stated)) => {
                    let member = reserve(check, at_name(name));
                    let variadic = crate::signatures::variadic_place(check, unmarked);
                    check
                        .rules
                        .declare_external(member, &typed, mark, variadic, stated)?;
                    luminus_checker_asking::crossing::declared(
                        check,
                        (member, name, symbol),
                        unmarked,
                        type_,
                        variadic,
                    )?;
                    (Some(member), Ok((typed, type_)))
                }
                Err(stop) => (None, Err(stop)),
            };
            let declared = declared.and_then(|(_, type_)| match (&attributes.log, member) {
                (Some((node, logs)), Some(member)) => {
                    crate::logs_declared::declared(check, (*node, logs), (member, type_), first)
                }
                _ => Ok(()),
            });
            let declared = declared.and_then(|()| state_role(check, attributes.role, member));
            let declared = state_instance(check, attributes.instance, name, member, declared);
            exports.push(export(written, public, member));
            untyped(check, written, declared)
        }
        StatementForm::Definition {
            attributes,
            name,
            public,
            declared_type,
            value,
        } => {
            let written = statement.text(name);
            let ahead = check
                .state
                .own()
                .get(written)
                .copied()
                .filter(|own| !own.defined);
            let (class, form) = match marking(statement, value) {
                Marking::Type(class, operand) => (Some(class), operand),
                Marking::Plain
                | Marking::Sort(..)
                | Marking::Kind(..)
                | Marking::Constant(_)
                | Marking::Holding { .. } => (None, value),
            };
            let is_type = matches!(statement.expression(form), Expression::Type { .. });
            let target = luminus_checker_state::attributes::Target::definition(statement, value);
            // An attribute written before the forward declaration too is
            // written twice.
            let before = ahead.map_or_else(Default::default, |own| own.ahead);
            let attributes =
                match luminus_checker_state::attributes::read(check, attributes, target, before) {
                    Ok(attributes) => attributes,
                    // The definition failed, and its declaration keeps
                    // its type.
                    Err(stop) if let Some(own) = ahead => {
                        check.state.name_own(
                            written,
                            Own {
                                defined: true,
                                ..own
                            },
                        );
                        if let Some(member) = own.member {
                            check.rules.failed(member);
                        }
                        return Err(stop);
                    }
                    Err(stop) => {
                        // It failed and left no type: its name is bound to
                        // nothing.
                        let written = new_name(check, name)?;
                        check.state.name_own(
                            written,
                            Own {
                                statement: index,
                                member: None,
                                defined: true,
                                ahead: luminus_checker_state::attributes::Ahead::default(),
                            },
                        );
                        exports.push(export(written, public, None));
                        return Err(stop);
                    }
                };
            let tag = attributes
                .tag
                .or_else(|| before.tag.map(|width| (width, value)));
            if let Some(ahead) = ahead {
                // What the attributes of the declaration read is read here.
                luminus_checker_state::attributes::carried(check, before);
                // The export is that of the declaration, and the name is
                // `public` where either says so.
                let member = ahead
                    .member
                    .expect("a declaration with a type waits for its body");
                if let Some(export) = exports.iter_mut().find(|export| export.name == written) {
                    export.public |= public;
                }
                let own = *check
                    .state
                    .own()
                    .get(written)
                    .expect("the declaration is there");
                check.state.name_own(
                    written,
                    Own {
                        defined: true,
                        ..own
                    },
                );
                if !is_type {
                    if let Some(written_type) = declared_type
                        && let Err(stop) = declaration_converts(check, member, written_type, first)
                    {
                        check.rules.failed(member);
                        return Err(stop);
                    }
                    let outcome = define_ahead(check, member, value, first).and_then(|declared| {
                        luminus_checker_state::attributes::placed(check, &attributes, &declared)
                    });
                    if let Err(stop) = outcome {
                        // It keeps its declared type, and is assumed.
                        check.rules.failed(member);
                        return Err(stop);
                    }
                    return Ok(());
                }
                // A `type` declared ahead is the member its declaration
                // made, so what mentioned it before mentions the type, and
                // it stands at the type declared, which a type its
                // definition writes converts with.
                let outcome = match declared_type {
                    Some(written_type) => declaration_converts(check, member, written_type, first),
                    None => Ok(()),
                }
                .and_then(|()| {
                    let Some(Declaration::Declared { type_ }) = check.writer().declaration(member)
                    else {
                        return Err(Wrong::malformed().into());
                    };
                    let environment = check.writer().environment_now();
                    Ok(check.evaluate(type_, environment)?)
                });
                let mut constructors = Vec::new();
                let outcome = outcome.and_then(|declared| {
                    let at = declared_type.map_or(at_name(name), at_node);
                    type_definition(
                        check,
                        (name, class, form, tag),
                        first,
                        &mut constructors,
                        (Some(member), Some((declared, at))),
                    )
                });
                if let Err(stop) = outcome {
                    check.rules.failed(member);
                    return untyped(check, written, Err(stop));
                }
                return untyped(check, written, outcome);
            }
            let written = new_name(check, name)?;
            if is_type {
                // The type it declares, at which its former stands: the
                // member is declared at it before its former is, as one
                // declared ahead is.
                let declared = declared_type
                    .map(|node| {
                        let (typed, type_) = declared(check, node, first, None)?;
                        let member = reserve(check, at_name(name));
                        check.rules.declare(member, &typed)?;
                        Ok::<_, Stop>((member, (type_, at_node(node))))
                    })
                    .transpose();
                let mut constructors = Vec::new();
                let outcome = declared.and_then(|declared| {
                    type_definition(
                        check,
                        (name, class, form, tag),
                        first,
                        &mut constructors,
                        (
                            declared.map(|(member, _)| member),
                            declared.map(|(_, at)| at),
                        ),
                    )
                });
                let member = check.state.self_type();
                let outcome = outcome.and_then(|()| match (&attributes.log, member) {
                    (Some((node, logs)), Some(member)) => {
                        let type_ =
                            luminus_checker_asking::log_entries::former_type(check, member)?;
                        crate::logs_declared::declared(check, (*node, logs), (member, type_), first)
                    }
                    _ => Ok(()),
                });
                let outcome = outcome.and_then(|()| state_role(check, attributes.role, member));
                check.state.name_own(
                    written,
                    Own {
                        statement: index,
                        member,
                        defined: true,
                        ahead: luminus_checker_state::attributes::Ahead::default(),
                    },
                );
                exports.push(export(written, public, member));
                return untyped(check, written, outcome);
            }
            let mut member = None;
            let outcome = definition(check, name, declared_type, value, first, &mut member)
                .and_then(|declared| {
                    luminus_checker_state::attributes::placed(check, &attributes, &declared)
                });
            if let (Ok(()), Some(member), Some(role)) = (&outcome, member, attributes.role) {
                check.logs.known_owed.push((role, member));
            }
            let outcome = match (outcome, member) {
                (Err(stop), Some(member)) => {
                    // It keeps its declared type, and is assumed.
                    check.rules.failed(member);
                    Err(stop)
                }
                (outcome, _) => outcome,
            };
            let outcome = state_instance(check, attributes.instance, name, member, outcome);
            check.state.name_own(
                written,
                Own {
                    statement: index,
                    member,
                    defined: true,
                    ahead: luminus_checker_state::attributes::Ahead::default(),
                },
            );
            exports.push(export(written, public, member));
            untyped(check, written, outcome)
        }
        StatementForm::Write { .. } | StatementForm::Expression(_) | StatementForm::Error => {
            Err(not_built(
                check,
                statement.root(),
                "this statement at the top of a file",
                "syntax.md#definitions",
            ))
        }
    }
}

/// A pattern on a module at the top level: each entry binds a name of
/// the file to the field of that name, `name = other` binding `other`,
/// and `public` before an entry exports the name the file binds
/// (`language/syntax.md`, Modules and visibility). An entry that names
/// no `public` field binds its name to nothing, so that what mentions it
/// is not checked.
fn module_pattern<'s>(
    check: &mut Walking<'s>,
    exports: &mut Vec<Export>,
    pattern: Node,
    value: Node,
) -> Stopping<()> {
    let run = &check.below.state;
    let (statement, index) = (run.statement(), run.statement_index());
    let no_module = |check: &mut Walking<'s>| {
        check.state.error_found_by(
            Code::StatementNotAllowedHere,
            "syntax.md#modules-and-visibility",
            at_node(value),
            Message::new("bind a module, or take the value apart inside a body"),
        )
    };
    let luminus_reduced::Pattern::Apart {
        head: luminus_reduced::Head::Tuple,
        fields,
        alias: None,
    } = statement.pattern(pattern)
    else {
        return Err(no_module(check));
    };
    let Some(Stands::Module(module)) = stands_for(check, value)? else {
        return Err(no_module(check));
    };
    let mut outcome = Ok(());
    for entry in fields {
        let entry = statement.entry(entry);
        let Some(bound) = statement.pattern(entry.value).bare() else {
            outcome = Err(check.state.error_found_by(
                Code::StatementNotAllowedHere,
                "syntax.md#modules-and-visibility",
                at_node(entry.value),
                Message::new("an entry of a pattern on a module is `name` or `name = other`"),
            ));
            continue;
        };
        let field = entry.name.unwrap_or(bound);
        let twice = exports
            .iter()
            .any(|export| export.statement == index && export.name == statement.text(bound));
        let written = match new_name(check, bound) {
            Ok(_) if twice => {
                outcome = Err(check.state.error_found_by(
                    Code::NameDefinedTwice,
                    "syntax.md#modules-and-visibility",
                    at_name(bound),
                    Message::new("`{name}` is bound twice by this pattern")
                        .with("name", Named::Text(statement.text(bound).to_owned())),
                ));
                continue;
            }
            Ok(written) => written,
            Err(stop) => {
                outcome = Err(stop);
                continue;
            }
        };
        let run = &mut check.below.state;
        let stands = match module.field(statement.text(field)) {
            (Found::Public, Some(stands)) => stands.clone(),
            (found, _) => {
                outcome = Err(no_field(run, module, field, found));
                Stands::Failed(Failure {
                    module: Arc::from(run.names().header().name.as_str()),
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
    outcome
}

/// States the `budget(n)` of the statement on what it declared from
/// `declared` on and on the member it defined, which the rules read.
fn state_budget(check: &mut Walking<'_>, declared: usize) {
    let (run, writer) = check.below.state_and_rules();
    let Some(budget) = run.statement_facts().budget() else {
        return;
    };
    let members: Vec<Member> = writer
        .writer()
        .members()
        .skip(declared)
        .take(run.places().len() - declared)
        .collect();
    for member in members.into_iter().chain(check.statement_walk.defining) {
        writer.state_budget(member, budget);
    }
}

/// How the backend's table lays out a declared former of the library,
/// and what it is to the rules of a record in a cell
/// (`language/compilation.md`, Layout; `language/memory.md`).
fn laid_out_former(name: Role) -> Known {
    use luminus_rules::terms::Table;
    let table = match name {
        Role::Byte => Some(Table::Byte),
        Role::Pointer | Role::Thread => Some(Table::Address),
        Role::Array => Some(Table::Array),
        Role::Unaligned => Some(Table::Unaligned),
        Role::Float => Some(Table::Float),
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
        | Role::Natural
        | Role::Integer
        | Role::Bool
        | Role::List
        | Role::StaticCell
        | Role::Obligations
        | Role::ThreadId
        | Role::FirstThread
        | Role::Bound
        | Role::InvariantKind
        | Role::Mask
        | Role::Signal
        | Role::Device
        | Role::Sign
        | Role::Width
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
        | Role::Shell
        | Role::NamedPiece
        | Role::Option
        | Role::Effects
        | Role::Event
        | Role::Exited
        | Role::Result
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
        | Role::Pack
        | Role::Unpack
        | Role::Precision
        | Role::LayoutOf
        | Role::Layout
        | Role::Scalar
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
        | Role::Decision
        | Role::Content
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
        | Role::Kept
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
        | Role::RemainderOf => None,
    };
    let memory = match name {
        Role::Pointer => Some(luminus_rules::terms::Memory::Pointer),
        Role::Access => Some(luminus_rules::terms::Memory::Access),
        Role::Shell => Some(luminus_rules::terms::Memory::Shell),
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
        | Role::Natural
        | Role::Integer
        | Role::Bool
        | Role::List
        | Role::StaticCell
        | Role::Obligations
        | Role::ThreadId
        | Role::FirstThread
        | Role::Bound
        | Role::InvariantKind
        | Role::Mask
        | Role::Signal
        | Role::Device
        | Role::Sign
        | Role::Width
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
        | Role::NamedPiece
        | Role::Option
        | Role::Effects
        | Role::Event
        | Role::Exited
        | Role::Result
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
        | Role::Byte
        | Role::Unaligned
        | Role::Pack
        | Role::Unpack
        | Role::Float
        | Role::Precision
        | Role::LayoutOf
        | Role::Layout
        | Role::Scalar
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
        | Role::Decision
        | Role::Content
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
        | Role::Kept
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
        | Role::RemainderOf => None,
    };
    Known::Former {
        table,
        memory,
        cells: None,
    }
}

/// The member `fraction` of the fraction type a name of it is of.
fn fraction_of(name: Role) -> Role {
    match name {
        Role::RationalBottomIsPositive
        | Role::RationalFractionKeepsRatio
        | Role::RationalsOfEqualCrossProductsAreEqual
        | Role::RationalSum
        | Role::RationalProduct
        | Role::RationalNegation
        | Role::RationalDifference
        | Role::RationalDivided
        | Role::RationalInverse
        | Role::RationalLess
        | Role::RationalLessOrEqual => Role::RationalFraction,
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
        | Role::Natural
        | Role::Integer
        | Role::Bool
        | Role::List
        | Role::StaticCell
        | Role::Obligations
        | Role::ThreadId
        | Role::FirstThread
        | Role::Bound
        | Role::InvariantKind
        | Role::Mask
        | Role::Signal
        | Role::Device
        | Role::Sign
        | Role::Width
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
        | Role::Option
        | Role::Effects
        | Role::Event
        | Role::Exited
        | Role::Result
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
        | Role::Precision
        | Role::LayoutOf
        | Role::Layout
        | Role::Scalar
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
        | Role::Decision
        | Role::Content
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
        | Role::Kept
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
        | Role::RemainderOf => Role::PartFraction,
    }
}

/// Puts a declaration written `#[instance]` in the table of instances at
/// its slot (`language/tokens.md`, The table of instances), whether its
/// definition stood or failed: a failed one keeps its declared type, and
/// is assumed there, so no other instance takes its place. The slot is
/// read off the result of its type, past the binders of a function type:
/// a trait at a type whose head is a declared former, LUS1015 otherwise.
/// The declaration stands in the module of the trait or of the former,
/// LUS1015 otherwise, and a second one at a slot is LUS1007. One whose
/// type failed has no slot and is kept by its name: a hole that finds no
/// instance rests on it (`luminus_checker_state`, `resolve.rs`, `CheckerState::instance`).
///
/// Time: the binders of the type, and three lookups.
fn state_instance(
    check: &mut Walking<'_>,
    attribute: Option<Node>,
    name: luminus_reduced::Name,
    member: Option<Member>,
    outcome: Stopping<()>,
) -> Stopping<()> {
    let Some(node) = attribute else {
        return outcome;
    };
    let Some(member) = member else {
        let run = &mut check.below.state;
        let written = run.statement().text(name);
        let statement = run.statement_index();
        run.instance_failed(written, statement);
        return outcome;
    };
    let does_not_fit = |check: &mut Walking<'_>, text: &'static str| {
        check.state.error_found_by(
            Code::AttributeDoesNotFit,
            "tokens.md#traits-and-instances",
            at_node(node),
            Message::new(text),
        )
    };
    let declared = check.declared_type_of(luminus_rules::terms::Target::Own(member))?;
    // Read past the binders of each function type to the judgment or the
    // trait it gives.
    let read = check.read_goal_head(
        declared,
        &mut |check, function| {
            let mut telescope = check.telescope(function)?;
            for _ in 0..telescope.count() {
                check.bind(&mut telescope)?;
            }
            Ok::<_, luminus_checker_state::checker::Stop>(Some(check.result(&telescope)?))
        },
        &mut |check, head| Ok(check.judgment_at(head)?),
    )?;
    let type_ = match read {
        luminus_rules::GoalHead::Stopped(_, at_judgment) => at_judgment,
        luminus_rules::GoalHead::Result(result) => result,
        luminus_rules::GoalHead::Waits(_) => declared,
    };
    // The slot of an instance is read where its declaration stands, at the
    // top level, which names its trait and its former as written: a type
    // whose head waits there names neither.
    let slot = match luminus_checker_asking::instances::slot_of(check, type_) {
        Ok(Some(slot)) => slot,
        Ok(None) | Err(Stop::Waits(_)) => {
            return Err(does_not_fit(
                check,
                "`instance` stands before a definition or an `external` whose type is a trait at a type whose head is a declared former",
            ));
        }
        Err(stop) => return Err(stop),
    };
    let names = check.state.names();
    let own = |address: usize| address == 0 || names.holds(address);
    if !own(slot.0.0) && !own(slot.1.0) {
        return Err(does_not_fit(
            check,
            "an instance is declared in the module of its trait or in the module of its former",
        ));
    }
    let run = &check.below.state;
    if run.declares_instance(slot) || names.instances().contains_key(&slot) {
        return Err(check.state.error_found_by(
            Code::NameDefinedTwice,
            "tokens.md#traits-and-instances",
            at_node(node),
            Message::new("this module declares the instance of this trait at this former twice"),
        ));
    }
    // An instance the rules read is stated so, and the rules check
    // it: of a judgment (`Known::Instance`), which the walk of a type asks
    // by the former (`Check::instance_at`), and of `View`
    // (`Known::ViewOf`), which the row of `Equal` asks by the former.
    let ((trait_block, trait_member), (former_block, former_member)) = slot;
    let trait_ = trait_known(check, trait_block, trait_member);
    let judgment = trait_.and_then(luminus_rules::terms::Judgment::instanced_by);
    if (judgment.is_some() || trait_ == Some(Known::View)) && check.writer().known(member).is_none()
    {
        let mut target =
            |address: usize, member: Member| -> Stopping<luminus_rules::terms::Target> {
                Ok(match address {
                    0 => luminus_rules::terms::Target::Own(member),
                    address => {
                        let (run, writer) = check.below.state_and_rules();
                        let Some(block) = run.block_at(address) else {
                            return Err(luminus_rules::Wrong::malformed().into());
                        };
                        writer.import(block, member)
                    }
                })
            };
        let former = target(former_block, former_member)?;
        let known = match judgment {
            Some(judgment) => Known::Instance { judgment, former },
            None => Known::ViewOf {
                view: target(trait_block, trait_member)?,
                former,
            },
        };
        if check
            .rules
            .state_known(member, Some(known))
            .refused_as_none()?
            .is_none()
        {
            return Err(does_not_fit(
                check,
                "this instance does not have the shape the rules read it by",
            ));
        }
    }
    check.state.instance_declared(slot, member);
    outcome
}

/// The name the rules know a member to be, of the block in work where
/// its address is zero.
fn trait_known(
    check: &mut Walking<'_>,
    address: usize,
    member: Member,
) -> Option<luminus_rules::terms::Known> {
    use luminus_rules::terms::Read as _;
    match address {
        0 => check.writer().known(member),
        address => check.state.block_at(address)?.known(member),
    }
}

/// States what the rules know of a member that plays a role
/// (`#[role(name)]`, `language/library.md`, Roles), where its role is one
/// a rule reads (`luminus_rules`, `known.rs`), and checks
/// the shape: a shape the rule does not read is LUS1015 at the attribute,
/// and a role it names beside itself that the run does not have is
/// LUS1004 there. A role with an expected type is checked against it as
/// well (`expected_types.rs`, `fits_expected`).
fn state_role(
    check: &mut Walking<'_>,
    role: Option<(Role, Node)>,
    member: Option<Member>,
) -> Stopping<()> {
    let (Some((name, node)), Some(member)) = (role, member) else {
        return Ok(());
    };
    // A role the member names beside itself, where the run has it.
    let mut missing = None;
    let mut companion = |name: Role| {
        let (run, writer) = check.below.state_and_rules();
        let found = run.role(name);
        if found.is_none() {
            missing.get_or_insert(name);
        }
        let (block, member) = found?;
        Some(writer.import(block, member))
    };
    // An operation of the system `of`.
    let operation = |operation, of: Option<luminus_rules::terms::Target>| {
        of.map(|of| Known::Operation { operation, of })
    };
    let known = match name {
        // What the role table says of a role a rule reads alone.
        Role::LayoutOf
        | Role::Replicate
        | Role::Content
        | Role::List
        | Role::Effects
        | Role::Event
        | Role::Exited
        | Role::Result => name.known_alone(),
        Role::Unit => Some(Known::Unit),
        Role::Empty => Some(Known::Empty),
        Role::Equivalent => Some(Known::Equivalent),
        Role::Objective => Some(Known::Judged(luminus_rules::terms::Judgment::Objective)),
        Role::Splits => Some(Known::Judged(luminus_rules::terms::Judgment::Splits)),
        Role::Fractional => Some(Known::Fractional),
        Role::Divisible => Some(Known::Divisible),
        Role::Shelled => Some(Known::Shelled),
        Role::Capturable => Some(Known::Judged(luminus_rules::terms::Judgment::Capturable)),
        Role::NoSize => Some(Known::Judged(luminus_rules::terms::Judgment::NoSize)),
        Role::Plain => Some(Known::Judged(luminus_rules::terms::Judgment::Plain)),
        Role::NoMask => Some(Known::Judged(luminus_rules::terms::Judgment::NoMask)),
        Role::OneValue => Some(Known::Judged(luminus_rules::terms::Judgment::OneValue)),
        Role::View => Some(Known::View),
        Role::Depth => companion(Role::Natural).map(|natural| Known::Depth { natural }),
        Role::Nodes => companion(Role::Natural).map(|natural| Known::Nodes { natural }),
        Role::Array => {
            companion(Role::List)
                .zip(companion(Role::Content))
                .map(|(list, content)| Known::Former {
                    table: Some(luminus_rules::terms::Table::Array),
                    memory: None,
                    cells: Some([list, content]),
                })
        }
        Role::Thread
        | Role::Shell
        | Role::Access
        | Role::Pointer
        | Role::Byte
        | Role::Unaligned
        | Role::Float => Some(laid_out_former(name)),
        Role::Vector => companion(Role::LaneCount).map(|count| Known::Former {
            table: Some(luminus_rules::terms::Table::Vector { count }),
            memory: None,
            cells: None,
        }),
        Role::Lane => Some(Known::Lane),
        Role::Splat | Role::Insert => Some(Known::VectorLiteral),
        Role::Rep => companion(Role::LayoutOf).map(|layout| Known::Rep { layout }),
        Role::RepCells | Role::FixedIntegerBytes | Role::AddressRep => {
            let word = match name {
                Role::RepCells => luminus_rules::terms::RepWord::Cells,
                Role::FixedIntegerBytes => luminus_rules::terms::RepWord::Integer,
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
                | Role::Natural
                | Role::Integer
                | Role::Bool
                | Role::List
                | Role::StaticCell
                | Role::Obligations
                | Role::ThreadId
                | Role::FirstThread
                | Role::Bound
                | Role::InvariantKind
                | Role::Mask
                | Role::Signal
                | Role::Device
                | Role::Sign
                | Role::Width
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
                | Role::Option
                | Role::Effects
                | Role::Event
                | Role::Exited
                | Role::Result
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
                | Role::Precision
                | Role::LayoutOf
                | Role::Layout
                | Role::Scalar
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
                | Role::Decision
                | Role::Content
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
                | Role::AddressRep
                | Role::Valid
                | Role::Kept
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
                | Role::RemainderOf => luminus_rules::terms::RepWord::Address,
            };
            companion(Role::Rep).map(|rep| Known::RepWord { word, rep })
        }
        Role::Allocate => Some(Known::Allocates),
        Role::Opened => Some(Known::Opened),
        Role::Fence
        | Role::Load
        | Role::Store
        | Role::CompareExchange
        | Role::ReadModifyWrite
        | Role::RiseLoad
        | Role::RiseStore => Some(Known::Instruction(Instruction::Atomic)),
        Role::SequentialLoad
        | Role::SequentialStore
        | Role::SequentialCompareExchange
        | Role::SequentialReadModifyWrite => {
            Some(Known::Instruction(Instruction::Sequential { at: 0 }))
        }
        Role::Resolve => Some(Known::Instruction(Instruction::Resolution)),
        Role::TextAddress | Role::ConstantAddress => Some(Known::StaticAddress),
        Role::AtOffset => Some(Known::AtOffset),
        Role::Retype => Some(Known::Retype),
        Role::Outer => Some(Known::Outer),
        Role::Pack | Role::Unpack => companion(Role::Unaligned).map(|unaligned| Known::Packing {
            packs: name == Role::Pack,
            unaligned,
        }),
        Role::BitsOf => companion(Role::Natural).map(|of| Known::NumberOf {
            number: NumberOf::Bits,
            of,
        }),
        Role::FromBits => companion(Role::BitsOf).map(|bits_of| Known::FromBits { bits_of }),
        Role::Natural => Some(Known::Natural),
        Role::StaticCell => Some(Known::StaticCell),
        Role::Obligations => companion(Role::List).map(|list| Known::Obligations { list }),
        Role::Waited => {
            companion(Role::Obligations).map(|obligations| Known::Waited { obligations })
        }
        Role::Observe => Some(Known::Instruction(Instruction::Observation)),
        Role::Progressed => Some(Known::Progressed),
        Role::Mask => companion(Role::FirstThread)
            .zip(companion(Role::Bound))
            .map(|(first, bound)| Known::Mask { first, bound }),
        Role::Device => Some(Known::Device),
        Role::ArrayLength => Some(Known::ArrayLength),
        Role::Frame => Some(Known::Frame),
        Role::EndCell => Some(Known::EndCell),
        Role::Held | Role::HeldBounded => Some(Known::Held),
        Role::Sign => Some(Known::Sign),
        Role::Width => Some(Known::Width),
        Role::Part => Some(Known::Part),
        Role::Rational => Some(Known::Rational),
        // A fraction type: its member `fraction`, then what names it.
        Role::PartFraction | Role::RationalFraction => {
            let signed = name == Role::RationalFraction;
            let (of, top, bottom) = if signed {
                (Role::Rational, Role::RationalTop, Role::RationalBottom)
            } else {
                (Role::Part, Role::PartTop, Role::PartBottom)
            };
            companion(of)
                .zip(companion(top))
                .zip(companion(bottom))
                .map(|((of, top), bottom)| Known::Fraction {
                    of,
                    top,
                    bottom,
                    signed,
                })
        }
        Role::PartTopIsPositive => companion(Role::PartFraction).map(|of| Known::FractionLaw {
            law: luminus_rules::terms::FractionLaw::TopPositive,
            of,
        }),
        Role::PartBottomIsPositive | Role::RationalBottomIsPositive => companion(fraction_of(name))
            .map(|of| Known::FractionLaw {
                law: luminus_rules::terms::FractionLaw::BottomPositive,
                of,
            }),
        Role::PartFractionKeepsRatio | Role::RationalFractionKeepsRatio => {
            companion(fraction_of(name)).map(|of| Known::FractionLaw {
                law: luminus_rules::terms::FractionLaw::KeepsRatio {
                    above: name == Role::PartFractionKeepsRatio,
                },
                of,
            })
        }
        Role::PartsOfEqualCrossProductsAreEqual | Role::RationalsOfEqualCrossProductsAreEqual => {
            companion(fraction_of(name)).map(|of| Known::FractionLaw {
                law: luminus_rules::terms::FractionLaw::OneSpelling,
                of,
            })
        }
        Role::PartSum | Role::RationalSum => {
            operation(Operation::Sum, companion(fraction_of(name)))
        }
        Role::PartHalf => operation(Operation::Half, companion(fraction_of(name))),
        Role::PartRest => operation(Operation::Difference, companion(fraction_of(name))),
        Role::PartQuotient | Role::RationalDivided => {
            operation(Operation::Quotient, companion(fraction_of(name)))
        }
        Role::PartInverse | Role::RationalInverse => {
            operation(Operation::Inverse, companion(fraction_of(name)))
        }
        Role::RationalNegation => operation(Operation::Negation, companion(fraction_of(name))),
        Role::RationalDifference => operation(Operation::Difference, companion(fraction_of(name))),
        Role::PartProduct | Role::RationalProduct => {
            let sum = if name == Role::PartProduct {
                Role::PartSum
            } else {
                Role::RationalSum
            };
            let of = companion(fraction_of(name));
            let sum = companion(sum);
            sum.and_then(|sum| operation(Operation::Product { sum }, of))
        }
        Role::PartLess | Role::RationalLess => {
            operation(Operation::Less, companion(fraction_of(name)))
        }
        Role::PartLessOrEqual | Role::RationalLessOrEqual | Role::IntegerLessOrEqual => {
            let of = if name == Role::IntegerLessOrEqual {
                companion(Role::Integer)
            } else {
                companion(fraction_of(name))
            };
            let (unit, empty) = (companion(Role::Unit), companion(Role::Empty));
            unit.zip(empty)
                .and_then(|(unit, empty)| operation(Operation::LessOrEqual { unit, empty }, of))
        }
        Role::NaturalSum => operation(Operation::Sum, companion(Role::Natural)),
        // The truncated difference, and the one that holds the proof
        // that its second operand is at most its first, by its binders.
        Role::TruncatedDifference | Role::NaturalDifference => {
            operation(Operation::Difference, companion(Role::Natural))
        }
        Role::Half => operation(Operation::Half, companion(Role::Natural)),
        Role::QuotientCount => operation(Operation::QuotientCount, companion(Role::Natural)),
        Role::RemainderCount => operation(Operation::RemainderCount, companion(Role::Natural)),
        Role::Equal => companion(Role::Unit)
            .zip(companion(Role::Empty))
            .map(|(unit, empty)| Known::Equal { unit, empty }),
        Role::Quotient => {
            companion(Role::Equivalent).map(|equivalent| Known::Quotient { equivalent })
        }
        Role::Computes => companion(Role::Equal).map(|equal| Known::Computes { equal }),
        Role::Gives => Some(Known::Gives),
        Role::Integer => companion(Role::Natural).map(|natural| Known::Integer { natural }),
        Role::FixedInteger => companion(Role::Sign)
            .zip(companion(Role::Width))
            .map(|(sign, width)| Known::FixedInteger { sign, width }),
        Role::NaturalProduct | Role::PowerOfTwo | Role::IntegerProduct => {
            let (of, sum) = if name == Role::IntegerProduct {
                (Role::Integer, Role::IntegerSum)
            } else {
                (Role::Natural, Role::NaturalSum)
            };
            let (of, sum) = (companion(of), companion(sum));
            sum.and_then(|sum| {
                let made = if name == Role::PowerOfTwo {
                    Operation::PowerOfTwo { sum }
                } else {
                    Operation::Product { sum }
                };
                operation(made, of)
            })
        }
        Role::NaturalLessOrEqual => {
            let (of, unit, empty) = (
                companion(Role::Natural),
                companion(Role::Unit),
                companion(Role::Empty),
            );
            unit.zip(empty)
                .and_then(|(unit, empty)| operation(Operation::LessOrEqual { unit, empty }, of))
        }
        Role::SignedDifference => {
            let (of, integer) = (companion(Role::Natural), companion(Role::Integer));
            integer.and_then(|integer| operation(Operation::SignedDifference { integer }, of))
        }
        Role::NaturalOf | Role::IntegerOf => {
            let (of, fixed) = if name == Role::NaturalOf {
                (companion(Role::Natural), companion(Role::FixedInteger))
            } else {
                (companion(Role::Integer), companion(Role::FixedInteger))
            };
            of.zip(fixed).map(|(of, fixed)| Known::NumberOf {
                number: if name == Role::NaturalOf {
                    NumberOf::Natural { fixed }
                } else {
                    NumberOf::Integer { fixed }
                },
                of,
            })
        }
        Role::IntegerNegation => operation(Operation::Negation, companion(Role::Integer)),
        Role::IntegerSum => operation(Operation::Sum, companion(Role::Integer)),
        Role::NaturalTotalQuotient => operation(Operation::Quotient, companion(Role::Natural)),
        Role::NaturalTotalRemainder => operation(Operation::Remainder, companion(Role::Natural)),
        Role::IntegerTotalQuotient => operation(Operation::Quotient, companion(Role::Integer)),
        Role::IntegerTotalRemainder => operation(Operation::Remainder, companion(Role::Integer)),
        Role::FlooredQuotient => operation(Operation::FlooredQuotient, companion(Role::Integer)),
        Role::Modulo => operation(Operation::Modulo, companion(Role::Integer)),
        Role::IntegerMinimum => operation(Operation::Minimum, companion(Role::Integer)),
        Role::IntegerMaximum => operation(Operation::Maximum, companion(Role::Integer)),
        // Names the compiler reads, that no rule knows.
        Role::ViewEqual
        | Role::ViewDiffer
        | Role::ViewNotDiffer
        | Role::ViewInRange
        | Role::ViewInjective
        | Role::Symmetry
        | Role::Transitivity
        | Role::Congruence
        | Role::Not
        | Role::Decision
        | Role::DecideNot
        | Role::NaturalFirstPairsAreAccessible
        | Role::Lexicographic
        | Role::PartTop
        | Role::PartBottom
        | Role::RationalTop
        | Role::RationalBottom
        | Role::DecidePartLess
        | Role::DecidePartLessOrEqual
        | Role::DecidePartEqual
        | Role::Accessible
        | Role::EveryNaturalIsAccessible
        | Role::Length
        | Role::Append
        | Role::Take
        | Role::Drop
        | Role::Update
        | Role::Contents
        | Role::ContentAt
        | Role::FrameCell
        | Role::Alloca
        | Role::ThreadId
        | Role::FirstThread
        | Role::Bound
        | Role::InvariantKind
        | Role::Signal
        | Role::WaitsOn
        | Role::Observed
        | Role::Observable
        | Role::Progress
        | Role::Forgettable
        | Role::Sliceable
        | Role::Reinterpretable
        | Role::EqualContentsGiveEqualArrays
        | Role::Freezable
        | Role::Kept
        | Role::CellsAsArray
        | Role::ToBytes
        | Role::Text
        | Role::TextOf
        | Role::TextFrozen
        | Role::ConstantFrozen
        | Role::ReadAt
        | Role::MoveOutAt
        | Role::WriteAt
        | Role::IndexOf
        | Role::AtCell
        | Role::FilledCells
        | Role::Solid
        | Role::PrependKeepsCellsFilled
        | Role::ValueWithoutArrayIsFilled
        | Role::Convert
        | Role::Absurd
        | Role::FloatLiteral
        | Role::Valid
        | Role::Bounded
        | Role::BytesOf
        | Role::Number
        | Role::Piece
        | Role::AddressAs
        | Role::FromNumbers
        | Role::Numbers
        | Role::Whole
        | Role::NumbersAtReadAsInteger
        | Role::NumberAt
        | Role::NumberAtReadsAsByte
        | Role::SizeOf
        | Role::NaturalQuotient
        | Role::NaturalRemainder
        | Role::NaturalLess
        | Role::IntegerDifference
        | Role::IntegerQuotient
        | Role::IntegerRemainder
        | Role::IntegerLess
        | Role::FixedIntegerMinimum
        | Role::FixedIntegerMaximum
        | Role::FixedIntegerLess
        | Role::FixedIntegerLessOrEqual
        | Role::DecideNaturalLess
        | Role::DecideNaturalLessOrEqual
        | Role::DecideNaturalEqual
        | Role::DecideIntegerLess
        | Role::DecideIntegerLessOrEqual
        | Role::DecideIntegerEqual
        | Role::Full
        | Role::Filled
        | Role::Read
        | Role::MoveOut
        | Role::Write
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
        | Role::RemainderOf
        | Role::NamedPiece
        | Role::Frozen
        | Role::Option
        | Role::LaneCount
        | Role::Bool
        | Role::Precision
        | Role::Layout
        | Role::Scalar
        | Role::TokenBounded
        | Role::TokensApart
        | Role::TokensAgree
        | Role::BelowFrozen
        | Role::Placed
        | Role::FixedIntegerSum
        | Role::FixedIntegerDifference
        | Role::FixedIntegerProduct
        | Role::FixedIntegerQuotient
        | Role::FixedIntegerRemainder
        | Role::DecideFixedIntegerLess
        | Role::DecideFixedIntegerLessOrEqual
        | Role::DecideFixedIntegerEqual
        | Role::DecideFixedIntegerNotEqual
        | Role::FloatSum
        | Role::FloatDifference
        | Role::FloatProduct
        | Role::FloatQuotient
        | Role::AddressOf
        | Role::DecideAddressEqual
        | Role::DecideAddressNotEqual => None,
    };
    if let Some(missing) = missing {
        return Err(luminus_checker_state::roles::not_played(
            check, name, missing, node,
        ));
    }
    // A role is checked by each reader it has: the rule
    // that reads it, and the type the checker writes it at, written
    // beside its variant (`luminus_checker_state`, `roles.rs`). A rule may read less
    // than a call is written by: an instruction is read by its kind alone.
    debug_assert!(
        known.is_some()
            || name.expected().is_some()
            || luminus_checker_state::roles::reads_constructors(name),
        "the role `{}` has neither a rule that reads it, an expected type nor constructors read by place",
        name.name()
    );
    if known.is_some()
        && check
            .rules
            .state_known(member, known)
            .refused_as_none()?
            .is_none()
    {
        return Err(check.state.error_found_by(
            Code::AttributeDoesNotFit,
            "library.md#roles",
            at_node(node),
            Message::new("this declaration does not have the shape the role `{role}` is read by")
                .with("role", Named::Text(name.name().to_owned())),
        ));
    }
    if let Err(stop) = crate::expected_types::fits_expected(check, name, member, node) {
        // A member stated no known name stands as any other.
        check.rules.state_known(member, None).refused_as_none()?;
        return Err(stop);
    }
    check.state.role_declared(name, member);
    Ok(())
}

/// Lists a definition that failed for a name with no type as not checked.
fn untyped(check: &mut Walking<'_>, name: &str, outcome: Stopping<()>) -> Stopping<()> {
    luminus_checker_state::roles::rows_told(check);
    let run = &mut check.below.state;
    match (outcome, run.statement_facts().mentions_untyped()) {
        (Err(stop), Some((mentions, failure))) => {
            check.logs.not_checked.push(NotChecked {
                name: name.to_owned(),
                mentions: (*mentions).to_owned(),
                statement: run.statement_index(),
                failure: failure.clone(),
            });
            Err(stop)
        }
        (outcome, _) => outcome,
    }
}

/// The rule of a type a declaration writes, driven: `walk` walks it where
/// nothing is counted, and the answer is the type typed.
pub(crate) fn declared_driven<'s>(
    check: &mut Walking<'s>,
    walk: impl FnOnce(&mut Walking<'s>) -> Stopping<Typed>,
) -> Stopping<Typed> {
    let declaring = check.declared_type();
    let typed = walk(check)?;
    Ok(declaring.answer(check, typed)?)
}

/// The rule of the body of a definition, driven: `walk` walks it at the
/// type the member declares, and the rule gives it as the member's.
pub(crate) fn body_driven<'s>(
    check: &mut Walking<'s>,
    member: Member,
    walk: impl FnOnce(&mut Walking<'s>, luminus_rules::Expected) -> Stopping<Typed>,
) -> Stopping<luminus_rules::Defined> {
    let defining = check.body_of(member)?;
    let walked = walk(check, defining.expected())?;
    Ok(defining.answer(check, walked)?)
}

/// A declared type: a type in which nothing is left to find. `signature`
/// is given where it is the declared type of the member in work, a
/// function type as written, with the function under the mark of `node`.
fn declared(
    check: &mut Walking<'_>,
    node: Node,
    first: usize,
    signature: Option<(Node, luminus_rules::AwaitedSignature)>,
) -> Stopping<(Typed, Value)> {
    let typed = declared_driven(check, |check| {
        if let Some((function, awaited)) = signature {
            return crate::expression::own_signature(check, (node, function), awaited);
        }
        match crate::some::formed(check, node)? {
            Some(some) => Ok(some),
            None => crate::expression::type_form(check, node),
        }
    })
    .map_err(|stop| blame(check, stop, at_node(node)))?;
    let type_ = check.value(&typed)?;
    finish(check, first)?;
    Ok((typed, type_))
}

/// The declared type of a member, walked with the member in work: its
/// binders, where it is a function type, are the parameters the calls in
/// it are read against.
fn signature(
    check: &mut Walking<'_>,
    member: Member,
    node: Node,
    first: usize,
) -> Stopping<(Typed, Value)> {
    let statement = check.state.statement();
    let form = match marking(statement, node) {
        Marking::Kind(_, operand) => operand,
        Marking::Plain
        | Marking::Sort(..)
        | Marking::Type(..)
        | Marking::Constant(_)
        | Marking::Holding { .. } => node,
    };
    luminus_rules::Typing::definition_body(check, member, |check, _, awaited| {
        let signature = match statement.expression(form) {
            Expression::FunctionType { .. } => Some((form, awaited)),
            Expression::Name(_)
            | Expression::Literal { .. }
            | Expression::Hole
            | Expression::Sort
            | Expression::SelfValue
            | Expression::SelfType
            | Expression::Constructor { .. }
            | Expression::Marked { .. }
            | Expression::Operand { .. }
            | Expression::TupleType { .. }
            | Expression::Tuple { .. }
            | Expression::List { .. }
            | Expression::Array { .. }
            | Expression::Block { .. }
            | Expression::Type { .. }
            | Expression::Function { .. }
            | Expression::Lambda { .. }
            | Expression::Match { .. }
            | Expression::Loop { .. }
            | Expression::Operation { .. }
            | Expression::Error => None,
        };
        declared(check, node, first, signature)
    })
}

/// The type a definition writes after its forward declaration, which
/// must convert with the type declared (`language/syntax.md`,
/// Definitions): each fits the other, so neither stands at a higher
/// level.
fn declaration_converts(
    check: &mut Walking<'_>,
    member: Member,
    written_type: Node,
    first: usize,
) -> Stopping<()> {
    let Some(Declaration::Declared { type_ }) = check.writer().declaration(member) else {
        return Err(Wrong::malformed().into());
    };
    let environment = check.writer().environment_now();
    let declared_type = check.evaluate(type_, environment)?;
    let (_, written) = declared(check, written_type, first, None)?;
    let at = at_node(written_type);
    luminus_checker_asking::woken::fits(check, written, declared_type, at)?;
    luminus_checker_asking::woken::fits(check, declared_type, written, at)
}

/// The body of a member declared ahead, against its declared type.
fn define_ahead(
    check: &mut Walking<'_>,
    member: Member,
    value: Node,
    first: usize,
) -> Stopping<luminus_rules::Declared> {
    let Some(Declaration::Declared { type_ }) = check.writer().declaration(member) else {
        return Err(Wrong::malformed().into());
    };
    body(check, member, value, first)?;
    let environment = check.writer().environment_now();
    let type_ = check.evaluate(type_, environment)?;
    top_level_class(check, type_, false, None, value)
}

fn body(check: &mut Walking<'_>, member: Member, value: Node, first: usize) -> Stopping<()> {
    let run = &mut check.below.state;
    run.name_self_value(Some(member));
    let function = own_function(run.statement(), value);
    let label = function.and_then(|function| match run.statement().expression(function) {
        Expression::Function {
            name: Some(label), ..
        } => Some((run.statement().text(label), member)),
        Expression::Name(_)
        | Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::SelfType
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => None,
    });
    check.statement_walk.name_definition(function, label);
    defining(check, member);
    // The calls of a part walked when the statement ends are of this
    // body too. A function that writes its signature is walked as one
    // with its type declared: the signature first, then the body, whose
    // rule is given the body the member awaits.
    let function = own_function(check.state.statement(), value);
    let body = luminus_rules::Typing::definition_body(check, member, |check, body, signature| {
        body_driven(check, member, |check, expected| match function {
            Some(function) => {
                let awaited = crate::functions::Awaited {
                    body: Some(body),
                    signature: Some(signature),
                };
                crate::expression::own_body(check, (value, function), expected, awaited)
            }
            None => check_against(check, value, expected),
        })
        .and_then(|body| finish(check, first).map(|()| body))
    })?;
    let run = &mut check.below.state;
    // The rules write the body where the statement ends.
    check.logs.bodies.push(body);
    if let Some(source) = crate::measure::source_of(run.statement(), run.statement_index(), value) {
        run.keep_source(member, source);
    }
    Ok(())
}

/// The member the statement in work defines, from here on: what `self`
/// and `main` are read by. Where the statement, or the forward
/// declaration it defines, is written `#[unfolds_only_when_closed]`, the
/// member unfolds only on closed arguments, stated before its body is
/// walked: the one place the attribute reaches the member it stands
/// before (`luminus_checker_state`, `attributes.rs`).
fn defining(check: &mut Walking<'_>, member: Member) {
    check.statement_walk.defining = Some(member);
    if check.state.statement_facts().only_when_closed() {
        check.rules.state_only_when_closed(member);
    }
}

/// The function a value is, under its mark, where it is one written
/// with its body: its binders are then the parameters its calls are
/// compared with (`luminus_rules`, `termination.rs`).
fn own_function(statement: Statement<'_>, value: Node) -> Option<Node> {
    let form = match marking(statement, value) {
        Marking::Kind(_, operand) => operand,
        Marking::Plain
        | Marking::Sort(..)
        | Marking::Type(..)
        | Marking::Constant(_)
        | Marking::Holding { .. } => value,
    };
    matches!(
        statement.expression(form),
        Expression::Function { .. } | Expression::Lambda { .. }
    )
    .then_some(form)
}

/// A definition: its declared type and its body against it, or a function
/// whose binders and result give its type, or a value and the type found
/// for it. `member` is told the member as soon as it has a type.
fn definition<'s>(
    check: &mut Walking<'s>,
    name: Name,
    declared_type: Option<Node>,
    value: Node,
    first: usize,
    member: &mut Option<Member>,
) -> Stopping<luminus_rules::Declared> {
    // The member is reserved before its type is walked: a mention there
    // of a member of its own cycle is one of its own
    // (`language/syntax.md`, Termination).
    let reserved = reserve(check, at_name(name));
    let defined = definition_of(check, reserved, declared_type, value, first, member);
    if member.is_none() {
        check.rules.failed(reserved);
    }
    defined
}

fn definition_of<'s>(
    check: &mut Walking<'s>,
    reserved: Member,
    declared_type: Option<Node>,
    value: Node,
    first: usize,
    member: &mut Option<Member>,
) -> Stopping<luminus_rules::Declared> {
    let statement = check.state.statement();
    if let Some(declared_type) = declared_type {
        let (typed, type_) = signature(check, reserved, declared_type, first)?;
        check.rules.declare(reserved, &typed)?;
        decide_by_type(check, reserved, type_);
        *member = Some(reserved);
        body(check, reserved, value, first)?;
        return top_level_class(check, type_, false, None, declared_type);
    }
    let (kind, form) = match marking(statement, value) {
        Marking::Kind(kind, operand) => (Some(kind), operand),
        Marking::Plain
        | Marking::Sort(..)
        | Marking::Type(..)
        | Marking::Constant(_)
        | Marking::Holding { .. } => (None, value),
    };
    if let Expression::Function { name: label, .. } = statement.expression(form) {
        let label = label.map(|label| statement.text(label));
        let mut declare = |check: &mut Walking<'s>, signature: &Typed| {
            finish(check, first)?;
            let (run, writer) = check.below.state_and_rules();
            writer.declare(reserved, signature)?;
            run.name_self_value(Some(reserved));
            check
                .statement_walk
                .name_label(label.map(|label| (label, reserved)));
            defining(check, reserved);
            let type_ = check.value(signature)?;
            decide_by_type(check, reserved, type_);
            *member = Some(reserved);
            Ok(())
        };
        // The signature is walked first, as the declared type of the
        // member, and then the body.
        let written =
            luminus_rules::Typing::definition_body(check, reserved, |check, body, signature| {
                let awaited = crate::functions::Awaited {
                    body: Some(body),
                    signature: Some(signature),
                };
                let subject = check.subject();
                luminus_rules::Typing::found_definition(
                    check,
                    &subject,
                    |check| {
                        function(
                            check,
                            form,
                            kind,
                            crate::functions::Before::Declare(&mut declare),
                            awaited,
                        )
                    },
                    |written| &written.typed,
                )
                .and_then(|written| finish(check, first).map(|()| written))
            })?;
        if member.is_none() || written.signature.is_none() {
            return Err(Wrong::malformed().into());
        }
        let type_ = written.typed.type_();
        // The rules write the body where the statement ends.
        let defined = check.rules.body_at_declared(reserved, written.typed)?;
        check.logs.bodies.push(defined);
        let run = &mut check.below.state;
        if let Some(source) =
            crate::measure::source_of(run.statement(), run.statement_index(), value)
        {
            run.keep_source(reserved, source);
        }
        return top_level_class(check, type_, false, None, value);
    }
    let subject = check.subject();
    let walked = luminus_rules::Typing::definition_body(check, reserved, |check, _, awaited| {
        let typed = luminus_rules::Typing::found_definition(
            check,
            &subject,
            |check| infer(check, value),
            |typed| typed,
        )?;
        finish(check, first)?;
        // The type found is the declared type of the member.
        let found = typed.type_();
        let signature = match check.weak_head(found)? {
            Value::FunctionType(_) => check.written_signature(found, awaited)?,
            Value::Sort(..)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => check.written_typed(found)?,
        };
        Ok::<_, Stop>((typed, found, signature))
    });
    let (typed, found, signature) = walked?;
    let writer = &mut check.below.rules;
    writer.declare(reserved, &signature)?;
    // The rules write the body where the statement ends.
    let defined = writer.body_at_declared(reserved, typed)?;
    check.logs.bodies.push(defined);
    defining(check, reserved);
    *member = Some(reserved);
    top_level_class(check, found, false, None, value)
}

/// What the class of its type asks of a member of the top level, blamed
/// at a node.
fn top_level_class(
    check: &mut Walking<'_>,
    type_: Value,
    external: bool,
    mark: Option<luminus_rules::terms::Class>,
    node: Node,
) -> Stopping<luminus_rules::Declared> {
    check
        .declared_class(type_, external, mark)
        .map_err(|refusal| blame(check, refusal.into(), at_node(node)))
}

/// A `type`: its former, of the type its parameters give, then each
/// constructor, of the type its fields give under the parameters. The
/// former is `Self` from its parameters on, and stays where a constructor
/// fails, with the constructors before that one. `ahead` is the member
/// declared ahead, by a forward declaration or at the type the
/// definition writes, and `declared` that type, with where it is
/// written: the class of its sort is the class of a `type` that writes
/// none, and the former stands at it, which the rule reads of the
/// member (`Check::declare_former`).
fn type_definition(
    check: &mut Walking<'_>,
    (name, class, node, tag): (
        Name,
        Option<luminus_rules::terms::Class>,
        Node,
        Option<(TagWidth, Node)>,
    ),
    first: usize,
    constructors: &mut Vec<Constructor>,
    (ahead, declared): (Option<Member>, Option<(Value, At)>),
) -> Stopping<()> {
    let class = match (class, declared) {
        (None, Some((type_, at))) => check
            .class_declared(type_)
            .map_err(|refusal| blame(check, refusal.into(), at))?,
        (class, _) => class,
    };
    type_over(
        check,
        (at_name(name), class, node),
        first,
        constructors,
        (ahead, declared),
        (&[], false),
        tag.map(|(width, _)| width),
    )?;
    // `tag(W)` stands before a `type` that needs a tag, not `ghost` or
    // `tracked`, whose last constructor `W` holds.
    if let Some((width, at)) = tag {
        let bytes = width.bytes();
        let Some(former) = check.state.self_type() else {
            return Ok(());
        };
        let last = constructors.len().saturating_sub(1) as u64;
        let held = u32::from(bytes) * 8 >= 64 || last >> (u32::from(bytes) * 8) == 0;
        let erased = matches!(
            class,
            Some(luminus_rules::terms::Class::Ghost | luminus_rules::terms::Class::Tracked)
        );
        let needs = check.own_needs_tag(former)?;
        if !held || erased || !needs {
            return Err(luminus_checker_state::attributes::does_not_fit(check, at));
        }
    }
    Ok(())
}

/// A `type` whose first parameters stand for the locals of a body it
/// mentions (`local.rs`), before those it writes. The answer is the
/// former.
pub(crate) fn type_in_block(
    check: &mut Walking<'_>,
    (name, class, node): (At, Option<luminus_rules::terms::Class>, Node),
    closed: (&[luminus_checker_asking::function_drivers::Item], bool),
) -> Stopping<Member> {
    let first = luminus_checker_state::checker::unknowns(check).made();
    let mut constructors = Vec::new();
    type_over(
        check,
        (name, class, node),
        first,
        &mut constructors,
        (None, None),
        closed,
        None,
    )?;
    check.state.self_type().ok_or(Wrong::malformed().into())
}

/// A `type`, whose label names it in its body from its former on.
/// `closed` holds the locals it closes over, and whether nothing binds
/// it: such a `type` belongs to no module, so every module may write its
/// constructors and none is `public` (LUS0005).
fn type_over<'s>(
    check: &mut Walking<'s>,
    written: (At, Option<luminus_rules::terms::Class>, Node),
    first: usize,
    constructors: &mut Vec<Constructor>,
    declaration: (Option<Member>, Option<(Value, At)>),
    closed: (&[luminus_checker_asking::function_drivers::Item], bool),
    tag: Option<TagWidth>,
) -> Stopping<()> {
    let mut label = None;
    let outcome = type_labelled(
        check,
        written,
        (first, &mut label),
        constructors,
        declaration,
        closed,
        tag,
    );
    if let Some(label) = label {
        crate::local::label_left(check, label)?;
    }
    outcome
}

/// A `type`, whose label, once its former is declared, is held in
/// `label_kept` for `type_over` to pop, whatever it answers after.
fn type_labelled<'s>(
    check: &mut Walking<'s>,
    (name, class, node): (At, Option<luminus_rules::terms::Class>, Node),
    (first, label_kept): (usize, &mut Option<PushedFrame<crate::local::TypeLabel<'s>>>),
    constructors: &mut Vec<Constructor>,
    (ahead, declared_at): (Option<Member>, Option<(Value, At)>),
    (closed, unbound): (&[luminus_checker_asking::function_drivers::Item], bool),
    tag: Option<TagWidth>,
) -> Stopping<()> {
    let statement = check.state.statement();
    let Expression::Type {
        name: label,
        parameters,
        constructors: declared,
    } = statement.expression(node)
    else {
        return Err(Wrong::malformed().into());
    };
    // The class of the type is known with its last constructor.
    check.declares_types();
    let all: Vec<Node> = parameters.into_iter().flatten().collect();
    let declared: Vec<Node> = declared.collect();
    let sort = |check: &mut Walking<'_>| Ok(check.sort(Fresh::NEW, class, false)?);
    let mut binders_of = closed.to_vec();
    binders_of.extend(as_written(&all));
    let former_type = if binders_of.is_empty() {
        sort(check)?
    } else {
        binders_to(check, None, (None, None), &binders_of, sort)?.0
    };
    finish(check, first)?;
    let written_stated = stated_parameters(check, label, &all, &declared);
    let parameters = &all[..written_stated];
    // The locals it closes over are parameters before those it writes.
    let stated = closed.len() + written_stated;
    let former = match ahead {
        Some(member) => member,
        None => reserve(check, name),
    };
    // What its declared type owes of its class is asked where it is
    // written, and the walk stands where it stood after.
    let standing = check.rules.standing_spot();
    let at = declared_at.map_or(name, |(_, at)| at);
    if declared_at.is_some() {
        luminus_checker_tokens::checked::stand_at(check, at);
    }
    let forming = check.declare_former(former, &former_type, stated as u32, tag);
    if declared_at.is_some() {
        check.rules.at(standing);
    }
    let forming = forming.map_err(|refusal| blame(check, refusal.into(), at))?;
    check.below.state.name_self_type(Some(former));
    if let Some(label) = label {
        let label = crate::local::TypeLabel {
            name: statement.text(label),
            former,
            closed: (!closed.is_empty()).then(|| closed.to_vec()),
        };
        *label_kept = Some(crate::local::label_kept(check, label));
    }
    check.below.state.declare_former(former);

    // The value parameters and the indices, which a some-type leaves out
    // and reaches by name as it reaches a field.
    let left_out: Vec<&str> = all
        .iter()
        .filter_map(|&binder| match statement.binder(binder) {
            BinderForm::Binder {
                name,
                declared_type,
                ..
            } if !writes_a_sort(statement, declared_type) => Some(statement.text(name)),
            BinderForm::Binder { .. }
            | BinderForm::Given { .. }
            | BinderForm::Variadic
            | BinderForm::Error => None,
        })
        .collect();
    for constructor in declared {
        let form = statement.constructor(constructor);
        let fields: Vec<Node> = form.fields.into_iter().flatten().collect();
        for &field in &fields {
            if let BinderForm::Binder { name, .. } = statement.binder(field)
                && left_out.contains(&statement.text(name))
            {
                return Err(check.state.error(
                    Code::ParameterAndFieldShareName,
                    at_name(name),
                    Message::new(
                        "`{name}` is a value parameter or an index of the type, which is reached by this name where it is left out: name the field otherwise",
                    )
                    .with("name", Named::Text(statement.text(name).to_owned())),
                ));
            }
        }
        for &field in &fields {
            if !matches!(statement.binder(field), BinderForm::Binder { .. }) {
                return Err(not_built(
                    check,
                    field,
                    "this field",
                    "syntax.md#inductive-types",
                ));
            }
        }
        let binders: Vec<Node> = parameters.iter().chain(&fields).copied().collect();
        let mut items = closed.to_vec();
        items.extend(as_written(&binders));
        let depth = check.state.scope().len();
        let result = |check: &mut Walking<'_>| match form.result {
            Some(result) => infer(check, result),
            None if written_stated == all.len() => at_parameters(check, former, depth, stated),
            // The type at the parameters alone is no type: an index is
            // what the constructor says it is.
            None => Err(check.state.error(
                Code::WrongNumberOfArguments,
                at_node(constructor),
                Message::new("the type has an index, so each constructor writes its result type"),
            )),
        };
        let type_ = if items.is_empty() {
            // The rule of a declared type, as the rules read a
            // constructor's type that is no function type.
            declared_driven(check, result)
                .map_err(|stop| blame(check, stop, at_node(constructor)))?
        } else {
            // Building a value is no call: the kind of the type of a
            // constructor says nothing, and is not found.
            binders_to(
                check,
                Some(Kind::Runs),
                (Some(items.len() - fields.len()), None),
                &items,
                result,
            )?
            .0
        };
        if !items.is_empty() {
            let value = check.value(&type_)?;
            crate::functions::warn_defaults(check, &items, value)?;
        }
        finish(check, first)?;
        let at = form.name.map_or(at_node(constructor), at_name);
        if unbound && form.public {
            return Err(check.state.error_found_by(
                Code::StatementNotAllowedHere,
                "syntax.md#inductive-types",
                at_node(constructor),
                Message::new(
                    "a `type` that nothing binds belongs to no module: every module may build its values, so `public` says nothing here; a named `type` holds an invariant",
                ),
            ));
        }
        let member = reserve(check, at);
        let name = form.name.map(|name| statement.text(name));
        forming.declare_constructor(check, member, &type_, name)?;
        let run = &mut check.below.state;
        let written = Constructor {
            name: name.map(str::to_owned),
            member,
            public: form.public || unbound,
        };
        run.declare_constructor(former, written.clone());
        check.fields.insert(
            member,
            Written {
                statement: run.statement_index(),
                parameters: stated as u32,
                fields,
                result: form.result,
            },
        );
        constructors.push(written);
    }
    // The type has its last constructor: the kinds that read it while it
    // lacked some are found, which wakes what waited on them.
    let formed = forming
        .ends(&mut check.rules)
        .map_err(|refusal| blame(check, refusal.into(), name))?;
    crate::steps::drain(check)?;
    // Where what its class reads is not final, the rules ask it again
    // where the block ends, and the refusal is said at its name.
    let run = &mut check.below.state;
    check
        .logs
        .formers_owed
        .push((former, run.statement_index(), name));
    formed
        .judged(&mut check.rules)
        .map_err(|refusal| blame(check, refusal.into(), name))
}

/// Whether the type a binder writes is a sort, marked or not: the
/// binder is then a type, which no some-type leaves out.
fn writes_a_sort(statement: Statement<'_>, declared_type: Node) -> bool {
    matches!(statement.expression(declared_type), Expression::Sort)
        || matches!(marking(statement, declared_type), Marking::Sort(..))
}

/// How many of the parameters of a `type` are parameters, and not
/// indices: the longest run of them, from the first, that the result
/// every constructor writes repeats as written, each by its name in its
/// place (`language/syntax.md`, Parameters and indices). A parameter with
/// a default that a result leaves out is read as repeated, and the rule of
/// a constructor refuses the result that finds another value for it. A
/// constructor that writes no result repeats them all. The result names
/// the type by `Self`, or by its label where no binder hides it, as the
/// walk of the result reads them (`local.rs`, `label`). O(the constructors
/// times the parameters and the fields).
fn stated_parameters(
    check: &Walking<'_>,
    label: Option<Name>,
    parameters: &[Node],
    constructors: &[Node],
) -> usize {
    let statement = check.state.statement();
    let name = |binder: Node| match statement.binder(binder) {
        BinderForm::Binder { name, .. } | BinderForm::Given { name, .. } => {
            Some(statement.text(name))
        }
        BinderForm::Variadic | BinderForm::Error => None,
    };
    let label = label.map(|label| statement.text(label));
    // Whether the head of a result names the type: `Self`, or its label
    // where no binder in scope at the result, around the `type`, among
    // its parameters or among the fields of the constructor, has its name.
    let names_the_type = |head: Node, fields: &[Node]| match statement.expression(head) {
        Expression::SelfType => true,
        Expression::Name(written) => {
            let written = statement.text(written);
            label == Some(written)
                && check.state.find(written).is_none()
                && !parameters
                    .iter()
                    .chain(fields)
                    .any(|binder| name(*binder) == Some(written))
        }
        Expression::Literal { .. }
        | Expression::Hole
        | Expression::Sort
        | Expression::SelfValue
        | Expression::Constructor { .. }
        | Expression::Marked { .. }
        | Expression::Operand { .. }
        | Expression::TupleType { .. }
        | Expression::Tuple { .. }
        | Expression::List { .. }
        | Expression::Array { .. }
        | Expression::Block { .. }
        | Expression::Type { .. }
        | Expression::Function { .. }
        | Expression::FunctionType { .. }
        | Expression::Lambda { .. }
        | Expression::Match { .. }
        | Expression::Loop { .. }
        | Expression::Operation { .. }
        | Expression::Error => false,
    };
    let has_default = |binder: Node| {
        matches!(
            statement.binder(binder),
            BinderForm::Binder {
                default: Some(_),
                ..
            } | BinderForm::Given {
                default: Some(_),
                ..
            }
        )
    };
    let mut stated = parameters.len();
    for &constructor in constructors {
        let form = statement.constructor(constructor);
        let Some(result) = form.result else {
            continue;
        };
        let fields: Vec<Node> = form.fields.into_iter().flatten().collect();
        let entries: Vec<Node> = match statement.expression(result) {
            Expression::Operand { primary, postfixes } if names_the_type(primary, &fields) => {
                let mut postfixes = postfixes.into_iter();
                match (
                    postfixes.next().map(|first| statement.postfix(first)),
                    postfixes.next(),
                ) {
                    (Some(Postfix::Call(entries)), None) => entries.into_iter().collect(),
                    _ => Vec::new(),
                }
            }
            Expression::Name(_)
            | Expression::Literal { .. }
            | Expression::Hole
            | Expression::Sort
            | Expression::SelfValue
            | Expression::SelfType
            | Expression::Constructor { .. }
            | Expression::Marked { .. }
            | Expression::Operand { .. }
            | Expression::TupleType { .. }
            | Expression::Tuple { .. }
            | Expression::List { .. }
            | Expression::Array { .. }
            | Expression::Block { .. }
            | Expression::Type { .. }
            | Expression::Function { .. }
            | Expression::FunctionType { .. }
            | Expression::Lambda { .. }
            | Expression::Match { .. }
            | Expression::Loop { .. }
            | Expression::Operation { .. }
            | Expression::Error => Vec::new(),
        };
        // A positional entry goes to the next parameter that writes no
        // default, and a named one to the parameter of its name; a
        // parameter with a default that the result leaves out is found
        // there, and counts as repeated.
        let is_name = |entry: Node, parameter: Node| {
            matches!(
                statement.expression(statement.entry(entry).value),
                Expression::Name(written) if name(parameter) == Some(statement.text(written))
            )
        };
        let mut positional = entries
            .iter()
            .filter(|entry| statement.entry(**entry).name.is_none());
        let repeated = parameters
            .iter()
            .take_while(|parameter| {
                let named = entries.iter().find(|entry| {
                    statement
                        .entry(**entry)
                        .name
                        .map(|written| statement.text(written))
                        == name(**parameter)
                        && name(**parameter).is_some()
                });
                match (named, has_default(**parameter)) {
                    (Some(entry), _) => is_name(*entry, **parameter),
                    (None, true) => true,
                    (None, false) => positional
                        .next()
                        .is_some_and(|entry| is_name(*entry, **parameter)),
                }
            })
            .count();
        stated = stated.min(repeated);
    }
    stated
}

/// Says what the judgments the block owes where it ends refused
/// (`Check::block_ends`): what the classes owed, the class and the
/// proposition of a `type` at its name, a field not strictly positive
/// (LUS5004) or that holds a value of its thread (LUS4025) where it is
/// written, and the copies the block demands.
fn block_end_said<'s>(
    check: &mut Checker<'s, luminus_rules::Judged<'s>>,
    walked: &mut crate::layer::Walked,
    statements: &'s [Statement<'s>],
) {
    let end = check.end().clone();
    let root = check.state.statement().root();
    luminus_checker_report::usage::said(check, end.owed.clone(), at_node(root));
    for (former, refusal) in &end.formers {
        let written = walked
            .logs
            .formers_owed
            .iter()
            .find(|(owed, _, _)| owed == former)
            .map(|&(_, index, name)| (index, name));
        if let Some((index, name)) = written {
            check
                .state
                .stand_in_statement(statements[index as usize], index);
            match Stop::from(*refusal) {
                // What its former waits on was said where it was written.
                Stop::Waits(_) | Stop::Reported => {}
                Stop::Refusal(refused) => said(check, refused, name),
            }
        }
    }
    let stuck = |check: &mut Checker<'s, luminus_rules::Judged<'s>>,
                 refusal: &luminus_rules::Refusal| match Stop::from(*refusal) {
        // What a field waits on was said where it was written.
        Stop::Waits(_) | Stop::Reported => {}
        Stop::Refusal(refused) => {
            let at = check.state.statement().root();
            said(check, refused.wrong(), at_node(at));
        }
    };
    match &end.positive {
        Err(refusal) => stuck(check, refusal),
        Ok(Some((constructor, field))) => {
            let message = match field {
                Some(_) => "the type being defined stands here where it is not strictly positive",
                None => "the type being defined stands in an index",
            };
            let place = field_place(check, &walked.fields, *constructor, *field);
            check.state.say(Diagnostic::new(
                Code::NotStrictlyPositive,
                place,
                Message::new(message),
            ));
        }
        Ok(None) => {}
    }
    match &end.of_its_thread {
        Err(refusal) => stuck(check, refusal),
        Ok(Some((constructor, field))) => {
            let place = field_place(check, &walked.fields, *constructor, Some(*field));
            check.state.say(Diagnostic::new(
                Code::OfItsThreadStored,
                place,
                Message::new(
                    "a field holds a value of its thread, as a `Mask` or an `Opened`, which stays where its thread holds it: pass it as a binder instead",
                ),
            ));
        }
        Ok(None) => {}
    }
    luminus_checker_report::copies::said(check, &end.copies);
    // A call that leaned on a member not decided yet, which the block
    // states an action: it gives a new value where nothing runs. Each is
    // told where the driver said a part stands.
    for &spot in &end.leaned {
        let place = Place::of_spot(spot)
            .unwrap_or_else(|| luminus_checker_state::checker::standing_place(check));
        check.state.say(
            Diagnostic::new(
                Code::CallIsNoTerm,
                place,
                Message::new(
                    "this calls an action: it gives a new value each time it runs, and nothing runs here",
                ),
            )
            .found_by("theory.md#rules"),
        );
    }
    // A comparison the walk went on past that the rules found not equal
    // where the block ends: said where it was asked, unless the block
    // said an error already, which a statement that failed leaves.
    let said = check
        .state
        .said()
        .iter()
        .any(|diagnostic| diagnostic.code.severity() == luminus_diagnostics::Severity::Error);
    if let (Err(unmet), false) = (&end.comparisons, said) {
        let place = Place::of_spot(unmet.spot)
            .unwrap_or_else(|| luminus_checker_state::checker::standing_place(check));
        let run = &mut check.state;
        run.stand_in_statement(statements[place.statement() as usize], place.statement());
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other refusal is said by `blame`, which names each"
        )]
        match unmet.reason {
            Wrong::Mismatch => {
                let reported = luminus_checker_report::printer::mismatch(
                    check,
                    unmet.found,
                    unmet.expected,
                    "theory.md#conversion-and-equality",
                    place,
                );
                debug_assert!(matches!(reported, Stop::Reported), "a mismatch is said");
            }
            reason => luminus_checker_report::blame::said(check, reason, place),
        }
    }
}

/// Where a field of a constructor is written, or its result where no
/// field is named.
fn field_place<C>(
    check: &mut Checker<'_, C>,
    fields: &TrailedMap<Member, Written>,
    constructor: Member,
    field: Option<u32>,
) -> Place {
    let reserved = check.state.places()[constructor.index()];
    let Some(written) = fields.get(&constructor) else {
        return reserved;
    };
    let node = match field {
        Some(field) => written
            .fields
            .get((field - written.parameters) as usize)
            .copied(),
        None => written.result,
    };
    node.map_or(reserved, |node| {
        Place::new(written.statement, at_node(node))
    })
}

/// The former at the parameters in scope from `depth`: what a constructor
/// gives where it writes no result.
fn at_parameters(
    check: &mut Walking<'_>,
    former: Member,
    depth: usize,
    count: usize,
) -> Stopping<Typed> {
    let head = own(check, former)?;
    if count == 0 {
        return Ok(head);
    }
    let subject = check.subject();
    let applied = luminus_checker_tokens::checked::called(
        check,
        head,
        &subject,
        count,
        |check, parameter| {
            let Value::Local(local) = check.state.scope()[depth + parameter.position].local else {
                return Err(Stop::from(luminus_rules::Wrong::malformed()));
            };
            Ok::<_, Stop>(check.variable(Fresh::NEW, local)?)
        },
    )?;
    Ok(applied)
}

/// What the definition of a forward declaration is, as far as its form
/// shows, for the attributes of the declaration: the first definition of
/// the name after it, which its file holds. O(the statements between the
/// two).
fn definition_target(check: &Walking<'_>, name: &str) -> luminus_checker_state::attributes::Target {
    let after = check.state.statement_index() as usize + 1;
    let statements = check.state.statements();
    statements[after.min(statements.len())..]
        .iter()
        .find_map(|statement| match statement.statement(statement.root()) {
            StatementForm::Definition {
                name: defined,
                value,
                ..
            } if statement.text(defined) == name => Some(
                luminus_checker_state::attributes::Target::definition(*statement, value),
            ),
            StatementForm::Definition { .. }
            | StatementForm::Declaration { .. }
            | StatementForm::External { .. }
            | StatementForm::Binding { .. }
            | StatementForm::Write { .. }
            | StatementForm::Expression(_)
            | StatementForm::Error => None,
        })
        .unwrap_or(luminus_checker_state::attributes::Target::Definition {
            function: false,
            type_: false,
        })
}

/// What a declaration is by its type, for the place of its attributes.
fn declared_kind(check: &mut Walking<'_>, type_: Value) -> Stopping<luminus_rules::Declared> {
    Ok(check.declared_class(type_, false, None)?)
}
