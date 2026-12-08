//! A block of a file checked, into a frozen block (`check_block`).
//!
//! `check_block` gives an `CheckedBlock`: the frozen block, the names it gives,
//! the place of each member, its diagnostics and what was not checked.
//! Whether each definition is an action is stated when the block ends,
//! from the reasons the rules found in each body
//! (`luminus_checker_asking`, `actions.rs`), and how each cycle of calls ends as it closes
//! (`luminus_checker_state`, `termination.rs`). The block is
//! written once: the end of the block decides each binding that waited
//! for the answer (`luminus_checker_asking`, `actions.rs`).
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
//! Time: the walk of each statement, once, the freeze of the block, and
//! its admission (`Judged::admit`), which asks each lemma of it whether
//! it states a rule; for that, the place of each block of another
//! module the block reads, one lookup each. Space: the builder and the
//! region of the check, which the next block uses again.

use crate::definitions::statement::{statement, undefined};
use crate::definitions::types::field_place;
use crate::statement_end::members_owed::statement_ends;
use crate::walk::root::Walking;
use luminus_abstract_syntax::Statement;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_report::blame::said;
use luminus_checker_state::checker::{Answered as _, Checker, Stop, node as at_node};
use luminus_checker_state::waited::{Juncture, Waited};
use luminus_diagnostics::{Code, Diagnostic, Message, Value as Named};
use luminus_names::blocks::BlockSource;
use luminus_names::names::{
    CheckedBlock, Constructor, Gives, Names, Place, Program, Standing, Stands,
};
use luminus_rules::HoldsConverting;
use luminus_rules::terms::{Block, FreezeError, Member, Site};
use luminus_rules::{Admissions, Check, Limits, NotFrozen, Refused, Region, RuleRefused, Wrong};
use luminus_structures::{Map, Set};

luminus_structures::parts! {
    /// What the block owes its end, a part of the walk's root: the
    /// definitions that failed and gave no type, and each `type` of the
    /// block with the statement and the place of its name, which the
    /// rules ask again where the block ends where what its class reads
    /// was not final, and whose refusal is said at its name there.
    #[derive(Default)]
    pub(crate) struct BlockOwed, pub(crate) BlockOwedMark {
        not_checked: luminus_checker_state::logs::Appended<luminus_names::names::NotChecked>,
        formers_owed: luminus_checker_state::logs::Appended<(Member, u32, luminus_names::names::At)>,
    }
}

impl BlockOwed {
    /// A definition that failed and gave no type.
    pub(crate) fn not_checked(&mut self, failed: luminus_names::names::NotChecked) {
        self.not_checked.push(failed);
    }

    /// A `type` of the block, with the statement and the place of its name.
    pub(crate) fn former(
        &mut self,
        former: Member,
        statement: u32,
        name: luminus_names::names::At,
    ) {
        self.formers_owed.push((former, statement, name));
    }
}
use std::sync::Arc;

/// Checks one block of a file, given the statements of the file, the
/// names the blocks before it gave and the modules of the run, which
/// hold every module the file reaches. A block that stands is admitted
/// before it is shared, and states what its check kept of its levels. It
/// answers with the region of its check, for the next block.
#[must_use]
// tidy(decides standing_stands_none): the block of no member, whose every statement stood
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
    let ranks = luminus_universe_levels::LeastRanks::new(limits.steps);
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
    let mut check = Walking::new(Checker::new(
        rules_check,
        (statements, first),
        (names, program),
        (admissions, errors_said),
        &luminus_checker_search::table::DECIDED,
    ));
    // The operations of numbers the block stands on, before anything is
    // said.
    crate::operators::called::read_number_operations(&mut check.searching());
    let mut exports = Vec::new();
    for &index in &source.statements {
        check.start_statement(statements[index as usize], index);
        // No reading is open between two top-level statements.
        check.checker.rules.converting().forget_met();
        // Each statement spends within the budgets of the run, and its
        // `budget(n)` raises them from the attribute on.
        let run = check.checker.members.admissions().limits();
        check.checker.rules.within(run);
        let diagnostics = check.checker.said.said().len();
        let declared = check.checker.members.places().len();
        let outcome = statement(&mut check, &mut exports).map_err(Stop::from);
        statement_ends(&mut check, outcome, diagnostics, declared);
        // A definition alone in its cycle with no list is walked again,
        // its function as one that calls itself (`measure.rs`, `again`).
        crate::termination::walked_again::again_owed(&mut check, statements);
    }
    undefined(&mut check.checker);
    // What the checker searches where the block ends, which the rules
    // hold where it ends: how each cycle left open ends, and which
    // definitions are actions.
    luminus_checker_state::termination::block_ends(&mut check.checker);
    luminus_checker_asking::actions::settle(&mut check.asking());
    luminus_checker_state::roles::rows_told(&mut check.checker);
    let (block_check, mut walked) = check.into_parts();
    let mut ended = block_check.with_rules(Check::block_ends);
    // The copies a build wrote, from `main`, which the run hands on.
    let mut written = ended.rules.take_written();
    block_end_said(&mut ended, &mut walked, statements);
    // Where the block said an error, or a definition mentions a name with
    // no type, what the admission refuses was said already: the rules
    // refuse it, and nothing more is said of it.
    let reported =
        !walked.block_owed.not_checked.is_empty()
            || ended.said.said().iter().any(|diagnostic| {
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
    let (judged, mut run) = ended.into_ended();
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
    // A copy of the block is named by the block frozen and its member as
    // numbered anew; a block that does not stand hands on no copy.
    let copies = match (&block, written.as_mut()) {
        (Some((frozen, Some(_))), Some(copies)) if whole => {
            copies.rename_owners(|owner| {
                if owner.block.is_none()
                    && let Some(&Some(member)) = members.get(owner.member.index())
                {
                    owner.block = Some(Arc::clone(frozen));
                    owner.member = member;
                }
            });
            written.map(Arc::new)
        }
        _ => None,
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
        not_checked: walked.block_owed.not_checked.into_vec(),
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
        copies,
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
pub(super) fn admission_refused(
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
        reason @ (Wrong::Malformed(_) | Wrong::Undeclared | Wrong::Misplaced | Wrong::PartDropped | Wrong::LeftOpen | Wrong::ConstantNotClosed | Wrong::Failed | Wrong::Recursion | Wrong::MayNotEnd | Wrong::Position | Wrong::Mismatch | Wrong::Unfitted | Wrong::NotRefuted | Wrong::Unread | Wrong::NotAType | Wrong::NotAFunction | Wrong::ArgumentCount | Wrong::FunctionUnexpected | Wrong::BinderCount | Wrong::Kind | Wrong::Mark | Wrong::KeyOutOfPlace | Wrong::CopyFails(_) | Wrong::NotAnInductive | Wrong::UnnamedInCell | Wrong::BranchCount | Wrong::MissingBranch(_) | Wrong::HypothesisType | Wrong::NeverFits | Wrong::SequenceUnexpected | Wrong::Positivity | Wrong::OfItsThreadStored | Wrong::FieldCount | Wrong::TupleUnexpected | Wrong::NoCell | Wrong::NotAFieldAddress | Wrong::CellType | Wrong::View | Wrong::Cut | Wrong::Mend | Wrong::Tag | Wrong::NotARecord | Wrong::RecordMatched | Wrong::FormerType | Wrong::ConstructorResult | Wrong::ProofNotShown | Wrong::KnownShape | Wrong::JudgedAgainstDefinition | Wrong::HeldThroughUnknown | Wrong::NoNumber | Wrong::DoesNotFit | Wrong::PartNotAboveZero | Wrong::NotForgettable | Wrong::WrongMain | Wrong::ErasedWriteToOuter | Wrong::ListUnexpected | Wrong::NoRule | Wrong::NotStatedAsRead | Wrong::ActionNotStated | Wrong::ActionNotWitnessed | Wrong::NewValueInsideExpression | Wrong::Given(_) | Wrong::Fault(_)) => Diagnostic::new(
            Code::AdmissionRefused,
            place,
            Message::new("the rules do not admit the block where it ends: {reason}")
                .with("reason", Named::Text(format!("{reason:?}"))),
        )
        .found_by("README.md#what-is-trusted"),
    })
}

/// Says what the judgments the block owes where it ends refused
/// (`Check::block_ends`): what the classes owed, the class and the
/// proposition of a `type` at its name, a field not strictly positive
/// (LUS5004) or that holds a value of its thread (LUS4025) where it is
/// written, and the copies the block demands.
// tidy(decides call_is_no_term): a call that leaned on a member the end of the block found an
// action (`BlockEnd::leaned`)
fn block_end_said<'s>(
    check: &mut Checker<'s, luminus_rules::Judged<'s>>,
    walked: &mut crate::walk::root::Walked,
    statements: &'s [Statement<'s>],
) {
    let end = check.rules.end().clone();
    let root = check.here.statement().root();
    luminus_checker_report::usage::said(check, end.owed.clone(), at_node(root));
    for (former, refusal) in &end.formers {
        let written = walked
            .block_owed
            .formers_owed
            .iter()
            .find(|(owed, _, _)| owed == former)
            .map(|&(_, index, name)| (index, name));
        if let Some((index, name)) = written {
            check
                .here
                .stand_in_statement(statements[index as usize], index);
            // What its former waits on was said where it was written.
            if let Err(refused) = refusal.answered_at(Juncture::BlockEnds) {
                said(check, refused, name);
            }
        }
    }
    let stuck = |check: &mut Checker<'s, luminus_rules::Judged<'s>>,
                 refusal: &luminus_rules::Refusal| {
        // What a field waits on was said where it was written.
        if let Err(refused) = refusal.answered_at(Juncture::BlockEnds) {
            let at = check.here.statement().root();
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
            let place = field_place(check, &walked.constructors_written, *constructor, *field);
            check.said.say(Diagnostic::new(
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
            let place = field_place(
                check,
                &walked.constructors_written,
                *constructor,
                Some(*field),
            );
            check.said.say(Diagnostic::new(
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
        check.said.say(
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
        .said
        .said()
        .iter()
        .any(|diagnostic| diagnostic.code.severity() == luminus_diagnostics::Severity::Error);
    if let (Err(unmet), false) = (&end.comparisons, said) {
        let place = Place::of_spot(unmet.spot)
            .unwrap_or_else(|| luminus_checker_state::checker::standing_place(check));
        check
            .here
            .stand_in_statement(statements[place.statement() as usize], place.statement());
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every other refusal is said by `blame`, which names each"
        )]
        match unmet.reason {
            Wrong::Mismatch => {
                let reported = luminus_checker_report::blame::mismatch(
                    check,
                    unmet.found,
                    unmet.expected,
                    place,
                );
                debug_assert!(matches!(reported, Stop::Reported), "a mismatch is said");
            }
            reason => luminus_checker_report::blame::said(check, reason, place),
        }
    }
}
