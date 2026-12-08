//! What a statement and a block owe where they end, and the admission of
//! a block from the check that wrote it.
//!
//! The rules log what each body does as they type it: what it runs
//! (`log.rs`, the reasons), what it mentions of its own cycle
//! (`termination.rs`) and where it holds what may not end (`holds.rs`).
//! A statement ends in one function (`statement_ends`, or
//! `statement_fails`): the body of each definition it wrote is written,
//! the count of uses of what it walked is settled, and its logs are kept
//! under the member whose body the rules began first in it (`typing`),
//! which the rules know and nobody names. A body written again (a cycle
//! walked again with a fuel) replaces what the first walk logged of its
//! definition. Whoever writes the block searches with those logs and
//! states what it found: whether each definition is an action, the lists
//! its calls go down by, the places it holds.
//!
//! A block ends in one function, `block_ends`, which takes the check and
//! runs every judgment the block owes where it ends: each comparison
//! the walk went on past while it was blocked, asked once more
//! (`owed.rs`), what the count refused of a statement that stood, which
//! the statement's end kept and its driver says, what the classes
//! owed of a `type` that lacked constructors, the class and the
//! proposition of each `type` not final when it was written, positivity
//! and what a field holds of its thread, the copies the block demands,
//! and each statement the block makes of its definitions against the
//! logs. It gives back a `Judged`: the check, which no rule writes to
//! any more, and what each judgment refused, for whoever writes the
//! block to read (`Reads`) and say. A `Judged` is then admitted, and only
//! so is it frozen, so what was judged is what is admitted: a block where
//! something stands refused, where a statement failed, or that its
//! writer said an error about (`ErrorsSaid`), is frozen and not
//! admitted; one that stands is frozen and admitted with the levels its
//! check kept, once each lemma it holds is found to state a rule
//! (`admitted.rs`). This is the one way an `Admitted` is made of a block
//! in work; a `type` set apart in a block of its own is admitted the same
//! way, at once (`shape_apart`).
//!
//! Time: O(the logs kept) for a statement beside the replay of its
//! count; for a definition that holds places, the product of those logged
//! and those stated (`stated_holds`); for the leans, each with the
//! statements reserved it reaches (`leaned_actions`); and what each
//! judgment costs, once for the block. Space: the logs of the block.

use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::EquationForRules;
use luminus_rules_conversion::rules_only::JudgmentForRules;
use luminus_rules_typing::layer::HoldsTyping;
use luminus_rules_typing::layer::HoldsTypingKept;
use luminus_rules_typing::rules_only::DeclarationsForRules;
use luminus_rules_typing::rules_only::HoldsForRules;
use luminus_rules_typing::rules_only::LayerReadsForRules;
use luminus_rules_typing::rules_only::OpenEntriesForRules;
use luminus_rules_typing::rules_only::OwedForRules;
use luminus_rules_typing::rules_only::PropositionForRules;
use luminus_rules_typing::rules_only::RecursionForRules;
use luminus_rules_typing::rules_only::TypedPartsForRules;
use luminus_rules_typing::rules_only::VerdictForRules;
use luminus_rules_typing::rules_only::WholeMarkForRules;
use luminus_rules_use_count::layer::{HoldsCountKept, HoldsCounting, ReadsCountKept};
use luminus_rules_use_count::rules_only::EntriesForRules;
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_rules_use_count::rules_only::LogReadsForRules;
use luminus_rules_use_count::rules_only::ReplayForRules;
use std::sync::Arc;

use luminus_structures::Set;
use luminus_terms::{Block, Class, Declaration, Holds, Member, Read, Site, Term, Unknown};

use crate::admission::admitted::{Admissions, Refused, Shown};
use crate::admission::check::Check;
use crate::copies::{CopiesWalked, Cycles};
use crate::value::{Environment, Region, Value};
use luminus_rules_block_in_work::builder::{NotFrozen, Writer};
use luminus_rules_block_in_work::entries::Made;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::{FaultKind, Refusal, Wrong};
use luminus_rules_block_in_work::stated::StatedRow;
use luminus_rules_conversion::class::TypeClass;
use luminus_rules_typing::declarations::Defined;
use luminus_rules_typing::holds::HoldsQuestion;
use luminus_rules_typing::kernel::types::Fields;
use luminus_rules_typing::owed::Unmet;
use luminus_rules_typing::quote::{Escape, Target};
use luminus_rules_typing::termination::recursion::CycleMention;
use luminus_rules_use_count::action::Reason;
use luminus_rules_use_count::faults::Fault;

/// What the statements that ended logged, kept until the block ends.
#[derive(Default)]
pub(in crate::admission) struct Ended {
    reasons: Vec<(Member, Reason)>,
    not_ending: Vec<(Member, Holds)>,
    mentions: Vec<CycleMention>,
    /// Every row the rules asked in the block (`take_rows_asked`).
    // tidy(table): no answer: every row the rules asked in the block, kept until the block ends
    pub(in crate::admission) rows_asked: Set<StatedRow>,
    /// How many members the block had when the last statement ended.
    members_before: usize,
    /// The first refusal of the count of a statement that stood: a
    /// fault that is no warning, or why its count could not be said.
    counted: Option<Wrong>,
    /// Whether a statement of the block failed (`statement_fails`).
    statement_failed: bool,
    /// Whether the check lent its note of the errors said
    /// (`Check::errors_said`).
    pub(in crate::admission) errors_lent: bool,
}

/// The errors whoever writes a block said of it, noted as each is said:
/// the check lends it once (`Check::errors_said`), the driver notes each
/// error through the one door it says them by, and takes back with an
/// attempt it gives up those the attempt said, and `Judged::admit` takes
/// it back and refuses a block where one was said. Only the check makes
/// one, and the admission takes only its own, so no driver hands in
/// another; it has no method that lowers it but going back to a mark.
#[must_use]
pub struct ErrorsSaid {
    check: luminus_rules_block_in_work::kept::Identity,
    errors: u32,
}

/// How many errors were said where an attempt began
/// (`ErrorsSaid::mark`): moved into the one `back` an attempt given up
/// makes, or dropped by one kept.
#[derive(Debug)]
#[must_use]
pub struct ErrorsSaidMark(u32);

impl ErrorsSaid {
    /// The note of a check, of no error yet.
    pub(in crate::admission) fn of(check: luminus_rules_block_in_work::kept::Identity) -> Self {
        Self { check, errors: 0 }
    }

    /// An error was said of the block. O(1).
    pub fn note(&mut self) {
        self.errors = self.errors.saturating_add(1);
    }

    /// How many were said, to come back to (`back`). O(1).
    pub fn mark(&self) -> ErrorsSaidMark {
        ErrorsSaidMark(self.errors)
    }

    /// Takes back the errors said since `mark`, which an attempt given
    /// up took back. It never raises the count. O(1).
    pub fn back(&mut self, mark: ErrorsSaidMark) {
        self.errors = self.errors.min(mark.0);
    }
}

/// What a statement that stood logged, for whoever searches with it.
pub struct StatementEnded {
    /// What the classes and the count of uses refuse of what the
    /// statement walked, in the order of the log, for whoever writes the
    /// block to say. The check keeps the first that refuses, and the
    /// block where it ends is not admitted (`BlockEnd::refused`).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a type no typed term has.
    pub faults: Result<Vec<Fault>, Wrong>,
    /// Each reason for a member to be an action.
    pub reasons: Vec<(Member, Reason)>,
    /// Each place a body held what may not end, with its definition.
    pub not_ending: Vec<(Member, Holds)>,
    /// What the bodies held of definitions whose places were not stated
    /// yet.
    pub asked: Vec<HoldsQuestion>,
    /// The mentions of definitions whose cycle was not whole.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub mentions: Result<Vec<CycleMention>, Wrong>,
}

/// What the body of a member that ended inside its statement logged of
/// its cycle (`Check::member_ends`), for whoever closes the cycles.
pub struct MemberEnded {
    /// The member that ended.
    pub member: Member,
    /// Each place the body held what may not end.
    pub not_ending: Vec<(Member, Holds)>,
    /// What the body held of definitions whose places were not stated
    /// yet.
    pub asked: Vec<HoldsQuestion>,
    /// The mentions the body made of definitions whose cycle was not
    /// whole.
    pub mentions: Vec<CycleMention>,
}

/// A member written inside the value of its statement that does not end
/// where it was asked (`Check::member_ends`): its body, kept by its
/// driver and asked again at the end of each statement of a block
/// around it, and given with the bodies of the statement where it ends
/// (`into_defined`). It holds the open entry its type or its body was
/// found to read, where that held it: until that entry is found, asking
/// again answers the same, and is answered at once.
#[must_use]
pub struct MemberOwed {
    defined: Defined,
    reads: Option<Unknown>,
}

impl MemberOwed {
    /// The member owed its end.
    fn member(&self) -> Member {
        self.defined.member()
    }

    /// Its body, given where the statement ends (`Check::statement_ends`).
    pub fn into_defined(self) -> Defined {
        self.defined
    }
}

/// What asking whether a member written inside its statement ends
/// answered (`Check::member_ends`).
pub enum MemberEnd {
    Ended(MemberEnded),
    Owed(MemberOwed),
}

/// What the judgments a block owes where it ends answered
/// (`Check::block_ends`), for whoever writes the block to say.
#[derive(Clone)]
pub struct BlockEnd {
    /// What the classes owed of a `type` that lacked constructors refuse.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub owed: Result<Vec<Fault>, Wrong>,
    /// Each `type` whose stated class or proposition does not hold.
    pub formers: Vec<(Member, Refusal)>,
    /// The constructor and the field where a `type` of the block is not
    /// strictly positive, none for its result.
    ///
    /// # Errors
    ///
    /// The unknown a field waits on, and the bound of the check.
    pub positive: Result<Option<(Member, Option<u32>)>, Refusal>,
    /// The constructor and the field that holds a value of its thread.
    ///
    /// # Errors
    ///
    /// As `positive`.
    pub of_its_thread: Result<Option<(Member, u32)>, Refusal>,
    /// The copies the block demands, walked; none where an instance
    /// binder grows around a cycle, which `stated` refuses.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub copies: Result<CopiesWalked, Wrong>,
    /// What the block states of its definitions, held against what
    /// their statements logged.
    ///
    /// # Errors
    ///
    /// The first statement that does not stand, with its member.
    stated: Result<(), Refused>,
    /// The comparisons the walk went on past while they were blocked,
    /// each asked once more (`owed.rs`).
    ///
    /// # Errors
    ///
    /// The first that is not equal.
    pub comparisons: Result<(), Unmet>,
    /// The first unknown that stood for a part whose walk never gave it
    /// (`holds.rs`, `walk_not_given`): what the part holds was taken as
    /// pending, and stands nowhere.
    walk_not_given: Option<Unknown>,
    /// The first refusal of the count of a statement that stood
    /// (`StatementEnded::faults`): whoever writes the block said it where
    /// the statement ended, and the block does not stand on its word.
    counted: Option<Wrong>,
    /// The first refusal of a declaration's class or of a `type`'s
    /// stated class and proposition, which the rules answered the driver
    /// where it was asked (`Check::declared_class`, `Formed::judged`),
    /// with the former where it is one: the block does not stand on what
    /// the driver did with it.
    declared: Option<(Option<Member>, Wrong)>,
    /// Each spot where what stands leaned on a member not decided yet, or
    /// on a statement reserved in front, that the block states an action:
    /// a call that gives a new value where nothing runs, in the order the
    /// rules noted them (`Check::lean`).
    pub leaned: Vec<Spot>,
}

/// A block whose check ended (`Check::block_ends`): the check, and what
/// the judgments the block owes where it ends answered. No rule writes
/// to the check any more: whoever writes the block reads it to say what
/// was refused (`Reads`), and admits it or gives it up, each of which
/// takes it whole. A read may write, as a value written for a message or
/// an answer kept: what stood where the judgments ended is kept
/// (`stood`), and taken back to before the block is frozen. So what was
/// judged is what is admitted.
pub struct Judged<'s> {
    check: Check<'s>,
    end: BlockEnd,
    stood: luminus_rules_typing::layer::Stood<'s>,
}

impl BlockEnd {
    /// What the judgments refused first, where one did. A fault that is
    /// a warning refuses nothing.
    #[must_use]
    pub fn refused(&self) -> Option<Refused> {
        let refused = |member, reason| Some(Refused { member, reason });
        let wrong = |refusal: &Refusal| refusal.where_nothing_waits();
        match &self.owed {
            Err(wrong) => return refused(None, *wrong),
            Ok(faults) => {
                if let Some(fault) = faults.iter().find(|fault| !fault.kind.is_warning()) {
                    return refused(None, Wrong::Fault(fault.kind));
                }
            }
        }
        if let Some(wrong) = self.counted {
            return refused(None, wrong);
        }
        if let Some((member, wrong)) = self.declared {
            return refused(member, wrong);
        }
        if !self.leaned.is_empty() {
            return refused(None, Wrong::Fault(FaultKind::NoTermWhereNothingRuns));
        }
        if let Err(unmet) = &self.comparisons {
            return refused(None, unmet.reason);
        }
        if self.walk_not_given.is_some() {
            return refused(None, Wrong::LeftOpen);
        }
        if let Some((former, refusal)) = self.formers.first() {
            return refused(Some(*former), wrong(refusal));
        }
        match &self.positive {
            Err(refusal) => return refused(None, wrong(refusal)),
            Ok(Some((constructor, _))) => return refused(Some(*constructor), Wrong::Positivity),
            Ok(None) => {}
        }
        match &self.of_its_thread {
            Err(refusal) => return refused(None, wrong(refusal)),
            Ok(Some((constructor, _))) => {
                return refused(Some(*constructor), Wrong::OfItsThreadStored);
            }
            Ok(None) => {}
        }
        match &self.copies {
            Err(wrong) => return refused(None, *wrong),
            Ok(walked) => {
                if let Some((fails, member, _)) = walked.stopped.first() {
                    return refused(*member, Wrong::CopyFails(fails.stopped()));
                }
            }
        }
        self.stated.err()
    }
}

/// A block frozen where its check ended: its members numbered anew, the
/// site each site it was written with has, which of the groups given
/// were set apart, and the block, admitted where it stood.
pub struct Frozen {
    /// The member each member of the block in work is, none where it was
    /// set apart.
    pub members: Vec<Option<Member>>,
    pub sites: Vec<Option<Site>>,
    /// Which of the groups given were set apart, by their place there,
    /// in the order set apart.
    pub set_apart: Vec<usize>,
    /// The block, and whether it was admitted.
    pub shown: Shown,
}

impl<'s> Check<'s> {
    /// The statement in work ended, and stood: `bodies` holds the body
    /// of each definition it wrote, each as a rule took it at the type of
    /// its member (`Defined`), of a member it reserved or of the member
    /// whose body the rules began first in it. Each body is written: the body of a member declared ahead, or
    /// the new body of a definition, whose logs from before are dropped.
    /// The count of uses of what the statement walked is settled, and
    /// what it logged is kept for the end of the block, under the member
    /// the rules began first. Each member it declared that gives a proof
    /// at any arguments is stated so. A call bound nowhere that leans on
    /// a member not decided yet is owed where the driver stands, and the
    /// end of the block refuses it where that member is an action
    /// (`take_leans`).
    ///
    /// # Errors
    ///
    /// `Malformed` where a body is of a member the statement did not
    /// reserve or declare ahead, `LeftOpen` where a bracket is open
    /// (`ends_outside_brackets`), an attempt among them, or a sequence that
    /// holds a call did not end, and `NewValueInsideExpression` where a
    /// call that gives a new value is bound nowhere; nothing of the
    /// statement is ended then.
    pub fn statement_ends(&mut self, bodies: &[Defined]) -> Result<StatementEnded, Wrong> {
        self.ends_outside_brackets()?;
        // What a sequence holds is given where it ends: one that holds a
        // call and did not end leaves it nowhere.
        let (holding, new_values) = self.count_kept().holding_and_new();
        if holding {
            return Err(Wrong::LeftOpen);
        }
        // A call that gives a new value has a name where the statement
        // ends: nothing bound it in front, and nothing runs around it.
        if new_values {
            return Err(Wrong::NewValueInsideExpression);
        }
        // A call that leans on a member not decided yet, bound nowhere,
        // is owed where the statement stands: the end of the block
        // refuses it where that member is an action.
        let spot = self.work.driver_spot();
        self.count_kept_mut().statement_leans(spot);
        // A `type` it declared ends whole and judged.
        if !self.machine.former_whole_all() || self.typing_kept().judging().is_some() {
            return Err(Wrong::malformed());
        }
        let typing = self.typing_kept().first_body();
        let before = self.ended.members_before;
        let mut rewritten = Vec::new();
        for defined in bodies {
            let member = defined.member();
            let own = Some(member) == typing || member.index() >= before;
            match self.writer.declaration(member) {
                Some(Declaration::Declared { .. }) if own => {}
                Some(Declaration::Definition { .. }) if own => rewritten.push(member),
                _ => return Err(Wrong::malformed()),
            }
        }
        for defined in bodies {
            self.typing()
                .write_defined(defined.member(), defined.body());
        }
        let faults = self.counting().settle();
        // What the count refuses is the block's to refuse, whatever its
        // driver says of it.
        let counted = match &faults {
            Ok(faults) => faults
                .iter()
                .find(|fault| !fault.kind.is_warning())
                .map(|fault| Wrong::Fault(fault.kind)),
            Err(wrong) => Some(*wrong),
        };
        self.ended.counted = self.ended.counted.or(counted);
        self.count_kept_mut().discard_count();
        // A body written again stands for its definition alone.
        let ended = &mut self.ended;
        ended.reasons.retain(|(of, _)| !rewritten.contains(of));
        ended.not_ending.retain(|(of, _)| !rewritten.contains(of));
        ended
            .mentions
            .retain(|mention| !rewritten.contains(&mention.caller));
        let reasons: Vec<(Member, Reason)> = self
            .count_kept_mut()
            .take_reasons()
            .into_iter()
            .filter_map(|(of, reason)| Some((of.or(typing)?, reason)))
            .collect();
        let not_ending = self.typing().take_not_ending();
        let asked = self.typing().take_asked();
        let mentions = self.typing().take_mentions();
        self.ended.reasons.extend_from_slice(&reasons);
        self.ended.not_ending.extend_from_slice(&not_ending);
        if let Ok(mentions) = &mentions {
            self.ended.mentions.extend_from_slice(mentions);
        }
        self.statement_closes();
        Ok(StatementEnded {
            faults,
            reasons,
            not_ending,
            asked,
            mentions,
        })
    }

    /// A member the statement in work wrote as a definition of its own
    /// inside the value of another, a function a block binds by name or
    /// one given as a field at the top level, ends before the statement
    /// (`language/values.md`, What is chosen at compile time): its body is
    /// written, and what it logged of its cycle is taken, so its driver
    /// closes its cycle there and it unfolds from the next statement of
    /// its block on (`language/syntax.md`, When a definition unfolds).
    ///
    /// It ends where nothing can take it back but the failure of a part
    /// that refuses the block, which takes the member back with it: every
    /// attempt open walks a part whose failure is said, and the member
    /// was reserved inside the innermost (`Kind::Part`). A
    /// statement of a block that is a part of another statement ends
    /// inside the attempts of that statement's parts, and such a member
    /// ends there as at the top. What it logged was logged after every
    /// mark open, so taking it changes nothing a mark comes back to. It
    /// ends where its type and its body, the arguments of its calls among
    /// them, reach no open entry, so nothing it read can change: every
    /// entry being found says so at once. Elsewhere it is owed
    /// (`MemberOwed`), with the open entry it reads, and asked again
    /// (`member_ends_owed`); its body is written with those of the
    /// statement where it ends. O(the nodes of its type and its body,
    /// where an entry is open, and what its body logged).
    ///
    /// # Errors
    ///
    /// `Malformed` where the member is not one the statement reserved and
    /// declared with no body, and at the bound of the check.
    pub fn member_ends(&mut self, defined: Defined) -> Result<MemberEnd, Wrong> {
        self.member_ends_owed(MemberOwed {
            defined,
            reads: None,
        })
    }

    /// A member owed its end asked again (`member_ends`): where the open
    /// entry it was found to read is still open, it is owed as it was,
    /// at once. O(1) then; else as `member_ends`.
    ///
    /// # Errors
    ///
    /// As `member_ends`.
    pub fn member_ends_owed(&mut self, owed: MemberOwed) -> Result<MemberEnd, Wrong> {
        let member = owed.member();
        let Some(type_) = self
            .writer
            .declaration(member)
            .and_then(Declaration::declared)
        else {
            return Err(Wrong::malformed());
        };
        if member.index() < self.ended.members_before {
            return Err(Wrong::malformed());
        }
        if self.work.may_take_back(member) {
            return Ok(MemberEnd::Owed(MemberOwed {
                reads: None,
                ..owed
            }));
        }
        if !self.counting().all_found() {
            let builder = &self.writer.builder;
            if owed.reads.is_some_and(|entry| builder.is_unsolved(entry)) {
                return Ok(MemberEnd::Owed(owed));
            }
            let reads = builder
                .unsolved_reached(type_)
                .or_else(|| builder.unsolved_reached(owed.defined.body().term()));
            if reads.is_some() {
                return Ok(MemberEnd::Owed(MemberOwed { reads, ..owed }));
            }
        }
        let defined = owed.defined;
        self.typing().write_defined(member, defined.body());
        let logged = self.typing().take_logged_of(member)?;
        self.ended.not_ending.extend_from_slice(&logged.not_ending);
        self.ended.mentions.extend_from_slice(&logged.mentions);
        Ok(MemberEnd::Ended(MemberEnded {
            member,
            not_ending: logged.not_ending,
            asked: logged.asked,
            mentions: logged.mentions,
        }))
    }

    /// The statement in work failed: what it logged is dropped with it,
    /// and each member it reserved is one a statement that failed left
    /// (`Writer::fail`), so the block does not stand: one with no type,
    /// or declared in it ahead, is of the tuple type of no field, which
    /// is closed, so nothing mentions it; a `type` or an `external` it
    /// declared stays as it was declared. The answer is the faults its
    /// walk logged where it stood, a call that is no term where nothing
    /// runs and an obligation judged at once, which no replay judges
    /// now: whoever writes the block says them, before what rests on them
    /// (`language/errors.md`, What a run reports).
    ///
    /// # Errors
    ///
    /// `LeftOpen` where a bracket is open (`ends_outside_brackets`), and
    /// nothing of the statement is ended.
    pub fn statement_fails(&mut self) -> Result<Vec<Fault>, Wrong> {
        self.ends_outside_brackets()?;
        // A `type` it left lacking constructors stays so.
        self.state_mut().forming(None);
        self.typing_kept_mut().judging_ended();
        let logged = self.count_kept_mut().take_logged();
        self.count_kept_mut().discard_count();
        self.count_kept_mut().take_reasons();
        self.typing().take_not_ending();
        self.typing().take_asked();
        let _ = self.typing().take_mentions();
        let left: Vec<Member> = self
            .writer
            .members()
            .skip(self.ended.members_before)
            .collect();
        for member in left {
            match self.work_mut().fail(member, true) {
                // A member its driver failed itself is left as that
                // answered (`Check::failed`), which the driver read where
                // it binds the member's name; one it did not fail is bound
                // by no name, so what it is left as is read by none.
                luminus_rules_block_in_work::builder::FailedMember::KeepsItsType
                | luminus_rules_block_in_work::builder::FailedMember::HasNoType => {}
            }
        }
        self.ended.statement_failed = true;
        self.statement_closes();
        Ok(logged)
    }

    /// Whether a statement may end here: outside every bracket of a
    /// driver (`log.rs`, `Driver`). A bracket is one function of the
    /// rules, which the driver cannot leave open; but its code is given
    /// the check whole, and can end a statement inside it, and an attempt
    /// given up can open again one closed since, where a checkpoint made
    /// inside the bracket is taken back outside it. A statement ended
    /// then would place its events while a record is still being
    /// written. O(1).
    ///
    /// # Errors
    ///
    /// `LeftOpen`.
    fn ends_outside_brackets(&self) -> Result<(), Wrong> {
        match self.count_kept().bracket_open() {
            true => Err(Wrong::LeftOpen),
            false => Ok(()),
        }
    }

    /// What every statement owes where it ends, stood or failed: each
    /// member it declared whose type has a proposition for its result is
    /// stated to give a proof at any arguments, and each declared member
    /// whose result names no value at any arguments is stated so
    /// (`luminus_rules_conversion`, `equation.rs`), which the rules read.
    fn statement_closes(&mut self) {
        let members: Vec<Member> = self
            .writer
            .members()
            .skip(self.ended.members_before)
            .collect();
        for &member in &members {
            let Some(declaration) = self.writer.declaration(member) else {
                continue;
            };
            let Ok(type_) = self.evaluate(declaration.type_(), Environment::EMPTY) else {
                continue;
            };
            if matches!(self.class_of(type_), Ok(class) if class.proposition) {
                self.work_mut().state_gives_proof(member, true);
            }
            if declaration.external().is_some()
                && matches!(self.converting().names_no_value(type_), Ok(true))
            {
                self.work_mut().state_names_no_value(member);
            }
        }
        self.ended.members_before += members.len();
        self.typing_kept_mut().take_first_body();
        self.count_kept_mut().declares(false);
    }

    /// Ends the check: runs every judgment the block in work owes where
    /// it ends (the top of this module), once the driver has stated what
    /// it searched for. The answer holds what each refused, beside the
    /// check, which it reads and nobody writes.
    pub fn block_ends(mut self) -> Judged<'s> {
        let comparisons = self.typing().owed_at_end();
        let walk_not_given = self.typing().walk_not_given();
        let owed = self.counting().settle_owed();
        let mut formers = Vec::new();
        for former in self.typing_kept_mut().take_formers_owed() {
            let asked = self
                .typing()
                .stated_class_fits(former)
                .and_then(|()| self.typing().proposition_holds(former));
            if let Err(refusal) = asked {
                formers.push((former, refusal));
            }
        }
        let own: Vec<Member> = self
            .writer
            .members()
            .filter(|&member| {
                self.writer
                    .declaration(member)
                    .and_then(Declaration::former)
                    .is_some()
            })
            .collect();
        let positive = self.positive(&own);
        let of_its_thread = match positive {
            Ok(None) => self.converting().stored_of_its_thread(&own),
            _ => Ok(None),
        };
        let ended = std::mem::take(&mut self.ended);
        let grows = instances_grow(&ended.mentions);
        let copies = match grows {
            true => {
                self.count_kept_mut().take_demanded();
                self.count_kept_mut().take_main();
                Ok(CopiesWalked {
                    stopped: Vec::new(),
                    crossed: Vec::new(),
                    written: None,
                })
            }
            false => self.copies_demanded(),
        };
        let stated = self.block_stated(&ended, grows);
        let leaned = self.leaned_actions();
        self.ended.rows_asked = ended.rows_asked;
        let declared = self.typing_kept_mut().take_declaration_refused();
        let stood = self.typing().mark_whole();
        Judged {
            stood,
            check: self,
            end: BlockEnd {
                owed,
                formers,
                positive,
                of_its_thread,
                copies,
                stated,
                comparisons,
                walk_not_given,
                counted: ended.counted,
                declared,
                leaned,
            },
        }
    }
}

impl<'s> Judged<'s> {
    /// What the judgments answered.
    #[must_use]
    pub fn end(&self) -> &BlockEnd {
        &self.end
    }

    /// The copies a build wrote, from `main`, taken whole by whoever
    /// hands them on: none where the block holds no `main` of a build, or
    /// they were taken.
    pub fn take_written(&mut self) -> Option<luminus_copies::Copies> {
        let written = self.end.copies.as_mut().ok()?.written.take()?;
        std::sync::Arc::into_inner(written)
    }

    /// Admits the block, frozen with the groups of `apart` set apart
    /// (`Check::freeze`), with the levels the check kept, where every
    /// judgment stood, no error was said of it (`said`, the check's own
    /// note), the check kept levels and each lemma states a rule
    /// (`Admissions::admit_block`, with `lemmas`); it is frozen and
    /// refused otherwise, with what it left open given up. Gives back the
    /// region, for the next check.
    ///
    /// # Errors
    ///
    /// What `freeze` refuses.
    pub fn admit(
        self,
        admissions: &mut Admissions,
        apart: &[(Vec<Member>, Arc<Block>)],
        said: ErrorsSaid,
        lemmas: &crate::admission::admitted::Lemmas<'_>,
    ) -> (Result<Frozen, NotFrozen>, Region) {
        let Self {
            mut check,
            end,
            stood,
        } = self;
        check
            .typing()
            .back_to(stood, luminus_rules_typing::layer::Levels::Back);
        let refused = |reason| {
            Some(Refused {
                member: None,
                reason,
            })
        };
        // A check left inside a bracket, or put in the place of another
        // inside one, did not end its statements. A note of another
        // check is no word of this one.
        let refused = match check.count_kept().bracket_open() {
            true => refused(Wrong::LeftOpen),
            false if said.check != check.work.identity() => refused(Wrong::Misplaced),
            false if said.errors > 0 => refused(Wrong::Failed),
            false => end.refused(),
        };
        let levels = check.conversion.take_levels();
        check.take_rows_asked();
        let asked: Vec<StatedRow> = check.ended.rows_asked.iter().copied().collect();
        let rows = *check.work.rows_stated();
        if refused.is_some() || levels.is_none() {
            check.give_up_open();
        }
        let (frozen, region) = check.freeze(apart);
        let frozen = frozen.map(|(frozen, set_apart)| {
            let shown = match (refused, levels) {
                (None, Some(levels)) => {
                    let sites = (frozen.sites.as_slice(), &frozen.reached);
                    admissions.admit_block(frozen.block, (rows, &asked), levels, sites, lemmas)
                }
                (refused, _) => Shown {
                    block: Arc::new(frozen.block),
                    admitted: Err(refused.unwrap_or(Refused {
                        member: None,
                        reason: Wrong::Failed,
                    })),
                    blamed: None,
                    rules: Vec::new(),
                    no_rule: None,
                },
            };
            Frozen {
                members: frozen.members,
                sites: frozen.sites,
                set_apart,
                shown,
            }
        });
        (frozen, region)
    }
}

impl<'s> Check<'s> {
    /// Sets a group of members of the block in work apart in a block of
    /// its own, the block of a shape (`Admissions::admit_shape`): a
    /// `type` that nothing binds, with its constructors, which has its
    /// last one and mentions no other member of the block. The block of
    /// the shape the run holds already, where one does; otherwise the
    /// group is judged as a block owes where it ends, its former's class,
    /// proposition, positivity and what a field holds of its thread, and
    /// admitted with the levels the check kept so far. From here on the
    /// check reads the sort of the `type` as that block states it
    /// (`close_sorts`). `before` holds the groups set apart before, each
    /// with its block. The shape holds the names of the constructors,
    /// which each declaration states (`Forming::declare_constructor`), so
    /// two `type`s that differ by them are two blocks. Gives the block
    /// shown, with the site each site of the block in work has there;
    /// none where the group mentions another member of the block.
    pub fn shape_apart(
        &mut self,
        group: &[Member],
        before: &[(&[Member], &Arc<Block>)],
        admissions: &mut Admissions,
    ) -> Option<(Shown, Vec<Option<Site>>)> {
        let (block, sites, reached) = self.writer.freeze_group(group, before).ok()?;
        let former = *group.first()?;
        let shown = match admissions.held_shape(&block) {
            Some(held) => held,
            None => {
                let judged = self.shape_judged(former);
                match (judged, self.conversion.levels_set_apart()) {
                    (Ok(()), Some(levels)) => {
                        admissions.admit_shape(block, levels, (&sites, &reached))
                    }
                    (judged, _) => Shown {
                        block: Arc::new(block),
                        admitted: Err(Refused {
                            member: Some(former),
                            reason: judged.err().unwrap_or(Wrong::Failed),
                        }),
                        blamed: None,
                        rules: Vec::new(),
                        no_rule: None,
                    },
                }
            }
        };
        self.conversion.close_sorts(&sites);
        Some((shown, sites))
    }

    /// What the block of a shape owes of its former, asked once it has
    /// its last constructor.
    fn shape_judged(&mut self, former: Member) -> Result<(), Wrong> {
        let wrong = Refusal::where_nothing_waits;
        self.typing()
            .stated_class_fits(former)
            .and_then(|()| self.typing().proposition_holds(former))
            .map_err(wrong)?;
        if self.positive(&[former]).map_err(wrong)?.is_some() {
            return Err(Wrong::Positivity);
        }
        if self
            .converting()
            .stored_of_its_thread(&[former])
            .map_err(wrong)?
            .is_some()
        {
            return Err(Wrong::OfItsThreadStored);
        }
        Ok(())
    }

    /// Holds what the block in work states of each definition against
    /// what its statements logged: how it ends, what it holds that may
    /// not end, whether it is an action, and that no instance binder
    /// grows around a cycle (`grows`); and that no statement that failed
    /// left a member.
    fn block_stated(&mut self, ended: &Ended, grows: bool) -> Result<(), Refused> {
        // A statement that failed left nothing that stands.
        if ended.statement_failed {
            return Err(Refused {
                member: None,
                reason: Wrong::Failed,
            });
        }
        // A cycle that grows an instance binder is refused before what
        // its members state: how it would end is not asked of it.
        if grows {
            let growing = instances_growing(&ended.mentions).first().copied();
            return Err(Refused {
                member: growing.map(|(member, _)| member),
                reason: Wrong::InstanceGrows(growing.map_or(Spot::default(), |(_, at)| at)),
            });
        }
        let members: Vec<Member> = self.writer.members().collect();
        let refused = |member| {
            move |reason| Refused {
                member: Some(member),
                reason,
            }
        };
        for member in members {
            if self.writer.failed().contains(&member) {
                return Err(refused(member)(Wrong::Failed));
            }
            let Some((type_, _)) = self
                .writer
                .declaration(member)
                .and_then(Declaration::definition)
            else {
                continue;
            };
            self.stated_termination(member, &ended.mentions)
                .map_err(refused(member))?;
            self.typing()
                .stated_holds(member, &ended.not_ending)
                .map_err(refused(member))?;
            let mut reasons: Vec<Reason> = ended
                .reasons
                .iter()
                .filter(|(of, _)| *of == member)
                .map(|(_, reason)| *reason)
                .collect();
            // Its type is a reason of its own, read off the type it
            // declares.
            let by_type = self
                .evaluate(type_, Environment::EMPTY)
                .map_err(Refusal::from)
                .and_then(|type_| self.typing().acts_by_type(type_))
                .map_err(Refusal::where_nothing_waits)
                .map_err(refused(member))?;
            if by_type {
                reasons.push(Reason::Own);
            }
            self.typing()
                .stated_action(member, &reasons)
                .map_err(refused(member))?;
        }
        Ok(())
    }
}

impl Check<'_> {
    /// Each spot noted where what stands leaned on what was not decided
    /// yet (`Check::lean`), judged by what the block states now of each
    /// member: those where the call it leaned on gives a new value. What
    /// the block leaves undecided, a member it states nothing of or a
    /// statement reserved whose part gave no verdict, refuses nothing
    /// here. O(the leans, and what each reaches through statements
    /// reserved).
    fn leaned_actions(&mut self) -> Vec<Spot> {
        let leans = self.count_kept_mut().take_leans();
        leans
            .into_iter()
            .filter(|&(leaned, _)| {
                self.entries.leaned_decided(leaned, |member| {
                    self.writer.acts(member).map(luminus_terms::Acts::is_action)
                }) == Some(true)
            })
            .map(|(_, spot)| spot)
            .collect()
    }
}

/// The members around whose cycle an instance binder grows, each with
/// where the argument that grows is given, by the mentions logged.
fn instances_growing(mentions: &[CycleMention]) -> Vec<(Member, Spot)> {
    let mut instances = Cycles::default();
    for mention in mentions {
        for handed in &mention.handed {
            instances.hands(
                (mention.caller, handed.from),
                (mention.callee, handed.to),
                handed.grows,
                (mention.caller, mention.place),
            );
        }
    }
    instances.growing()
}

/// Whether an instance binder grows around a cycle, by the mentions
/// logged.
fn instances_grow(mentions: &[CycleMention]) -> bool {
    !instances_growing(mentions).is_empty()
}

/// What whoever writes a block reads of a check to say what the rules
/// refused: names, types and fields, and a value written as a term for a
/// message. Each reads what was written, and states nothing of a member
/// and gives no unknown a value: an evaluation keeps what it computed,
/// and a value written for a message is nodes no member holds. Both a
/// check in work and one that ended (`Judged`) are read so, so one text
/// says what each refused; what a read of a `Judged` wrote is taken back
/// before its block is frozen.
pub trait Reads<'s>: luminus_rules_typing::reads::TypingReads<'s> {
    /// The writer of the block, to read.
    fn writer(&self) -> &Writer<'s>;
    /// The site whose level was refused (`Check::level_blamed`).
    fn level_blamed(&self) -> Option<Site>;
    /// The sites made, each with its spot (`Check::sites_made`).
    fn sites_made(&self) -> &[(Site, Spot)];
    /// Where the driver said it stands (`Check::standing_spot`).
    fn standing_spot(&self) -> Spot;
    /// Whether the walk of the statement in work logged an error where it
    /// stood (`Counting::logged_an_error`).
    fn logged_an_error(&self) -> bool;
    /// The entries made since last asked (`Check::take_made`).
    fn take_made(&mut self) -> Vec<Made>;
    /// A value written as a term for a message (`quote_settled`).
    ///
    /// # Errors
    ///
    /// As `quote_settled`.
    fn quote_settled(&mut self, value: Value, target: Target) -> Result<Term, Escape>;
    /// The class of a type (`Check::class_of`).
    ///
    /// # Errors
    ///
    /// As `Check::class_of`.
    fn class_of(&mut self, type_: Value) -> Result<TypeClass, Refusal>;
    /// The fields of a type (`Check::fields`).
    ///
    /// # Errors
    ///
    /// As `Check::fields`.
    fn fields(&mut self, type_: Value) -> Result<Option<Fields>, Refusal>;
    /// The type of a field (`Check::field_type`).
    ///
    /// # Errors
    ///
    /// As `Check::field_type`.
    fn field_type(
        &mut self,
        value_type: Value,
        whole: Value,
        field: u32,
    ) -> Result<(Option<Class>, Value), Refusal>;
    /// A field of a value (`Check::field_of`).
    ///
    /// # Errors
    ///
    /// As `Check::field_of`.
    fn field_of(&mut self, value: Value, field: u32) -> Result<Value, Wrong>;
    /// Whether the entry of a kind stands at its final kind, which no
    /// later member changes; not at its least so far, which is owed to
    /// the end of the block, and not an entry of a kind not found. O(1).
    fn kind_is_final(&mut self, unknown: Unknown) -> bool;
}

/// Each read of `Reads`, of the check a path reaches.
macro_rules! reads_of {
    ($check:ident => $shared:expr, $unique:expr) => {
        fn writer(&self) -> &Writer<'s> {
            let $check = self;
            Check::writer($shared)
        }
        fn level_blamed(&self) -> Option<Site> {
            let $check = self;
            ($shared).conversion.level_blamed()
        }
        fn sites_made(&self) -> &[(Site, Spot)] {
            let $check = self;
            Check::sites_made($shared)
        }
        fn standing_spot(&self) -> Spot {
            let $check = self;
            luminus_rules_use_count::layer::ReadsCountKept::count_kept($shared).standing_spot()
        }
        fn logged_an_error(&self) -> bool {
            let $check = self;
            luminus_rules_use_count::layer::ReadsCountKept::count_kept($shared).logged_an_error()
        }
        fn take_made(&mut self) -> Vec<Made> {
            let $check = self;
            luminus_rules_block_in_work::layer::HoldsWork::working($unique).take_made()
        }
        fn quote_settled(&mut self, value: Value, target: Target) -> Result<Term, Escape> {
            let $check = self;
            luminus_rules_typing::quote::quote_settled(
                &mut luminus_rules_typing::layer::HoldsTyping::typing($unique),
                value,
                target,
            )
        }
        fn class_of(&mut self, type_: Value) -> Result<TypeClass, Refusal> {
            let $check = self;
            luminus_rules_conversion::layer::HoldsConverting::converting($unique).class_of(type_)
        }
        fn fields(&mut self, type_: Value) -> Result<Option<Fields>, Refusal> {
            let $check = self;
            luminus_rules_typing::layer::HoldsTyping::typing($unique).fields(type_)
        }
        fn field_type(
            &mut self,
            value_type: Value,
            whole: Value,
            field: u32,
        ) -> Result<(Option<Class>, Value), Refusal> {
            let $check = self;
            luminus_rules_use_count::layer::HoldsCounting::counting($unique)
                .field_type(value_type, whole, field)
        }
        fn field_of(&mut self, value: Value, field: u32) -> Result<Value, Wrong> {
            let $check = self;
            luminus_rules_typing::layer::HoldsTyping::typing($unique).field_of(value, field)
        }
        fn kind_is_final(&mut self, unknown: Unknown) -> bool {
            let $check = self;
            let mut converting =
                luminus_rules_conversion::layer::HoldsConverting::converting($unique);
            matches!(
                luminus_rules_conversion::rules_only::KindsForRules::kind_standing(
                    &mut converting,
                    unknown,
                ),
                Some(luminus_values::value::Standing::Final(_))
            )
        }
    };
}

impl<'s> Reads<'s> for Check<'s> {
    reads_of!(check => check, check);
}

/// A check that ended is read as the check it holds.
impl<'s> luminus_rules_block_in_work::layer::ReadsWork<'s> for Judged<'s> {
    fn work(&self) -> &Writer<'s> {
        &self.check.writer
    }
    fn state(&self) -> &crate::evaluate::State<'s> {
        &self.check.machine
    }
    fn entries(&self) -> &luminus_rules_block_in_work::entries::Entries {
        &self.check.entries
    }
    fn work_kept(&self) -> &luminus_rules_block_in_work::kept::WorkKept<'s> {
        &self.check.work
    }
}

impl<'s> luminus_rules_typing::reads::TypingReads<'s> for Judged<'s> {}

impl<'s> Reads<'s> for Judged<'s> {
    reads_of!(judged => &judged.check, &mut judged.check);
}
