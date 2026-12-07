//! The deciders of goals (`language/proofs.md`, Decided holes): one
//! interface every decider answers through, the table that chooses a
//! decider by the role of a goal's head, and the one driver that asks it.
//!
//! **A decider** is a function of a goal to an answer (`Decider`): the
//! proof, a failure, not a goal of its own, or the unknown its goal waits
//! on (`Answer`). It solves no unknown, reports no error and keeps no
//! wait: the driver does each of those once, for every decider.
//!
//! **The head.** The goal is read a step at a time (`Check::read_goal_head`,
//! the one reader of a goal's head, which `decide`, the table of
//! instances and the rules' judgments and arithmetic read through): a
//! function type is opened, its binders new variables that are
//! hypotheses of its result; a call of a member, or a former, whose role
//! has a decider in the table is that decider's goal; any other call is
//! opened one step and read again. So `Filled(x)`, `Solid(T)` and
//! `Not(P)` find their decider before they compute to what they stand
//! for. A goal whose head has no decider is the arithmetic's where the
//! rules' reading reads it (`decided.rs`), and otherwise one of one
//! constructor (`one_constructor`). This is the dispatch of Lean's
//! automation by the head constant under reducible unfolding. A goal
//! looked for in scope that no procedure takes is a hypothesis whose type
//! is the goal as it stands (`Goal::hypothesis_of`; syntax.md, A
//! proposition left out), which a decider of a goal form asks first, so
//! a part and a condition of a rule are answered as a hole of the
//! statement is by the stage of a proposition left out (Lean's simp
//! discharges a side goal by `dischargeUsingAssumption?` first,
//! `Simp/Rewrite.lean`). The arithmetic and the closure read every
//! hypothesis themselves.
//! Where the head's decider does not prove the goal, the rules the
//! library states of the head (`Gives`, `conditional.rs`, `by_rules`) are asked, each
//! condition a part; a condition neither proved nor refuted is a split
//! for cases. Lean's `aesop` and Isabelle's introduction rules are such
//! rules, indexed by the head of the goal.
//!
//! **The driver** stands where the hole was made and under the
//! refinement it was made under (`luminus_checker_asking`, `unify.rs`, `in_own_scope`), then:
//!
//! - writes the proof under the binders opened (`Check::solve_proof`),
//!   where it is checked against the type of the hole;
//! - sets aside a hypothesis whose proof holds the hole, and decides
//!   again without it; a hole that may come to stand in a proof it uses,
//!   as the name of a statement reserved in front of its call, waits
//!   until that is solved (`danger`);
//! - where a goal waits on an unknown, or fails where a hypothesis or the
//!   goal holds an unknown not solved yet, keeps the hypotheses of the
//!   scope and waits on it, a wait the driver of stages keeps
//!   (`luminus_checker_tokens`, `stages.rs`, `stages`): it is asked again when
//!   the unknown is solved, and when the definition ends;
//! - asks a contradiction in scope where the decider of the head did not
//!   prove the goal (`language/proofs.md`, Contradiction): after a
//!   failure, and at the end of the definition after any answer; the
//!   proof is the `match` with no branch on a proof of `Empty`, written
//!   at the goal; and where that does not prove it either, cases on what
//!   the goal waits on (`cases.rs`);
//! - reports a failure at the end of the definition, or at once where
//!   nothing it read waits.
//!
//! **A proof is parts, written once.** The decider, the contradiction and
//! cases each give a proof as parts and write nothing (`proved`); the
//! driver writes it at the hole. A branch of a proof by cases and a part
//! of a goal (`Goal::part`) are goals that hold their hypotheses
//! (`Within`), asked of `proved` again: their locals are not in the scope
//! of the hole, so nothing there is a hole of its own. A part of function
//! type is decided under its binders, each a hypothesis, and its proof is
//! the function of them over a sequence of its own steps. A decider that
//! builds a value asks a part through `Goal::named_part`: its proof is a
//! step named by a local, which the value holds.
//!
//! A goal asked quietly, by a search that looks elsewhere where it does
//! not hold, is written to a hole of its own and answered (`quietly`).
//!
//! A goal is an `Expected` (`Check::as_type`), and the values a decider
//! builds a goal or a proof of are made by the rule of a call
//! (`Check::applied`), so a goal no rule typed is refused where it is
//! made, with both types, and is never asked.
//!
//! Time: the steps of the head, then the decider's; the contradiction
//! and cases only where the goal is not proved. Space: the hypotheses and
//! the proof.

use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Checker;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Nesting;
use luminus_rules::TypingReads;
use luminus_rules::terms::ConstructorNumber;
use std::rc::Rc;

use luminus_diagnostics::{Code, Message, Value as Named};
use luminus_rules::terms::Unknown;
use luminus_rules::{
    Budget, DecidedPart, Escape, Expected, GoalHead, Local, Numeric, ProofPart, ProofStep, Value,
};

use crate::view::Searching;
use luminus_checker_asking::unify::{Fact, Own, in_own_scope};
use luminus_checker_report::blame::blame;
use luminus_checker_state::checker::Where;
use luminus_checker_state::checker::{
    Answered as _, Reading as _, Stop, Stopping, node as at_node,
};
use luminus_checker_state::holder::HoldsChecker;
use luminus_names::names::{At, Place};
use luminus_names::role_table::Role;
use luminus_reduced::{Literal, Node};
use luminus_structures::natural;

/// What a decider answers of a goal.
///
/// It keeps a wait of its own, `Waits`, since a decider's answer is one
/// of several the one driver weighs (`asked_and_written`, `proved_from`):
/// a decider that waits does not stop another from proving the goal, a
/// contradiction in scope or cases may still prove it where the
/// definition ends, and a disjunction waits only where no case is
/// proved. The driver alone reads it, and gives it out of `run` as the
/// hole's outcome, which its readers turn into `Stop::Waits` or keep
/// (`decide`, `quietly`, `hole_quietly`).
// tidy(keeps_wait): a decider's answer, one of several the one driver weighs: a decider that waits
// does not stop another from proving the goal
pub(crate) enum Answer {
    /// The proof of the goal, which the driver writes.
    Proved(Proof),
    /// The goal does not hold, or nothing is known of it.
    Fails(Failure),
    /// The goal is none of this decider's.
    NotMine,
    /// The goal reads this unknown, not solved yet.
    Waits(Unknown),
}

/// A proof: steps, each a statement of one sequence, and the value of
/// the sequence (`luminus_rules`, `writer/proof.rs`).
pub(crate) struct Proof {
    pub(crate) steps: Vec<ProofStep>,
    pub(crate) result: ProofPart,
}

impl Proof {
    /// A value the rules typed, as the proof.
    pub(crate) fn value(value: Value) -> Self {
        Self {
            steps: Vec::new(),
            result: ProofPart::Value(value),
        }
    }

    /// A decided term: its goal, closed (`Check::closed_goal`), the
    /// hypotheses it names, at the types the goal holds, and the words of
    /// its certificate.
    pub(crate) fn decided(
        goal: luminus_rules::ClosedGoal,
        hypotheses: Vec<Value>,
        certificate: Vec<u32>,
    ) -> Self {
        Self {
            steps: Vec::new(),
            result: ProofPart::Decided(Box::new(DecidedPart {
                goal,
                hypotheses,
                certificate,
            })),
        }
    }
}

impl Proof {
    /// The proof placed among the steps of another: its steps after
    /// those there, each mention of a step moved by as many, and its
    /// value.
    pub(crate) fn placed(self, steps: &mut Vec<ProofStep>) -> ProofPart {
        let offset = steps.len();
        steps_placed(self.steps, steps);
        let mut result = self.result;
        moved(&mut result, offset);
        result
    }
}

/// Steps written apart placed after those of a proof: each mention of
/// one of them moved by where they now begin. O(the steps).
pub(crate) fn steps_placed(written: Vec<ProofStep>, steps: &mut Vec<ProofStep>) {
    let offset = steps.len();
    for mut step in written {
        moved(&mut step.type_, offset);
        moved(&mut step.value, offset);
        steps.push(step);
    }
}

/// Moves each mention of a step in a part by `offset`, in place. The
/// steps of a branch of a proof by cases are its own, and stay. O(the
/// part), with a stack of its own.
// tidy(ends): a part of a proof as written, a tree
fn moved(part: &mut ProofPart, offset: usize) {
    if offset == 0 {
        return;
    }
    let mut work = vec![part];
    while let Some(part) = work.pop() {
        match part {
            ProofPart::Step(place) => *place += offset,
            ProofPart::Value(_) | ProofPart::Decided(_) => {}
            ProofPart::Apply(callee, arguments) => {
                work.push(callee);
                work.extend(arguments.iter_mut());
            }
            ProofPart::Field(of, _) => work.push(of),
            ProofPart::Function { binders, body, .. } => {
                work.extend(binders.iter_mut().map(|(_, type_, _)| type_));
                work.push(body);
            }
            ProofPart::FunctionType { binders, result } => {
                work.extend(binders.iter_mut().map(|(_, type_, _)| type_));
                work.push(result);
            }
            ProofPart::Tuple(fields) => work.extend(fields.iter_mut()),
            ProofPart::TupleType { binders } => {
                work.extend(binders.iter_mut().map(|(_, type_, _)| type_));
            }
            ProofPart::NoBranch { scrutinee, motive } => {
                work.push(scrutinee);
                work.push(motive);
            }
            ProofPart::Cast {
                from,
                to,
                proof,
                value,
            } => work.extend([&mut **from, &mut **to, &mut **proof, &mut **value]),
            ProofPart::Cases { motive, over, .. } => {
                work.push(motive);
                if let Some(over) = over {
                    work.extend(over.binders.iter_mut().map(|(_, type_, _)| type_));
                    work.extend(over.arguments.iter_mut());
                }
            }
            // Its steps are its own, and its value names them.
            ProofPart::Sequence { .. } => {}
        }
    }
}

/// Why a goal is not proved.
pub(crate) enum Failure {
    /// It does not hold, as far as the decider read.
    Refuted(Refutation),
    /// The search spent this budget: nothing is known of the goal.
    Stopped(Budget),
}

/// That a goal does not hold, as a decider read it: made only here, by
/// `Failure::refuted` and `refuted_by`, and taken by the driver as
/// the answer only where nothing it read waits on an unknown not solved
/// yet (`proved`, `blocked`): a "no" of what is still open is a wait.
pub struct Refutation {
    code: Code,
    /// The section of `language/` whose rule the decider found broken,
    /// by its place among the sections of the code: a byte, so that an
    /// answer stays as small as it was (`place_of`).
    section: u8,
    /// What its message is made from (`Said`).
    said: Said,
    /// The values the decider read that wait on what it cannot see
    /// into, as the atoms of a reading: where a proof by cases looks
    /// first (`cases.rs`). Empty where it reports none.
    read: Vec<Value>,
    /// The splits the decider names, which cases takes before any
    /// other (`cases.rs`).
    splits: Vec<Split>,
}

/// What the message of a refutation is made from. A question asked
/// quietly fails far more often than a hole is reported, and its asker
/// reads no message (`quietly`), so a decider keeps the values its
/// message names and writes none of them. The message is made where the
/// failure is reported (`reported`), or where a reader asks for it, and
/// before the walk leaves the place where those values print as the
/// decider saw them: an attempt given up (`Failure::given_up`), a probe
/// taken back (`Answer::said_here`). O(1) to keep; making it prints the
/// values it names.
pub(crate) enum Said {
    /// The message made, and the values it fails under as a clause of a
    /// message shows them, where it has some.
    Made(Message, String),
    /// A counterexample of arithmetic (`decided.rs`).
    Counterexample(Box<crate::decided::Counterexample>),
    /// Two terms the equations in scope do not prove equal
    /// (`equality.rs`).
    NotEqual(crate::equality::NotEqual),
    /// A part of a type of which a judgment does not hold
    /// (`judgment.rs`).
    Judged(crate::judgment::Judged),
}

impl Said {
    /// The message, and the values it fails under as a clause.
    fn made(self, check: &mut Checker<'_>) -> (Message, String) {
        match self {
            Said::Made(message, values) => (message, values),
            Said::Counterexample(counterexample) => counterexample.made(check),
            Said::NotEqual(not_equal) => (not_equal.message(check), String::new()),
            Said::Judged(judged) => (judged.message(check), String::new()),
        }
    }
}

impl Refutation {
    /// The types of the hypotheses the decider read, where it says which:
    /// those of a counterexample of arithmetic. None where it does not.
    pub(crate) fn hypotheses_read(&self) -> Option<&[Value]> {
        match &self.said {
            Said::Counterexample(counterexample) => Some(counterexample.hypotheses()),
            Said::Made(..) | Said::NotEqual(_) | Said::Judged(_) => None,
        }
    }

    /// Whether it read values that wait on what the decider cannot see
    /// into (`read`): a reading that a split may read again otherwise.
    pub(crate) fn at_atoms(&self) -> bool {
        !self.read.is_empty()
    }

    /// Whether its message names no values it fails under: two terms
    /// not proved equal, a part of a type, a message made with none.
    pub(crate) fn names_no_values(&self) -> bool {
        match &self.said {
            Said::Made(_, values) => values.is_empty(),
            Said::Counterexample(_) => false,
            Said::NotEqual(_) | Said::Judged(_) => true,
        }
    }

    /// The values under which it fails, as a clause of a message, and
    /// nothing of the rest of its message.
    pub fn values(&self, check: &mut Checker<'_>) -> String {
        match &self.said {
            Said::Made(_, values) => values.clone(),
            Said::Counterexample(counterexample) => counterexample.values(check),
            Said::NotEqual(_) | Said::Judged(_) => String::new(),
        }
    }

    /// Its message made where the walk stands (`Said`).
    fn made(self, check: &mut Checker<'_>) -> Self {
        let (message, values) = self.said.made(check);
        Self {
            said: Said::Made(message, values),
            ..self
        }
    }

    /// This refutation with its message and the values it fails under
    /// as `said` gives them from its own, made where the walk stands:
    /// what it read and the splits it named stay.
    pub(crate) fn said(
        self,
        check: &mut Checker<'_>,
        said: impl FnOnce(Message, String) -> (Message, String),
    ) -> Self {
        let (message, values) = self.said.made(check);
        let (message, values) = said(message, values);
        Self {
            said: Said::Made(message, values),
            ..self
        }
    }

    /// The failure `as_` says, with what this one read and the splits it
    /// named: a goal that fails where a part of it did, said as its own.
    pub(crate) fn restated(self, as_: Failure) -> Failure {
        match as_ {
            Failure::Refuted(said) => Failure::Refuted(Self {
                read: self.read,
                splits: self.splits,
                ..said
            }),
            stopped @ Failure::Stopped(_) => stopped,
        }
    }
}

/// A failure out of an attempt given up: what it says, made before the
/// attempt is given up, and nothing it read or named, which may be values
/// the attempt made.
pub(crate) enum GivenUp {
    Refuted {
        code: Code,
        section: &'static str,
        message: Message,
        values: String,
    },
    Stopped(Budget),
}

/// Holds no value of the region: it may leave an attempt given up.
// tidy(decides leaves_for): `GivenUp` and `Unproved`, which hold no value, and `Unanswered`, whose
// refutation leaves as what of it may
impl luminus_checker_state::checker::Leaves for GivenUp {}

impl From<GivenUp> for Failure {
    fn from(given_up: GivenUp) -> Self {
        match given_up {
            GivenUp::Refuted {
                code,
                section,
                message,
                values,
            } => Self::Refuted(Refutation {
                code,
                section: place_of(code, section),
                said: Said::Made(message, values),
                read: Vec::new(),
                splits: Vec::new(),
            }),
            GivenUp::Stopped(budget) => Self::Stopped(budget),
        }
    }
}

/// An answer out of an attempt given up: a proof made in it is gone with
/// it, and a failure keeps what it says (`GivenUp`). Its wait is an
/// `Answer`'s, weighed by the driver as that one is.
// tidy(keeps_wait): an `Answer` out of an attempt given up, weighed as that one is
pub(crate) enum Unproved {
    NotMine,
    Waits(Unknown),
    Fails(GivenUp),
}

/// Holds no value of the region: it may leave an attempt given up.
// tidy(decides leaves_for): `GivenUp` and `Unproved`, which hold no value, and `Unanswered`, whose
// refutation leaves as what of it may
impl luminus_checker_state::checker::Leaves for Unproved {}

impl Answer {
    /// What of the answer leaves an attempt given up (`Unproved`).
    pub(crate) fn unproved(self, check: &mut Checker<'_>) -> Unproved {
        match self {
            Answer::Proved(_) | Answer::NotMine => Unproved::NotMine,
            Answer::Waits(on) => Unproved::Waits(on),
            Answer::Fails(failure) => Unproved::Fails(failure.given_up(check)),
        }
    }

    /// The answer with the message of a refutation made where the walk
    /// stands: before a probe it was found under is taken back, where
    /// the values it names print otherwise (`Said`).
    pub(crate) fn said_here(self, check: &mut Checker<'_>) -> Self {
        match self {
            Answer::Fails(Failure::Refuted(refutation)) => {
                Answer::Fails(Failure::Refuted(refutation.made(check)))
            }
            other @ (Answer::Proved(_) | Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => {
                other
            }
        }
    }

    /// What a branch of a proof by cases answers the split, before the
    /// probe of its case is taken back (`cases.rs`). A branch refuted
    /// where it read no atom refuted closed numbers: a counterexample
    /// whatever the search, which the driver says where the head's
    /// reading only did not prove the goal (`proved_from`), so its
    /// message is made here. A branch refuted at atoms is a reading
    /// again, which how a term unfolds may change: the driver says the
    /// head's failure, and the split answers nothing of its own, so
    /// nothing of what the branch says is made.
    pub(crate) fn of_branch(self, check: &mut Checker<'_>) -> Self {
        match self {
            Answer::Fails(Failure::Refuted(refutation)) if refutation.read.is_empty() => {
                Answer::Fails(Failure::Refuted(refutation.made(check)))
            }
            Answer::Fails(Failure::Refuted(_)) => Answer::NotMine,
            other @ (Answer::Proved(_) | Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => {
                other
            }
        }
    }
}

impl From<Unproved> for Answer {
    fn from(unproved: Unproved) -> Self {
        match unproved {
            Unproved::NotMine => Answer::NotMine,
            Unproved::Waits(on) => Answer::Waits(on),
            Unproved::Fails(given_up) => Answer::Fails(given_up.into()),
        }
    }
}

impl Failure {
    /// What the failure says, out of an attempt given up (`GivenUp`),
    /// its message made before the attempt is.
    fn given_up(self, check: &mut Checker<'_>) -> GivenUp {
        match self {
            Self::Refuted(Refutation {
                code,
                section,
                said,
                ..
            }) => {
                let (message, values) = said.made(check);
                GivenUp::Refuted {
                    code,
                    section: code.rules()[usize::from(section)],
                    message,
                    values,
                }
            }
            Self::Stopped(budget) => GivenUp::Stopped(budget),
        }
    }

    /// A refutation whose message is made already.
    pub(crate) fn refuted(code: Code, section: &'static str, message: Message) -> Self {
        Self::refuted_by(
            code,
            section,
            Said::Made(message, String::new()),
            Vec::new(),
            Vec::new(),
        )
    }

    /// A refutation with what its message is made from, the values it
    /// read that wait, and the splits it names.
    pub(crate) fn refuted_by(
        code: Code,
        section: &'static str,
        said: Said,
        read: Vec<Value>,
        splits: Vec<Split>,
    ) -> Self {
        Self::Refuted(Refutation {
            code,
            section: place_of(code, section),
            said,
            read,
            splits,
        })
    }
}

/// The place of `section` among the sections of `code`.
///
/// # Panics
///
/// In a build with debug assertions, where `section` is none of them.
fn place_of(code: Code, section: &str) -> u8 {
    let place = code.rules().iter().position(|rule| *rule == section);
    debug_assert!(
        place.is_some(),
        "{section} is no section of the rule of {code}"
    );
    place
        .and_then(|place| u8::try_from(place).answer())
        .unwrap_or(0)
}

/// A split a decider names for a proof by cases (`cases.rs`), which may
/// prove where the decider did not.
#[derive(Clone, Copy)]
pub(crate) enum Split {
    /// A variable a call waits on by a `match` whose every case computes
    /// to another constructor head, the call being equal to a value of
    /// one of those heads (`language/proofs.md`, Decided equality,
    /// Inversion): every case but one is refuted by disjointness, so the
    /// split is taken whatever splits it comes from.
    Inverted(Local),
    /// Two numbers that would make two calls one, which the arithmetic
    /// neither proves equal nor apart (`language/proofs.md`, Two
    /// procedures): split on the decision of their equation, as theory
    /// combination splits a disjunction of equalities.
    Equality {
        of: Value,
        left: Value,
        right: Value,
    },
    /// The condition of a rule of computation the decider neither proved
    /// nor refuted (`conditional.rs`), a goal: split on its decision, so
    /// that the rule, or the rule of the opposite condition, is read in
    /// each branch.
    Condition(Value),
}

/// The hypotheses of a scope a hole that waited kept, each its proof and
/// its type.
type Given = Rc<[(Value, Value)]>;

/// A decider: a goal to its answer.
type Decider = fn(&mut Searching<'_, '_>, &Goal<'_>) -> Stopping<Answer>;

/// The deciders by the role of the head of their goal.
const TABLE: &[(Role, Decider)] = &[
    (Role::Equal, crate::equality::equal),
    (Role::Empty, contradiction),
    (Role::Objective, crate::judgment::judged),
    (Role::Splits, crate::judgment::judged),
    (Role::Capturable, crate::judgment::judged),
    (Role::NoSize, crate::judgment::judged),
    (Role::Plain, crate::judgment::judged),
    (Role::NoMask, crate::judgment::judged),
    (Role::OneValue, crate::judgment::judged),
    (Role::Full, crate::contents::full),
    (Role::Filled, crate::contents::filled_goal),
    (Role::FilledCells, crate::contents::filled_cells),
    (Role::Valid, crate::valid::valid),
    (Role::Kept, crate::valid::kept),
    (Role::Bounded, crate::valid::bounded),
];

/// Which hypotheses a goal sets aside: none, those whose proof holds the
/// hole, or those too whose proof may come to hold it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Aside {
    None,
    Holds,
    HoldsOrMay,
}

/// A goal as a decider sees it: the result where it was a function type,
/// its binders opened as hypotheses.
pub(crate) struct Goal<'g> {
    own: &'g Own,
    /// A type a rule asked of a value (`Check::as_type`): a goal no rule
    /// typed is no goal.
    type_: Expected,
    /// The binders opened, one run for each function type in turn.
    parameters: Vec<Vec<luminus_rules::ProofBinder>>,
    at: Place,
    /// The hypotheses of the scope a hole that waited kept.
    given: Option<Given>,
    aside: Aside,
    /// Where the goal is a branch of a proof by cases: what the branch
    /// holds (`cases.rs`).
    within: Option<Rc<Within>>,
}

/// What a part of a goal is asked of: the whole driver, or the
/// procedures alone (`Goal::part_of_procedures`).
#[derive(Clone, Copy)]
enum Whole {
    Driver,
    Procedures,
}

/// The answer of a part, its proof a step of `steps` that names it: the
/// local that names it, or what was answered where it is not proved.
fn named(
    check: &mut luminus_rules::Check<'_>,
    type_: Value,
    answer: Answer,
    steps: &mut Vec<ProofStep>,
) -> Result<Value, Answer> {
    match answer {
        Answer::Proved(proof) => {
            let value = proof.placed(steps);
            let named = check.writing().proof_binder(type_);
            steps.push(ProofStep {
                type_: ProofPart::Value(type_),
                value,
                names: Some(named),
            });
            Ok(Value::Local(named))
        }
        other @ (Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => Err(other),
    }
}

/// The formers of the splits a variable a split made comes from, each as
/// the hypotheses are kept by head (`luminus_checker_asking`, `unify.rs`, `head_of`).
type Ancestry = Rc<[(usize, u32)]>;

/// The decider of a head, with the role it plays.
type Played = (Role, Decider);

/// What a branch of a proof by cases holds: every hypothesis there, the
/// variables the splits made, each with the formers of the splits it
/// comes from, and the values taken over by a variable on the way.
#[derive(Clone)]
pub(crate) struct Within {
    pub(crate) hypotheses: Vec<(Value, Value)>,
    pub(crate) made: Vec<(Local, Ancestry)>,
    pub(crate) taken: Vec<Value>,
    /// Whether the facts of the atoms read are found by cases on this
    /// path already (`cases.rs`, `bounded`).
    pub(crate) bounded: bool,
    /// The propositions split on by their decision, on this path
    /// (`Split::Equality`, `Split::Condition`).
    pub(crate) decided: Vec<Value>,
}

impl Goal<'_> {
    /// A part of the goal, `type_`, decided under its hypotheses and
    /// `more`: a part of its proof, asked of the driver (`proved`), with
    /// no hole of its own.
    pub(crate) fn part(
        &self,
        check: &mut Searching<'_, '_>,
        type_: Value,
        more: &[(Value, Value)],
    ) -> Stopping<Answer> {
        let bounded = self.within().is_some_and(|within| within.bounded);
        self.part_asked(check, type_, more, bounded, Whole::Driver)
    }

    /// A part of the goal, as `part`, its proof a step of `steps` that
    /// names it: the local that names it, which a value the decider
    /// builds may hold, or what was answered where it is not proved.
    pub(crate) fn named_part(
        &self,
        check: &mut Searching<'_, '_>,
        type_: Value,
        more: &[(Value, Value)],
        steps: &mut Vec<ProofStep>,
    ) -> Stopping<Result<Value, Answer>> {
        let answer = self.part(check, type_, more)?;
        Ok(named(&mut check.checker.rules, type_, answer, steps))
    }

    /// A part of the goal asked of the procedures alone: the decider of
    /// its head and the rules the library states of the head, with no
    /// contradiction in scope and no cases. A condition of a rule that
    /// has a decision is asked so (`conditional.rs`): where the
    /// procedures neither prove nor refute it, the goal is split on its
    /// decision, which every case the part would split on lies under.
    pub(crate) fn part_of_procedures(
        &self,
        check: &mut Searching<'_, '_>,
        type_: Value,
    ) -> Stopping<Answer> {
        let bounded = self.within().is_some_and(|within| within.bounded);
        self.part_asked(check, type_, &[], bounded, Whole::Procedures)
    }

    /// `part_of_procedures`, its proof a step of `steps` that names it,
    /// as `named_part`.
    pub(crate) fn named_part_of_procedures(
        &self,
        check: &mut Searching<'_, '_>,
        type_: Value,
        steps: &mut Vec<ProofStep>,
    ) -> Stopping<Result<Value, Answer>> {
        let answer = self.part_of_procedures(check, type_)?;
        Ok(named(&mut check.checker.rules, type_, answer, steps))
    }

    /// A part of the goal, as `part`, where `bounded` says the facts of
    /// its atoms are found by cases already.
    pub(crate) fn part_bounded(
        &self,
        check: &mut Searching<'_, '_>,
        type_: Value,
        more: &[(Value, Value)],
        bounded: bool,
    ) -> Stopping<Answer> {
        self.part_asked(check, type_, more, bounded, Whole::Driver)
    }

    /// A part of the goal, asked of what `whole` says.
    fn part_asked(
        &self,
        check: &mut Searching<'_, '_>,
        type_: Value,
        more: &[(Value, Value)],
        bounded: bool,
        whole: Whole,
    ) -> Stopping<Answer> {
        let mut hypotheses = self.hypotheses(check)?;
        hypotheses.extend_from_slice(more);
        let (made, taken, decided) = match self.within() {
            Some(within) => (
                within.made.clone(),
                within.taken.clone(),
                within.decided.clone(),
            ),
            None => (Vec::new(), Vec::new(), Vec::new()),
        };
        let within = Within {
            hypotheses,
            made,
            taken,
            bounded,
            decided,
        };
        check.nested(|check| {
            // A part of function type is decided under its binders, each
            // a hypothesis there (`language/proofs.md`, Under parameters).
            if luminus_checker_asking::shapes::kind(
                &mut check.asking(),
                luminus_checker_asking::shapes::Stands::AsItStands,
                type_,
            )? == luminus_checker_asking::shapes::Kind::FunctionType
            {
                let weak = check.checker.rules.converting().weak_head(type_)?;
                return self.under_binders(check, weak, within, whole);
            }
            // A goal in work further out, in this scope, is that
            // question (`conditional.rs`, Rules of a goal).
            if crate::conditional::asked_further_out(check, type_, &within.hypotheses)? {
                return Ok(Answer::NotMine);
            }
            let (at_head, decider) = at_head(check, type_)?;
            let part = self.branch(at_head, within);
            Ok::<_, luminus_checker_state::checker::Stop>(match whole {
                Whole::Driver => proved(check, &part, decider, When::Quietly)?.answer,
                Whole::Procedures => asked(check, &part, decider)?,
            })
        })
    }

    /// A part of function type: its binders opened as new variables, each
    /// a hypothesis, its result a part under them; the proof the function
    /// of the binders whose body is the result's proof.
    fn under_binders(
        &self,
        check: &mut Searching<'_, '_>,
        type_: Value,
        mut within: Within,
        whole: Whole,
    ) -> Stopping<Answer> {
        let mut telescope = check.checker.rules.converting().telescope(type_)?;
        let kind = check
            .checker
            .rules
            .converting()
            .telescope_kind(&telescope)?;
        let signs = check.checker.rules.converting().signature(&telescope)?;
        let mut binders = Vec::with_capacity(telescope.count() as usize);
        for position in 0..telescope.count() as usize {
            let binder = check.checker.rules.converting().parameter(&telescope)?;
            let local = check.checker.rules.writing().proof_binder(binder);
            luminus_checker_asking::unify::give_fitted(
                &mut check.asking(),
                &mut telescope,
                Value::Local(local),
            )?;
            within.hypotheses.push((Value::Local(local), binder));
            let mark = signs.get(position).and_then(|sign| sign.mark);
            binders.push((local, ProofPart::Value(binder), mark));
        }
        let result = check.checker.rules.converting().result(&telescope)?;
        let as_type = check.typing().as_type(type_)?;
        let part = self.branch(as_type, within);
        let bounded = part.within().is_some_and(|within| within.bounded);
        Ok(match part.part_asked(check, result, &[], bounded, whole)? {
            Answer::Proved(proof) => Answer::Proved(Proof {
                steps: Vec::new(),
                result: ProofPart::Function {
                    kind,
                    binders,
                    body: Box::new(ProofPart::Sequence {
                        steps: proof.steps,
                        result: Box::new(proof.result),
                    }),
                },
            }),
            other @ (Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => other,
        })
    }

    /// What is to be proved.
    pub(crate) fn type_(&self) -> Value {
        self.type_.type_()
    }

    /// Where the hole stands in the source.
    pub(crate) fn at(&self) -> Place {
        self.at
    }

    /// The hole the proof stands in.
    pub(crate) fn hole(&self) -> Unknown {
        self.own.unknown()
    }

    /// What the branch the goal stands in holds, where it is a branch of
    /// a proof by cases.
    pub(crate) fn within(&self) -> Option<&Within> {
        self.within.as_deref()
    }

    /// The goal of a branch of a proof by cases: `type_` under what
    /// `within` holds, a part of this goal's proof.
    pub(crate) fn branch(&self, type_: Expected, within: Within) -> Goal<'_> {
        Goal {
            own: self.own,
            type_,
            parameters: Vec::new(),
            at: self.at,
            given: None,
            aside: self.aside,
            within: Some(Rc::new(within)),
        }
    }

    /// The binders of a goal of function type, opened, each its variable,
    /// its type and its mark, outermost first.
    pub(crate) fn parameters(
        &self,
    ) -> impl DoubleEndedIterator<Item = &luminus_rules::ProofBinder> {
        self.parameters.iter().flatten()
    }

    /// The variables the search made for a goal, which are no names of
    /// the scope: the binders it opened, then, where it is a branch of a
    /// proof by cases, the proof of each hypothesis of the branch as made
    /// (a variable, or a path of one, which names none) and the fields
    /// the splits made. Each once, in that order. O(them, squared).
    // tidy(as_it_stands): the proof of each hypothesis of a branch, as made: a variable, or a path
    // of one, which reads none
    pub(crate) fn opened_variables(&self) -> Vec<luminus_rules::Local> {
        let mut opened: Vec<luminus_rules::Local> =
            self.parameters().map(|&(local, _, _)| local).collect();
        if let Some(within) = self.within() {
            let branch = within
                .hypotheses
                .iter()
                .filter_map(|&(proof, _)| proof.as_it_stands().local())
                .chain(within.made.iter().map(|&(local, _)| local));
            for local in branch {
                if !opened.contains(&local) {
                    opened.push(local);
                }
            }
        }
        opened
    }

    /// The hypotheses of the scope, or those a hole that waited kept,
    /// with none set aside: what a hole that waits keeps.
    // tidy(decides hypotheses_in_scope): the one answer: the hypotheses of a goal asked where its
    // hole stands
    fn scope(&self, check: &mut Searching<'_, '_>) -> Stopping<Vec<(Value, Value)>> {
        if let Some(within) = &self.within {
            return Ok(within.hypotheses.clone());
        }
        let mut found = match &self.given {
            Some(given) => given.to_vec(),
            None => {
                luminus_checker_asking::unify::hypotheses_in_scope(&mut check.asking(), self.own)?
            }
        };
        if self.aside != Aside::None {
            let hole = self.hole();
            let mut kept = Vec::with_capacity(found.len());
            for (proof, type_) in found {
                let set_aside = match danger(&mut check.checker.rules, proof, hole)? {
                    Danger::Holds => true,
                    Danger::May(_) => self.aside == Aside::HoldsOrMay,
                    Danger::None => false,
                };
                if !set_aside {
                    kept.push((proof, type_));
                }
            }
            found = kept;
        }
        Ok(found)
    }

    /// Every hypothesis of the goal, each its proof and its type: those
    /// of the scope, outermost first, then the binders opened.
    pub(crate) fn hypotheses(
        &self,
        check: &mut Searching<'_, '_>,
    ) -> Stopping<Vec<(Value, Value)>> {
        let mut found = self.scope(check)?;
        found.extend(
            self.parameters()
                .map(|&(local, type_, _)| (Value::Local(local), type_)),
        );
        Ok(found)
    }

    /// The innermost hypothesis of the goal whose type is `asked` as it
    /// stands: of those the goal holds (`hypotheses`), every one, since
    /// one may compute to `asked` under another head, as `Filled(a)` of
    /// an array to the `FilledCells` of its cells. O(the hypotheses of the
    /// goal), each one comparison as it stands.
    pub(crate) fn hypothesis_of(
        &self,
        check: &mut Searching<'_, '_>,
        asked: Value,
    ) -> Stopping<Option<Value>> {
        for (proof, type_) in self.hypotheses(check)?.into_iter().rev() {
            if check.asking().converts_where_it_stands(type_, asked)? {
                return Ok(Some(proof));
            }
        }
        Ok(None)
    }

    /// The facts whose type has the head `head`, or is a function type
    /// whose result has it, innermost first (`luminus_checker_asking`, `unify.rs`, `facts_of_head`):
    /// the binders opened, then those of the scope.
    pub(crate) fn facts_of_head(
        &self,
        check: &mut Searching<'_, '_>,
        head: (usize, u32),
    ) -> Stopping<Vec<Fact>> {
        let mut found = Vec::new();
        if let Some(within) = &self.within {
            for &(proof, type_) in within.hypotheses.iter().rev() {
                if luminus_checker_asking::unify::head_of(&mut check.asking(), type_)? == Some(head)
                {
                    found.push((proof, type_));
                }
            }
            return Ok(found);
        }
        for &(local, type_, _) in self.parameters().rev() {
            if luminus_checker_asking::unify::head_of(&mut check.asking(), type_)? == Some(head) {
                found.push((Value::Local(local), type_));
            }
        }
        for fact in
            luminus_checker_asking::unify::facts_of_head(&mut check.asking(), self.own, head)?
        {
            if self.aside != Aside::None
                && !matches!(
                    danger(&mut check.checker.rules, fact.0, self.hole())?,
                    Danger::None
                )
            {
                continue;
            }
            found.push(fact);
        }
        Ok(found)
    }
}

/// The budgets of the question in work, which the driver made where it
/// asked the outermost goal (`run`) and no one else makes: every goal is
/// asked inside it, so whoever holds a goal spends them.
// tidy(decides question_budget): the budget, through the goal asked
pub(crate) fn budget<'c>(
    check: &'c mut Searching<'_, '_>,
    _: &Goal<'_>,
) -> Stopping<&'c mut crate::view::QuestionBudget> {
    check
        .searching
        .question_budget
        .as_mut()
        .ok_or_else(|| luminus_rules::Wrong::malformed().into())
}

/// When a goal is asked.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum When {
    /// At the end of a statement, or when what it waited on is solved: a
    /// goal that reads what is not solved yet waits.
    Statement,
    /// At the end of the definition: nothing more will be solved.
    Last,
    /// By a search that looks elsewhere where the goal does not hold: no
    /// error, and a wait passes up to whoever asked (`quietly`).
    Quietly,
}

/// What the driver did with a hole. Its wait is the driver's answer for
/// the hole, which each of its three readers turns into `Stop::Waits`,
/// keeps as a hole left to the stages, or, where the definition ends and
/// nothing more is solved, reads as open (`decide`, `quietly`,
/// `hole_quietly`).
// tidy(keeps_wait): the one driver's outcome for a hole, which each of its three readers turns into
// `Stop::Waits`, keeps as a hole left to the stages, or reads as open where the definition ends
enum Outcome {
    Solved,
    Failed(Failure),
    /// Open, waiting on that unknown.
    Waits(Unknown),
    /// Open, with no answer.
    Open,
}

/// What the driver did with a hole asked at the end of a statement or of
/// the definition. Where it waits on an unknown to be asked again, with
/// nothing else to answer it meanwhile, that is `Stop::Waits`, which the
/// driver of stages keeps (`luminus_checker_tokens`, `stages.rs`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Decision {
    /// Its proof is written.
    Solved,
    /// No decider answered it.
    Open,
}

/// The hole of `own` decided where it stands, under the refinement it was
/// made under, which standing there put in force (`in_own_scope`), of its
/// type `goal`. A failure is reported where `when` says so. Asked by the
/// driver of stages alone (`ByStages`).
pub fn decide(
    check: &mut Searching<'_, '_>,
    _: &luminus_checker_asking::instances::ByStages,
    own: &Own,
    goal: Value,
    at: impl Where,
    when: When,
) -> Stopping<Decision> {
    let at = at.place(&check.checker.here);
    let given = check
        .searching
        .logs
        .kept_decisions
        .get(&own.unknown())
        .map(|kept| kept.hypotheses.clone());
    let outcome = run(check, own, goal, at, when, given);
    // What the rules refused on the way is said where the hole stands.
    let outcome = outcome.map_err(|stop| blame(check.checker, stop, at))?;
    match outcome {
        Outcome::Solved => Ok(Decision::Solved),
        Outcome::Waits(on) if when == When::Statement => {
            Err(luminus_checker_state::checker::waits(on))
        }
        Outcome::Failed(_) | Outcome::Waits(_) | Outcome::Open => Ok(Decision::Open),
    }
}

/// What a goal asked quietly gave: its proof, `P`, or why there is none,
/// a refutation as its asker keeps it, `R`. An asker that keeps nothing
/// of it, `()`, has no message made (`Said`).
pub enum Quietly<P = Value, R = ()> {
    /// Its proof.
    Proved(P),
    /// It does not hold, as far as the deciders read.
    Refuted(R),
    /// The search spent this budget: nothing is known of the goal.
    Stopped(Budget),
    /// No decider answers it.
    NoAnswer,
}

/// What a goal asked quietly and not proved gives back out of its
/// attempt (`quietly`): of a refutation, what its asker keeps. A wait on
/// an unknown older than the attempt leaves it as `Stop::Waits`.
enum Unanswered<R> {
    Refuted(R),
    Stopped(Budget),
    NoAnswer,
}

/// What is refuted leaves as what of it may (`Leaves::left`).
impl<R: luminus_checker_state::checker::Leaves> luminus_checker_state::checker::Leaves
    for Unanswered<R>
{
    fn left(self) -> Self {
        match self {
            Self::Refuted(refuted) => Self::Refuted(refuted.left()),
            other @ (Self::Stopped(_) | Self::NoAnswer) => other,
        }
    }
}

/// A hole of the type `goal`, made where the walk stands and decided
/// quietly there: its proof is written to it, or why it is not. A hole
/// not proved is given up, but one whose decision waits on an unknown
/// where `left` names what it says where it fails: that one is left to
/// the stages, which decide it once what it read is solved, as any hole
/// (`luminus_checker_tokens`, `stages.rs`, `stages`), and its term stands
/// as a proof does, `Proved`. Where `left` is none, a hole that waits is
/// given up and the wait passed up (`Stop::Waits`).
/// What deciding did is kept either way: the caller makes the attempt,
/// and makes what it reads of a refutation while the walk stands here.
/// It reads the hypotheses where the walk stands, so a decider never asks
/// it: inside one a question is a part of its goal (`Goal::part`).
// tidy(decides quietly): the two declared
// tidy(decides question_budget): refuses where a question is in work
// tidy(decides in_own_scope): a goal asked quietly, outside every decider (it refuses inside one)
pub fn hole_quietly(
    check: &mut Searching<'_, '_>,
    goal: Value,
    at: impl Where,
    left: Option<Failing>,
) -> Stopping<(Quietly<(), Refutation>, Unknown, luminus_rules::Typed)> {
    if check.searching.question_budget.is_some() {
        return Err(luminus_rules::Wrong::malformed().into());
    }
    let at = at.place(&check.checker.here);
    let expected = check.typing().as_type(goal)?;
    let (hole, typed) = luminus_checker_asking::unify::unknown_at(
        &mut check.asking(),
        expected,
        at,
        luminus_checker_state::unknowns::Purpose::Hole,
    )?;
    let outcome = in_own_scope(check, hole, |check, own| {
        run(check, own, goal, at, When::Quietly, None)
    })??;
    let answer = match outcome {
        Outcome::Solved => Quietly::Proved(()),
        Outcome::Failed(Failure::Refuted(refutation)) => Quietly::Refuted(refutation),
        Outcome::Failed(Failure::Stopped(budget)) => Quietly::Stopped(budget),
        Outcome::Waits(on) => match left {
            Some(failing) => {
                check.searching.fails_saying(hole, failing);
                Quietly::Proved(())
            }
            None => {
                check.typing().give_up_entry(hole)?;
                return Err(luminus_checker_state::checker::waits(on));
            }
        },
        Outcome::Open => Quietly::NoAnswer,
    };
    if matches!(answer, Quietly::Refuted(_) | Quietly::NoAnswer) {
        check.typing().give_up_entry(hole)?;
    }
    Ok((answer, hole, typed))
}

/// A goal decided quietly where the walk stands, a hole of its own made
/// there: its proof, or why there is none. `at` is where it is asked, the
/// place of the hole where none is given; `given` are the hypotheses, or
/// those of the scope where none are. What deciding did is given up where
/// it is not proved; of a refutation, what `kept` takes of it leaves, made
/// before (`Said`).
// tidy(decides in_own_scope): the same
// tidy(decides question_budget): refuses where a question is in work and no hypotheses are given
// tidy(waits stop_waits): an attempt of a goal asked quietly: a wait on an unknown it made waits on
// nothing that outlives it, and any other passes up once it is given up
// tidy(decides stop_refusal): a goal asked quietly: the bound is handed on first, and any other
// refusal is no answer
pub fn quietly<R: luminus_checker_state::checker::Leaves>(
    check: &mut Searching<'_, '_>,
    goal: Value,
    at: Option<At>,
    given: Option<&[(Value, Value)]>,
    kept: fn(&mut Searching<'_, '_>, Refutation) -> R,
) -> Stopping<Quietly<Value, R>> {
    let at = at.map(|at| check.checker.here.place(at));
    // A goal with no hypotheses given reads those where the walk stands,
    // so a decider never asks one: inside one a question is a part of its
    // goal (`Goal::part`).
    if given.is_none() && check.searching.question_budget.is_some() {
        return Err(luminus_rules::Wrong::malformed().into());
    }
    // An unknown the attempt makes is gone once it is given up: what
    // waits on one waits on nothing that outlives the attempt.
    let older = luminus_checker_state::checker::unknowns(check.checker).made();
    let given: Option<Given> = given.map(Into::into);
    use luminus_checker_state::checker::Tried;
    let tried = luminus_checker_state::checker::attempt(check, |check| {
        let made = (|| {
            let (hole, typed) = check.checker.rules.writing().hole_of(goal)?;
            let at = at.unwrap_or_else(|| {
                luminus_checker_state::checker::unknowns(check.checker)
                    .entry(hole)
                    .place
            });
            let outcome = in_own_scope(check, hole, |check, own| {
                run(check, own, goal, at, When::Quietly, given)
            })??;
            Ok::<_, luminus_checker_state::checker::Stop>((outcome, typed))
        })();
        Ok(match made {
            Ok((Outcome::Solved, typed)) => match check.typing().value(&typed).refused_as_none()? {
                Some(value) => Tried::Kept(value),
                None => Tried::GivenUp(Unanswered::NoAnswer),
            },
            Ok((Outcome::Failed(Failure::Refuted(refutation)), _)) => {
                Tried::GivenUp(Unanswered::Refuted(kept(check, refutation)))
            }
            Ok((Outcome::Failed(Failure::Stopped(budget)), _)) => {
                Tried::GivenUp(Unanswered::Stopped(budget))
            }
            Ok((Outcome::Waits(on), _)) | Err(Stop::Waits(on)) if on.index() < older => {
                return Err(luminus_checker_state::checker::waits(on));
            }
            // A bound passed is no answer: the limit refuses, where the
            // goal was asked (`language/errors.md`, Limits).
            Err(Stop::Refusal(refused))
                if matches!(
                    refused.refusal(),
                    luminus_rules::Refusal::Wrong(luminus_rules::Wrong::Bound(_))
                ) =>
            {
                return Err(Stop::Refusal(refused));
            }
            // A wait on an unknown the attempt made waits on nothing that
            // outlives it.
            Ok((Outcome::Waits(_) | Outcome::Open, _)) | Err(Stop::Refusal(_) | Stop::Waits(_)) => {
                Tried::GivenUp(Unanswered::NoAnswer)
            }
            Err(stop) => return Err(stop),
        })
    })?;
    Ok(match tried {
        Tried::Kept(value) => Quietly::Proved(value),
        Tried::GivenUp(Unanswered::Refuted(kept)) => Quietly::Refuted(kept),
        Tried::GivenUp(Unanswered::Stopped(budget)) => Quietly::Stopped(budget),
        Tried::GivenUp(Unanswered::NoAnswer) => Quietly::NoAnswer,
    })
}

/// A hole only a contradiction in scope decides, decided where the walk
/// stands: a body left empty where a value is expected
/// (`language/syntax.md`, A branch that contradicts). Whether it is.
// tidy(decides in_own_scope): a hole only a contradiction decides, asked where it was made
pub fn contradicted(
    check: &mut Searching<'_, '_>,
    hole: Unknown,
    goal: Value,
    at: impl Where,
) -> Stopping<bool> {
    let at = at.place(&check.checker.here);
    in_own_scope(check, hole, |check, own| {
        let goal = Goal {
            own,
            type_: check.typing().as_type(goal)?,
            parameters: Vec::new(),
            at,
            given: None,
            aside: Aside::None,
            within: None,
        };
        searching(check, |check| {
            Ok(match by_contradiction(check, &goal)? {
                Some(proof) => {
                    matches!(
                        written(check.checker, &goal, &proof, When::Quietly)?,
                        Written::Done
                    )
                }
                None => false,
            })
        })
    })?
}

/// Asks the goal, writes its proof, and keeps a wait or reports a failure
/// as `when` says.
fn run(
    check: &mut Searching<'_, '_>,
    own: &Own,
    whole: Value,
    at: Place,
    when: When,
    given: Option<Given>,
) -> Stopping<Outcome> {
    searching(check, |check| {
        asked_and_written(check, own, whole, at, when, given)
    })
}

/// Runs `ask` within the budgets of the question in work, made here
/// where none is: what a search may spend is one budget for the
/// outermost goal and every goal asked while it is. The one maker of
/// the budget (`budget`).
// tidy(decides question_budget): the one maker of the budget of the question in work
fn searching<'s, L: crate::view::HoldsSearching<'s>, T>(
    check: &mut L,
    ask: impl FnOnce(&mut L) -> T,
) -> T {
    let searching = check.searching();
    let budget = searching.searching.question_budget.is_none().then(|| {
        let limits = searching.checker.rules.limits();
        crate::view::BudgetOfTheQuestion(Some(crate::view::QuestionBudget {
            splits: limits.splits,
            operations: limits.operations,
        }))
    });
    luminus_structures::setting::with(check, budget, ask)
}

/// `run`, within the budget of cases it set.
fn asked_and_written(
    check: &mut Searching<'_, '_>,
    own: &Own,
    whole: Value,
    at: Place,
    when: When,
    given: Option<Given>,
) -> Stopping<Outcome> {
    let mut aside = Aside::None;
    loop {
        let opened = opened(check, own, whole, at, given.clone(), aside)?;
        let (goal, decider) = match opened {
            Opened::Goal(goal, decider) => (goal, decider),
            Opened::Waits(on) => {
                if when == When::Last {
                    // Nothing will solve it: a contradiction in scope may
                    // still decide the hole.
                    let goal = Goal {
                        own,
                        type_: check.typing().as_type(whole)?,
                        parameters: Vec::new(),
                        at,
                        given: given.clone(),
                        aside,
                        within: None,
                    };
                    if let Some(proof) = by_contradiction(check, &goal)?
                        && let Written::Done = written(check.checker, &goal, &proof, when)?
                    {
                        return Ok(Outcome::Solved);
                    }
                    return Ok(Outcome::Open);
                }
                return Ok(waits(check.searching, own, when, given.as_deref(), on));
            }
        };
        let Asked { answer, of_head } = proved(check, &goal, decider, when)?;
        let answer = match answer {
            Answer::Proved(proof) => match written(check.checker, &goal, &proof, when)? {
                Written::Done => return Ok(Outcome::Solved),
                Written::Occurs if aside == Aside::None => {
                    aside = match when {
                        When::Statement => Aside::Holds,
                        When::Last | When::Quietly => Aside::HoldsOrMay,
                    };
                    continue;
                }
                Written::Occurs | Written::Refused => of_head.unwrap_or(Answer::NotMine),
                Written::Waits(on) => Answer::Waits(on),
            },
            other @ (Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => other,
        };
        return match answer {
            Answer::Proved(_) | Answer::NotMine => Ok(Outcome::Open),
            Answer::Waits(on) => {
                let scope = goal.scope(check)?;
                Ok(waits(check.searching, own, when, Some(&scope), on))
            }
            Answer::Fails(failure) => {
                if when == When::Quietly {
                    return Ok(Outcome::Failed(failure));
                }
                Err(reported(check, own.unknown(), at, failure))
            }
        };
    }
}

/// What the driver found of a goal: the answer, and where the proof is
/// not the decider's of the head, what that decider answered.
pub(crate) struct Asked {
    pub(crate) answer: Answer,
    of_head: Option<Answer>,
}

/// A goal asked, its proof as parts and nothing written: the decider of
/// its head; where that does not prove it, a contradiction in scope
/// (`language/proofs.md`, Contradiction); and then cases (`cases.rs`).
/// A branch of a proof by cases asks its goal here again.
pub(crate) fn proved(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    decider: Option<(Role, Decider)>,
    when: When,
) -> Stopping<Asked> {
    let start = check.checker.rules.converting().reading_starts();
    let asked = proved_from(check, goal, decider, when, start)?;
    Ok(match asked.answer {
        Answer::Fails(Failure::Refuted(_)) if when != When::Last => {
            match check
                .checker
                .rules
                .converting()
                .met_unsolved(start, Some(goal.hole()))
            {
                Some(on) => Asked {
                    answer: Answer::Waits(on),
                    of_head: None,
                },
                None => asked,
            }
        }
        Answer::Proved(_) | Answer::Fails(_) | Answer::NotMine | Answer::Waits(_) => asked,
    })
}

/// `proved`, its reading begun at `start`: a refutation found where what
/// was read since waits on an unknown not solved yet is no answer yet, so
/// it is not split by cases, and `proved` makes it the wait.
fn proved_from(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    decider: Option<(Role, Decider)>,
    when: When,
    start: luminus_rules::ReadingStart,
) -> Stopping<Asked> {
    let answer = asked(check, goal, decider)?;
    // The closure in work asks the arithmetic alone.
    let further = !check.searching.is_closing()
        && match answer {
            Answer::Fails(_) => true,
            Answer::NotMine | Answer::Waits(_) => when == When::Last,
            Answer::Proved(_) => false,
        };
    if !further {
        return Ok(Asked {
            answer,
            of_head: None,
        });
    }
    let empty_goal = matches!(decider, Some((Role::Empty, _)));
    if !empty_goal && let Some(proof) = by_contradiction(check, goal)? {
        return Ok(Asked {
            answer: Answer::Proved(proof),
            of_head: Some(answer),
        });
    }
    // A failure that read an unknown not solved yet is no answer yet:
    // the hole waits on it (`proved`), and is asked again once it is
    // solved. Cases are asked of an answer.
    if when != When::Last
        && check
            .checker
            .rules
            .converting()
            .met_unsolved(start, Some(goal.hole()))
            .is_some()
    {
        return Ok(Asked {
            answer,
            of_head: None,
        });
    }
    let (read, splits) = match &answer {
        Answer::Fails(Failure::Refuted(Refutation { read, splits, .. })) => {
            (read.clone(), splits.clone())
        }
        Answer::Proved(_) | Answer::Fails(_) | Answer::NotMine | Answer::Waits(_) => {
            (Vec::new(), Vec::new())
        }
    };
    // The head's refutation, which a split says in the case that fails
    // where a branch there answers nothing of its own (`cases.rs`).
    let (mut head, other) = match answer {
        Answer::Fails(Failure::Refuted(refutation)) => (Some(refutation), None),
        other @ (Answer::Proved(_) | Answer::Fails(_) | Answer::NotMine | Answer::Waits(_)) => {
            (None, Some(other))
        }
    };
    let split = crate::cases::split(check, goal, when, &read, &splits, &mut head)?;
    let answer = match (head, other) {
        (Some(refutation), _) => Answer::Fails(Failure::Refuted(refutation)),
        (None, Some(other)) => other,
        // The split said the head's refutation in its case.
        (None, None) => Answer::NotMine,
    };
    Ok(match split {
        Some(proved @ Answer::Proved(_)) => Asked {
            answer: proved,
            of_head: Some(answer),
        },
        Some(stopped @ Answer::Fails(Failure::Stopped(_))) => Asked {
            answer: stopped,
            of_head: None,
        },
        // A branch not proved fails the goal, in the case it names: a
        // split answers a branch refuted at closed numbers
        // (`Answer::of_branch`), or the head's refutation in the case
        // of a decision whose branch was refuted at atoms; any other
        // answer it gives is no answer, where the head's is said.
        Some(Answer::Fails(Failure::Refuted(branch))) => Asked {
            answer: Answer::Fails(Failure::Refuted(branch)),
            of_head: None,
        },
        _ => Asked {
            answer,
            of_head: None,
        },
    })
}

/// The goal a type reaches at its head, read a step at a time, and the
/// decider of that head: for a branch of a proof by cases, whose goal
/// computes further under what the branch learned. A function type is
/// no goal there. The goal is asked to be a type (`Check::as_type`).
pub(crate) fn at_head(
    check: &mut Searching<'_, '_>,
    type_: Value,
) -> Stopping<(Expected, Option<Played>)> {
    let (goal, decider) = head_of_goal(check, type_)?;
    Ok((check.typing().as_type(goal)?, decider))
}

fn head_of_goal(check: &mut Searching<'_, '_>, type_: Value) -> Stopping<(Value, Option<Played>)> {
    let read = check.read_goal_head(
        type_,
        &mut |_, _| Ok::<_, Stop>(None),
        &mut |check: &mut Searching<'_, '_>, head| played_at(&mut check.asking(), head),
    )?;
    Ok(match read {
        GoalHead::Stopped(decider, forced) => (forced, Some(decider)),
        GoalHead::Waits(_) | GoalHead::Result(_) => (type_, None),
    })
}

/// The contradiction asked of a goal: where the hypotheses prove `Empty`,
/// the `match` with no branch on that proof, at the goal.
fn by_contradiction(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Option<Proof>> {
    // Asked of a goal of another form, a refutation splits no case: a
    // proof by cases is the driver's, once (`cases.rs`).
    let Answer::Proved(proof) = refuted(check, goal)? else {
        return Ok(None);
    };
    Ok(Some(Proof {
        steps: proof.steps,
        result: ProofPart::NoBranch {
            scrutinee: Box::new(proof.result),
            motive: Box::new(ProofPart::Value(goal.type_())),
        },
    }))
}

/// A goal opened: its binders, and the decider of its head. Its wait, a
/// goal whose head is an unknown not solved yet, is a step of the one
/// driver, which reads it alone: where the definition ends it still asks
/// a contradiction in scope, and elsewhere it is the hole's outcome
/// (`Outcome::Waits`).
// tidy(keeps_wait): a step of the one driver, whose wait becomes the hole's outcome
enum Opened<'g> {
    Goal(Goal<'g>, Option<(Role, Decider)>),
    /// The goal is an unknown not solved yet.
    Waits(Unknown),
}

/// Opens a goal: each function type on the way to its head is opened,
/// its binders new variables, and its head read a step at a time until a
/// role with a decider is met. Where none is, the goal is the result of
/// the last function type opened, and no decider is named.
fn opened<'g>(
    check: &mut Searching<'_, '_>,
    own: &'g Own,
    whole: Value,
    at: Place,
    given: Option<Given>,
    aside: Aside,
) -> Stopping<Opened<'g>> {
    let mut parameters = Vec::new();
    let mut result = whole;
    let read = check.read_goal_head(
        whole,
        &mut |check, function| {
            let mut telescope = check.checker.rules.converting().telescope(function)?;
            let signs = check.checker.rules.converting().signature(&telescope)?;
            let mut binders = Vec::with_capacity(telescope.count() as usize);
            for position in 0..telescope.count() as usize {
                let type_ = check.checker.rules.converting().parameter(&telescope)?;
                let local = check.checker.rules.writing().proof_binder(type_);
                luminus_checker_asking::unify::give_fitted(
                    &mut check.asking(),
                    &mut telescope,
                    Value::Local(local),
                )?;
                let mark = signs.get(position).and_then(|sign| sign.mark);
                binders.push((local, type_, mark));
            }
            // A function type to a function type is a function to a
            // function: each its own run of binders.
            parameters.push(binders);
            result = check.checker.rules.converting().result(&telescope)?;
            Ok::<_, Stop>(Some(result))
        },
        &mut |check: &mut Searching<'_, '_>, head| played_at(&mut check.asking(), head),
    )?;
    let found = match read {
        GoalHead::Stopped(decider, at_head) => Some((decider, at_head)),
        GoalHead::Waits(unknown) if unknown != own.unknown() => return Ok(Opened::Waits(unknown)),
        GoalHead::Waits(_) => None,
        GoalHead::Result(_) => None,
    };
    let (type_, decider) = match found {
        Some((decider, at_head)) => (at_head, Some(decider)),
        None => (result, None),
    };
    Ok(Opened::Goal(
        Goal {
            own,
            type_: check.typing().as_type(type_)?,
            parameters,
            at,
            given,
            aside,
            within: None,
        },
        decider,
    ))
}

/// The roles of the table of deciders, which the askers read to see a
/// head a decider answers (`Members::decided`, `luminus_checker_asking`, `unify.rs`,
/// `answers`).
pub const DECIDED: [Role; TABLE.len()] = {
    let mut roles = [TABLE[0].0; TABLE.len()];
    let mut at = 0;
    while at < TABLE.len() {
        roles[at] = TABLE[at].0;
        at += 1;
    }
    roles
};

/// The role and decider of a head a goal is read to: a member, or a call
/// of a definition, that plays a role with a decider.
fn played_at(check: &mut Asking<'_, '_>, head: Value) -> Stopping<Option<(Role, Decider)>> {
    Ok(
        luminus_checker_asking::unify::role_at(check, head, &DECIDED)?
            .and_then(|role| TABLE.iter().find(|(of, _)| *of == role).copied()),
    )
}

/// The answer of the decider of the head, or where there is none, of the
/// arithmetic, then of one constructor, then of a disjunction; where none
/// takes the goal, of a hypothesis of its type; and where none proves
/// it, of the rules of the head.
fn asked(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    decider: Option<(Role, Decider)>,
) -> Stopping<Answer> {
    let answer = match decider {
        Some((_, decider)) => decider(check, goal)?,
        None => match crate::decided::arithmetic(check, goal)? {
            Answer::NotMine => match one_constructor(check, goal)? {
                Answer::NotMine => crate::disjunction::disjunction(check, goal)?,
                answer @ (Answer::Proved(_) | Answer::Fails(_) | Answer::Waits(_)) => answer,
            },
            answer @ (Answer::Proved(_) | Answer::Fails(_) | Answer::Waits(_)) => answer,
        },
    };
    if !matches!(answer, Answer::Fails(Failure::Refuted(_)) | Answer::NotMine) {
        return Ok(answer);
    }
    // A goal no procedure takes, looked for in scope, is a hypothesis of
    // its type where one is (syntax.md, A proposition left out): a part, a
    // condition of a rule among them, is answered as a hole of the
    // statement is by the stage of a proposition left out. A procedure
    // reads the hypotheses itself, each in its own way: the arithmetic and
    // the closure read every one, and a decider of a goal form asks this
    // of its goal first (`Goal::hypothesis_of`).
    if matches!(answer, Answer::NotMine)
        && check
            .checker
            .rules
            .converting()
            .found_in_scope(goal.type_())
            .refused_as_none()?
            == Some(true)
        && let Some(proof) = goal.hypothesis_of(check, goal.type_())?
    {
        return Ok(Answer::Proved(Proof::value(proof)));
    }
    // Where the head does not prove the goal, the rules the library
    // states of it.
    Ok(match crate::conditional::by_rules(check, goal)? {
        Ok(proof) => Answer::Proved(proof),
        Err(undecided) if undecided.is_empty() => answer,
        Err(undecided) => {
            let splits = undecided.into_iter().map(Split::Condition);
            match answer {
                Answer::Fails(Failure::Refuted(mut refutation)) => {
                    refutation.splits.extend(splits);
                    Answer::Fails(Failure::Refuted(refutation))
                }
                other @ (Answer::Proved(_)
                | Answer::Fails(_)
                | Answer::NotMine
                | Answer::Waits(_)) => other,
            }
        }
    })
}

/// A hole whose type is a `type` of one constructor, or a tuple type, is
/// that constructor (`language/proofs.md`, Decided holes, One
/// constructor): each field a part of the goal (`Goal::named_part`), in
/// order, its proof a step the value is built over, so a record of goals
/// is decided field by field, under the binders of a goal of function
/// type and in a branch of a proof by cases too. Where the constructor
/// fixes indices that do not convert with the goal's, the equation of the
/// two types is a part of the goal too, which decided equality proves of
/// the equations of the indices, and the constructor is cast along it.
/// What deciding a field did is given up where a field is not proved.
/// The goal is in work while its fields are asked, so a field that asks
/// it again in its scope is answered by none (`conditional.rs`,
/// `asked_further_out`): a `type` met again inside its own fields is
/// built no deeper. O(the hypotheses) to state the scope, beside the
/// fields.
fn one_constructor(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let type_ = goal.type_();
    let former = match luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )? {
        None if luminus_checker_asking::shapes::kind(
            &mut check.asking(),
            luminus_checker_asking::shapes::Stands::AsItStands,
            type_,
        )? == luminus_checker_asking::shapes::Kind::TupleType =>
        {
            None
        }
        Some((mentioned, arguments)) => {
            let Some(block) = mentioned.block else {
                return Ok(Answer::NotMine);
            };
            match check
                .checker
                .members
                .constructors(Some(block), mentioned.member)
            {
                Some([constructor]) => {
                    Some((block, mentioned.member, constructor.member, arguments))
                }
                _ => return Ok(Answer::NotMine),
            }
        }
        _ => return Ok(Answer::NotMine),
    };
    use luminus_checker_state::checker::Tried;
    // The goal is in work while its fields are asked: a field that asks
    // it again in its scope is that question (`conditional.rs`,
    // `asked_further_out`), so a `type` met again inside its own fields
    // is not built again.
    let scope = crate::conditional::Scope::of(check, goal)?;
    check
        .searching
        .in_work
        .push((type_, crate::conditional::InWork::Fields(scope)));
    let built = luminus_checker_state::checker::attempt(check, |check| {
        Ok(match one_constructor_built(check, goal, type_, former)? {
            Ok(proof) => Tried::Kept(proof),
            Err(answer) => Tried::GivenUp(answer.unproved(check.checker)),
        })
    });
    check.searching.in_work.pop();
    Ok(match built? {
        Tried::Kept(proof) => Answer::Proved(proof),
        Tried::GivenUp(unproved) => unproved.into(),
    })
}

/// The constructor of a goal of one constructor at its fields, each a part
/// of the goal, cast to the goal where the indices it fixes differ: the
/// proof, or what a part answered.
#[allow(clippy::type_complexity)]
fn one_constructor_built<'s>(
    check: &mut Searching<'_, 's>,
    goal: &Goal<'_>,
    type_: Value,
    former: Option<(
        &'s std::sync::Arc<luminus_rules::terms::Block>,
        luminus_rules::terms::Member,
        luminus_rules::terms::Member,
        Option<luminus_rules::Arguments>,
    )>,
) -> Stopping<Result<Proof, Answer>> {
    let not_proved = |answer: Answer| match answer {
        Answer::Proved(_) | Answer::NotMine => Answer::NotMine,
        other @ (Answer::Fails(_) | Answer::Waits(_)) => other,
    };
    // Each part's proof is a step, named by a local the value is built
    // over.
    let mut steps = Vec::new();
    let Some((block, former, constructor, arguments)) = former else {
        // A tuple type: its fields in order.
        let Some((fields, _)) = luminus_checker_report::printer::field_signs(check.checker, type_)?
        else {
            return Ok(Err(Answer::NotMine));
        };
        if fields.telescope.is_none() {
            return Ok(Err(Answer::NotMine));
        }
        let mut record = check.checker.rules.writing().tuple_fields(type_)?;
        while let Some(field) = check.checker.rules.writing().next_record_field(&record)? {
            match goal.named_part(check, field, &[], &mut steps)? {
                Ok(value) => luminus_checker_asking::unify::give_record_field(
                    &mut check.asking(),
                    &mut record,
                    value,
                )?,
                Err(answer) => return Ok(Err(not_proved(answer))),
            }
        }
        let tuple = check
            .checker
            .rules
            .writing()
            .record_value(&record)?
            .ok_or(luminus_rules::Wrong::malformed())?;
        return Ok(Ok(Proof {
            steps,
            result: ProofPart::Value(tuple),
        }));
    };
    // The fields, each at the fields before it.
    let Some(mut record) = check
        .checker
        .rules
        .writing()
        .constructor_fields_of(type_, ConstructorNumber::ONLY)?
    else {
        return Ok(Err(Answer::NotMine));
    };
    while let Some(field) = check.checker.rules.writing().next_record_field(&record)? {
        match goal.named_part(check, field, &[], &mut steps)? {
            Ok(value) => luminus_checker_asking::unify::give_record_field(
                &mut check.asking(),
                &mut record,
                value,
            )?,
            Err(answer) => return Ok(Err(not_proved(answer))),
        }
    }
    let fields = record.fields();
    // The constructor at the parameters of the goal's former and the
    // fields: its type is the former at the indices it fixes.
    let target = check.checker.rules.import(block, constructor);
    let (_, declared) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(target),
        &[],
    )?;
    let binders = match check
        .checker
        .rules
        .converting()
        .settled_head(declared)?
        .function_type()
    {
        Some(_) => check
            .checker
            .rules
            .converting()
            .telescope(declared)?
            .count() as usize,
        None => 0,
    };
    let Some(parameters) = binders.checked_sub(fields.len()) else {
        return Ok(Err(Answer::NotMine));
    };
    let mut given = Vec::with_capacity(binders);
    for position in 0..parameters {
        let Some(arguments) = arguments else {
            return Ok(Err(Answer::NotMine));
        };
        given.push(
            check
                .checker
                .rules
                .converting()
                .argument_at(arguments, position as u32)?,
        );
    }
    given.extend_from_slice(fields);
    let (value, built) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(target),
        &given,
    )?;
    if check.asking().converts_where_it_stands(built, type_)? {
        return Ok(Ok(Proof {
            steps,
            result: ProofPart::Value(value),
        }));
    }
    // The equation of the type it builds with the goal, at their sort.
    let former_target = check.checker.rules.import(block, former);
    let mut at_goal = Vec::new();
    if let Some(arguments) = arguments {
        for position in 0..arguments.count() {
            at_goal.push(
                check
                    .checker
                    .rules
                    .converting()
                    .argument_at(arguments, position)?,
            );
        }
    }
    let (_, sort) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(former_target),
        &at_goal,
    )?;
    let Some(equation) = luminus_checker_asking::library::offered_applied(
        &mut check.asking(),
        Role::Equal,
        &[sort, built, type_],
    )?
    else {
        return Ok(Err(Answer::NotMine));
    };
    let proof = match goal.named_part(check, equation, &[], &mut steps)? {
        Ok(proof) => proof,
        Err(answer) => return Ok(Err(not_proved(answer))),
    };
    Ok(Ok(Proof {
        steps,
        result: ProofPart::Cast {
            from: Box::new(ProofPart::Value(built)),
            to: Box::new(ProofPart::Value(type_)),
            proof: Box::new(ProofPart::Value(proof)),
            value: Box::new(ProofPart::Value(value)),
        },
    }))
}

/// The decider of `Empty`, and of a contradiction in scope at any goal
/// (`language/proofs.md`, Contradiction): a value in scope of a type no
/// constructor of which can be built, refuted by the `match` on it; then
/// the arithmetic, and the closure of the equations and differences in
/// scope.
fn contradiction(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    refuted(check, goal)
}

/// A proof of `Empty` from the hypotheses of a goal, as `contradiction`
/// says.
fn refuted(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Answer> {
    let Some(empty) = crate::equality::empty_type(&mut check.asking())? else {
        return Ok(Answer::NotMine);
    };
    if let Some(refutation) = crate::equality::refuted_by_scope(check, empty)? {
        return Ok(Answer::Proved(Proof {
            steps: Vec::new(),
            result: refutation,
        }));
    }
    let at_empty = Goal {
        own: goal.own,
        type_: check.typing().as_type(empty)?,
        parameters: goal.parameters.clone(),
        at: goal.at,
        given: goal.given.clone(),
        aside: goal.aside,
        within: goal.within.clone(),
    };
    let arithmetic = crate::decided::arithmetic(check, &at_empty)?;
    if matches!(arithmetic, Answer::Proved(_)) || check.searching.is_closing() {
        return Ok(arithmetic);
    }
    Ok(first_failure(
        arithmetic,
        crate::equality::closure(check, &at_empty)?,
    ))
}

/// The answer of two deciders asked in turn of one goal, the second where
/// the first did not prove it: a proof, then a budget spent, then the
/// failure of the first, which read the goal, then the second's answer.
/// The splits the second names are kept with the first's failure.
pub(crate) fn first_failure(first: Answer, second: Answer) -> Answer {
    match (first, second) {
        (_, proved @ Answer::Proved(_)) => proved,
        (_, stopped @ Answer::Fails(Failure::Stopped(_))) => stopped,
        (
            Answer::Fails(Failure::Refuted(mut first)),
            Answer::Fails(Failure::Refuted(Refutation { splits: more, .. })),
        ) => {
            first.splits.extend(more);
            Answer::Fails(Failure::Refuted(first))
        }
        (failed @ Answer::Fails(_), _) => failed,
        (_, second) => second,
    }
}

/// What writing a proof did. Its wait, a proof that may come to hold
/// the hole, is a step of the one driver, which makes it the hole's
/// answer (`Answer::Waits`) and weighs it as it does a decider's.
// tidy(keeps_wait): a step of the one driver, whose wait becomes the hole's outcome
enum Written {
    Done,
    /// The proof would hold the hole itself.
    Occurs,
    /// It reads this unknown, not solved yet.
    Waits(Unknown),
    /// The rules refuse it where the hole stands.
    Refused,
}

/// Writes a proof as the solution of the hole, under the binders opened.
/// A proof that names a value which holds the hole would hold itself, and
/// one that names a value which may come to hold it reads an unknown not
/// fixed yet, so it waits on it (`language/syntax.md`, Unification), but
/// at the end of the definition, where nothing more is solved. O(the
/// proof).
// tidy(waits escape_waits): a proof whose solution waits on another unknown is written once that is
// solved; one that waits on its own hole is refused
// tidy(waits stop_waits): a proof the rules refuse for what it waits on is not written where the
// hole stands: the driver asks the decider of the head
fn written(
    check: &mut Checker<'_>,
    goal: &Goal<'_>,
    proof: &Proof,
    when: When,
) -> Stopping<Written> {
    let hole = goal.hole();
    let mut values = Vec::new();
    for step in &proof.steps {
        mentioned(&step.type_, &mut values);
        mentioned(&step.value, &mut values);
    }
    mentioned(&proof.result, &mut values);
    for value in values {
        match danger(&mut check.rules, value, hole)? {
            Danger::Holds => return Ok(Written::Occurs),
            Danger::May(on) if when != When::Last => return Ok(Written::Waits(on)),
            Danger::May(_) => return Ok(Written::Occurs),
            Danger::None => {}
        }
    }
    match check
        .rules
        .writing()
        .solve_proof(hole, &goal.parameters, &proof.steps, &proof.result)
    {
        Ok(Ok(())) => Ok(Written::Done),
        Ok(Err(Escape::Occurs)) => Ok(Written::Occurs),
        Ok(Err(Escape::Waits(on))) if on != hole => Ok(Written::Waits(on)),
        Ok(Err(_)) => Ok(Written::Refused),
        // A proof the rules refuse for what it waits on is not written
        // where the hole stands: the driver asks the decider of the head.
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "every stop but a wait is handed to `blame`, which names each"
        )]
        Err(refusal) => match Stop::from(refusal) {
            Stop::Waits(_) => Ok(Written::Refused),
            stop => Err(blame(check, stop, goal.at)),
        },
    }
}

/// The values a part of a proof names, as written: a hypothesis, a
/// member, a type. O(the part).
// tidy(ends): a part of a proof as written, a tree
fn mentioned(part: &ProofPart, values: &mut Vec<Value>) {
    let mut work = vec![part];
    while let Some(part) = work.pop() {
        match part {
            ProofPart::Value(value) => values.push(*value),
            ProofPart::Step(_) => {}
            ProofPart::Apply(callee, arguments) => {
                work.push(callee);
                work.extend(arguments);
            }
            ProofPart::Field(of, _) => work.push(of),
            ProofPart::Function { binders, body, .. } => {
                work.extend(binders.iter().map(|(_, type_, _)| type_));
                work.push(body);
            }
            ProofPart::FunctionType { binders, result } => {
                work.extend(binders.iter().map(|(_, type_, _)| type_));
                work.push(result);
            }
            ProofPart::Tuple(fields) => work.extend(fields),
            ProofPart::TupleType { binders } => {
                work.extend(binders.iter().map(|(_, type_, _)| type_));
            }
            ProofPart::Decided(decided) => {
                values.push(decided.goal.goal());
                values.extend(decided.goal.applied());
                values.extend(&decided.hypotheses);
            }
            ProofPart::Cast {
                from,
                to,
                proof,
                value,
            } => work.extend([&**from, &**to, &**proof, &**value]),
            ProofPart::NoBranch { scrutinee, motive } => {
                work.push(scrutinee);
                work.push(motive);
            }
            ProofPart::Sequence { steps, result } => {
                for step in steps {
                    work.push(&step.type_);
                    work.push(&step.value);
                }
                work.push(result);
            }
            ProofPart::Cases {
                motive,
                branches,
                over,
                ..
            } => {
                work.push(motive);
                if let Some(over) = over {
                    values.push(over.value);
                    work.extend(over.binders.iter().map(|(_, type_, _)| type_));
                    work.extend(&over.arguments);
                }
                for case in branches {
                    for step in &case.steps {
                        work.push(&step.type_);
                        work.push(&step.value);
                    }
                    work.push(&case.result);
                }
            }
        }
    }
}

/// The hypotheses of the scope a hole that waits keeps, to be decided
/// again from them where it was made (`luminus_checker_asking`, `unify.rs`, `in_own_scope`).
#[derive(Clone)]
pub(crate) struct Kept {
    hypotheses: Given,
}

/// A hole that waits on an unknown where `when` waits, keeping the
/// hypotheses of its scope where it waited first; the driver of stages
/// keeps the wait (`luminus_checker_tokens`, `stages.rs`, `stages`).
fn waits(
    searching: &mut crate::view::SearchKept,
    own: &Own,
    when: When,
    scope: Option<&[(Value, Value)]>,
    on: Unknown,
) -> Outcome {
    if when == When::Statement
        && on != own.unknown()
        && let Some(scope) = scope
    {
        searching
            .logs
            .kept_decisions
            .insert_absent(own.unknown(), || Kept {
                hypotheses: scope.into(),
            });
    }
    Outcome::Waits(on)
}

/// The error of a failure, where the hole stands. Where the checker
/// computes the part that owes a goal of arithmetic or of equality, the
/// part is stuck at the operation that owes it, and that is the one error
/// (`language/values.md`, Computing): LUS2029 and not the code of the
/// hole.
fn reported(
    check: &mut Searching<'_, '_>,
    hole: Unknown,
    at: Place,
    failure: Failure,
) -> luminus_checker_state::checker::Stop {
    let (code, section, message) = match failure {
        Failure::Refuted(Refutation {
            code,
            section,
            said,
            ..
        }) => (
            code,
            code.rules()[usize::from(section)],
            said.made(check.checker).0,
        ),
        Failure::Stopped(budget) => (
            Code::BudgetPassed,
            "errors.md#limits",
            luminus_checker_state::checker::passed("the search for this goal", budget),
        ),
    };
    let entry = luminus_checker_state::checker::unknowns(check.checker).get(hole);
    let computed = entry.is_some_and(|entry| entry.computed);
    // A binder a call leaves out stands where the call is written.
    let of_call = entry.is_some_and(|entry| {
        matches!(
            entry.role,
            luminus_checker_state::unknowns::Purpose::Binder { .. }
        )
    });
    // What an operation owes is a goal of arithmetic or of equality.
    let owed = matches!(
        code,
        Code::ArithmeticHoleFails
            | Code::ArithmeticHoleNotDecided
            | Code::DepthNotBelowLevel
            | Code::EqualityHoleFails
    );
    // A hole a part left to the stages says the part's error.
    match check.searching.logs.hole_fails.get(&hole).cloned() {
        Some(Failing::Cast(found, expected, section)) => {
            return luminus_checker_report::printer::mismatch(
                check.checker,
                found,
                expected,
                section,
                at,
            );
        }
        Some(Failing::Literal(type_)) => {
            // The literal is said where the walk stands in its statement.
            if let Some(node) = check.checker.here.node_in_work(at)
                && let Some(token) = check
                    .checker
                    .here
                    .statement()
                    .expression(node)
                    .literal()
                    .and_then(|(kind, token)| match kind {
                        luminus_reduced::LiteralKind::Number => Some(token),
                        luminus_reduced::LiteralKind::Float
                        | luminus_reduced::LiteralKind::String => None,
                    })
            {
                return crate::deciders::does_not_fit(check, node, token, type_, message);
            }
        }
        Some(Failing::Said(code, section, said)) => {
            return check.checker.error_found_by(code, section, at, said);
        }
        None => {}
    }
    if computed && owed {
        let written = check.checker.here.written(at);
        let call = match written.at {
            At::Node(node) if of_call => Some(luminus_checker_report::written::text(
                written.statement,
                node,
            )),
            At::Text(_) | At::Node(_) | At::First(_) | At::Before(_) => None,
        };
        let diagnostic = luminus_checker_report::usage::stuck(
            check.checker,
            at,
            "the checker computes this, and it is stuck at {name}: what the operation owes does not hold",
            luminus_checker_report::usage::Stopped::Operation(call),
        );
        check.checker.said.say(diagnostic);
        return luminus_checker_state::checker::Stop::Reported;
    }
    check.checker.error_found_by(code, section, at, message)
}

/// What a hole that a part left to the stages says where its decider
/// fails: the part's own error, in place of the decider's, since the
/// part stood for it while the hole waited.
#[derive(Clone)]
pub enum Failing {
    /// The fit of a literal at the type expected of it, whether or not
    /// the checker computes it (`luminus_checker`, `literals.rs`, `converted`): LUS2015.
    Literal(Value),
    /// The proof of a cast between two types, found and expected
    /// (`luminus_checker_tokens`, `proof_casts.rs`, `waiting_proof`): LUS2001 of them,
    /// in the section of the rule that asked the cast
    /// (`luminus_checker_state`, `CheckAsked`), Equal types where none
    /// of its own did.
    Cast(Value, Value, &'static str),
    /// What the part says, with the section of its rule (`luminus_checker`, `rows.rs`, the
    /// proof a `match` on a class of a quotient owes).
    Said(Code, &'static str, Message),
}

/// What a proof is to the hole it would stand in.
enum Danger {
    /// It holds the hole: the term would hold itself.
    Holds,
    /// It holds an unknown not solved yet whose scope goes on from the
    /// hole's, so that the hole may stand in its solution, as the name of
    /// a statement reserved in front of the call the hole is an argument
    /// of: known once that unknown is solved.
    May(Unknown),
    None,
}

/// What a proof is to a hole. O(the proof).
fn danger(check: &mut luminus_rules::Check<'_>, proof: Value, hole: Unknown) -> Stopping<Danger> {
    let held = check.converting().unknowns_left(proof)?;
    if held.contains(&hole) {
        return Ok(Danger::Holds);
    }
    Ok(
        match held.iter().find(|&&met| check.scope_within(hole, met)) {
            Some(&on) => Danger::May(on),
            None => Danger::None,
        },
    )
}

/// The sign and the words of a number as written.
pub fn read(check: &Checker<'_>, literal: Literal) -> (bool, Vec<u32>) {
    check.here.statement().number(literal)
}

/// LUS2015: a literal whose fit failed (`language/values.md`, Literals).
/// At a type of a closed sign and width the message names the type and
/// its range; at another it is what the hole read, `failed`.
// tidy(drops_error): the words of LUS2015: a type whose numbers wait is not named with its range
fn does_not_fit(
    check: &mut Searching<'_, '_>,
    node: Node,
    written: Literal,
    type_: Value,
    failed: Message,
) -> Stop {
    let literal = check.checker.here.statement().digits(written).to_owned();
    let closed = match check.checker.rules.converting().numeric(type_) {
        Ok(Numeric::Fixed {
            signed: Some(signed),
            bits: Some(bits),
        }) => Some((signed, bits)),
        _ => None,
    };
    let Some((signed, bits)) = closed else {
        let type_ = luminus_checker_report::printer::printed(check.checker, type_);
        let (negative, words) = read(check.checker, written);
        if !fits_a_word(negative, &words) {
            return check.checker.error(
                Code::IntegerLiteralDoesNotFit,
                at_node(node),
                Message::new(
                    "`{literal}` is no value of `{type}`: no integer type holds a number of more than 64 bits",
                )
                .with("literal", Named::Text(literal))
                .with("type", Named::Text(type_)),
            );
        }
        let message = failed
            .with("literal", Named::Text(literal))
            .with("type", Named::Text(type_))
            .reworded(
                "`{literal}` is no value of `{type}`: `{goal}` fails where {values}; the hypotheses read are {hypotheses}",
            );
        return check
            .checker
            .error(Code::IntegerLiteralDoesNotFit, at_node(node), message);
    };
    let power = |bits: u32| natural::shifted_left(&[1], u64::from(bits));
    let below = |number: Vec<u32>| natural::difference(&number, &[1]).unwrap_or_default();
    let (lowest, highest) = if signed {
        let half = power(bits.saturating_sub(1));
        (
            format!("-{}", natural::to_decimal(&half)),
            natural::to_decimal(&below(half)),
        )
    } else {
        ("0".to_owned(), natural::to_decimal(&below(power(bits))))
    };
    let type_ = luminus_checker_report::printer::printed(check.checker, type_);
    check.checker.error(
        Code::IntegerLiteralDoesNotFit,
        at_node(node),
        Message::new("`{literal}` is no value of `{type}`, whose values are {lowest} to {highest}")
            .with("literal", Named::Text(literal))
            .with("type", Named::Text(type_))
            .with("lowest", Named::Text(lowest))
            .with("highest", Named::Text(highest)),
    )
}

/// Whether a number is a value of `u64`, or of `i64` below zero: of
/// some integer type.
pub fn fits_a_word(negative: bool, words: &[u32]) -> bool {
    if negative {
        natural::difference(words, &[1]).is_some_and(|below| natural::bits(&below) < 64)
    } else {
        natural::bits(words) <= 64
    }
}
