//! What a decider answers of a goal (`language/proofs.md`, Decided
//! holes): the proof, a failure, not a goal of its own, or the unknown
//! its goal waits on (`Answer`). A decider solves no unknown, reports no
//! error and keeps no wait: the driver does each of those once, for
//! every decider (`driver.rs`).
//!
//! **A proof is parts** (`Proof`): steps, each a statement of one
//! sequence, and the value of the sequence; the driver writes it once,
//! at the hole. **A failure** is a refutation or a budget spent
//! (`Failure`). A refutation keeps the values its message names and
//! writes none of them (`Said`): a question asked quietly fails far more
//! often than a hole is reported, and its asker reads no message. What a
//! goal asked quietly gave is its proof or what its asker keeps of why
//! there is none (`Quietly`).
//!
//! Time: O(1) to keep an answer; the steps of a proof placed after
//! others O(the steps); a message made prints the values it names.
//! Space: the proof.

use luminus_checker_state::checker::Checker;

use luminus_diagnostics::{Code, Message};
use luminus_rules::terms::Unknown;
use luminus_rules::{Budget, DecidedPart, ProofPart, ProofStep, Value};

use crate::goal::Split;
use luminus_checker_state::checker::Answered as _;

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
pub enum Answer {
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
#[derive(Clone)]
pub struct Proof {
    pub steps: Vec<ProofStep>,
    pub result: ProofPart,
}

/// What a condition of a rule was found to be, as the search keeps it
/// (`conditions_kept.rs`).
#[derive(Clone)]
pub enum ConditionAnswer {
    /// Proved, by this proof.
    Proved(Proof),
    /// Its negation proved: the rule does not hold there.
    Refuted,
}

impl Proof {
    /// A value the rules typed, as the proof.
    pub fn value(value: Value) -> Self {
        Self {
            steps: Vec::new(),
            result: ProofPart::Value(value),
        }
    }

    /// A decided term: its goal, closed (`Check::closed_goal`), the
    /// hypotheses it names, at the types the goal holds, and the words of
    /// its certificate.
    pub fn decided(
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
    pub fn placed(self, steps: &mut Vec<ProofStep>) -> ProofPart {
        let offset = steps.len();
        steps_placed(self.steps, steps);
        let mut result = self.result;
        moved(&mut result, offset);
        result
    }
}

/// Steps written apart placed after those of a proof: each mention of
/// one of them moved by where they now begin. O(the steps).
pub fn steps_placed(written: Vec<ProofStep>, steps: &mut Vec<ProofStep>) {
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
pub enum Failure {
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
    /// Where a value it read is stuck on a member that failed, the
    /// evidence that the error was said: the failure rests on it, and the
    /// hole says none of its own (`rests_on_failure`).
    failed: Option<luminus_rules::terms::Failed>,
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
pub enum Said {
    /// The message made, and the values it fails under as a clause of a
    /// message shows them, where it has some.
    Made(Message, String),
    /// A counterexample of arithmetic (`decided.rs`).
    Counterexample(Box<crate::said::Counterexample>),
    /// Two terms the equations in scope do not prove equal
    /// (`equality/`).
    NotEqual(crate::said::NotEqual),
    /// A part of a type of which a judgment does not hold
    /// (`judgment.rs`).
    Judged(crate::said::Judged),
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
    /// The values read that wait on what the decider cannot see into,
    /// and the splits it names: where cases looks first (`cases.rs`).
    pub fn read_and_splits(&self) -> (&[Value], &[Split]) {
        (&self.read, &self.splits)
    }

    /// Names more splits for cases to take first (`cases.rs`).
    pub fn add_splits(&mut self, splits: impl IntoIterator<Item = Split>) {
        self.splits.extend(splits);
    }

    /// Where a value it read is stuck on a member that failed, the
    /// evidence that its error was said: the refutation rests on it, and
    /// whoever would say it says nothing (`language/errors.md`, What a
    /// run reports), as rustc takes a type that references an error. Read
    /// once, by the driver, where the refutation is found. O(the values
    /// read).
    pub fn rests_on_failure(
        &mut self,
        stuck: impl FnMut(Value) -> Option<luminus_rules::terms::Failed>,
    ) {
        self.failed = self.read.iter().copied().find_map(stuck);
    }

    /// The evidence that it rests on a member that failed
    /// (`rests_on_failure`).
    pub fn failed(&self) -> Option<luminus_rules::terms::Failed> {
        self.failed
    }

    /// Names more hypotheses among those read, where its message names
    /// the hypotheses read: the types of hypotheses whose cases were
    /// read and did not prove the goal (`cases.rs`). Each once.
    pub fn read_also(&mut self, hypotheses: impl IntoIterator<Item = Value>) {
        if let Said::Counterexample(counterexample) = &mut self.said {
            counterexample.read_also(hypotheses);
        }
    }

    /// What the error of the hole says: its code, the section of its rule
    /// and its message, made here (`Said`).
    pub fn reported(self, check: &mut Checker<'_>) -> (Code, &'static str, Message) {
        (
            self.code,
            self.code.rules()[usize::from(self.section)],
            self.said.made(check).0,
        )
    }

    /// The types of the hypotheses the decider read, where it says which:
    /// those of a counterexample of arithmetic. None where it does not.
    pub fn hypotheses_read(&self) -> Option<&[Value]> {
        match &self.said {
            Said::Counterexample(counterexample) => Some(counterexample.hypotheses()),
            Said::Made(..) | Said::NotEqual(_) | Said::Judged(_) => None,
        }
    }

    /// Whether it read values that wait on what the decider cannot see
    /// into (`read`): a reading that a split may read again otherwise.
    pub fn at_atoms(&self) -> bool {
        !self.read.is_empty()
    }

    /// Whether its message names no values it fails under: two terms
    /// not proved equal, a part of a type, a message made with none.
    pub fn names_no_values(&self) -> bool {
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
    pub fn said(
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
    pub fn restated(self, as_: Failure) -> Failure {
        match as_ {
            Failure::Refuted(said) => Failure::Refuted(Self {
                read: self.read,
                splits: self.splits,
                failed: self.failed.or(said.failed),
                ..said
            }),
            stopped @ Failure::Stopped(_) => stopped,
        }
    }
}

/// A failure out of an attempt given up: what it says, made before the
/// attempt is given up, and nothing it read or named, which may be values
/// the attempt made.
pub enum GivenUp {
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
                failed: None,
            }),
            GivenUp::Stopped(budget) => Self::Stopped(budget),
        }
    }
}

/// An answer out of an attempt given up: a proof made in it is gone with
/// it, and a failure keeps what it says (`GivenUp`). Its wait is an
/// `Answer`'s, weighed by the driver as that one is.
// tidy(keeps_wait): an `Answer` out of an attempt given up, weighed as that one is
pub enum Unproved {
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
    // tidy(waits carried): passes: a wait passes up as `Unproved`
    pub fn unproved(self, check: &mut Checker<'_>) -> Unproved {
        match self {
            Answer::Proved(_) | Answer::NotMine => Unproved::NotMine,
            Answer::Waits(on) => Unproved::Waits(on),
            Answer::Fails(failure) => Unproved::Fails(failure.given_up(check)),
        }
    }

    /// The answer with the message of a refutation made where the walk
    /// stands: before a probe it was found under is taken back, where
    /// the values it names print otherwise (`Said`).
    // tidy(waits carried): passes: a wait passes up unchanged
    pub fn said_here(self, check: &mut Checker<'_>) -> Self {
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
    // tidy(waits carried): passes: a wait passes up unchanged
    pub fn of_branch(self, check: &mut Checker<'_>) -> Self {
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
    // tidy(waits carried): passes: a wait passes up as `Answer`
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
    pub fn refuted(code: Code, section: &'static str, message: Message) -> Self {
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
    pub fn refuted_by(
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
            failed: None,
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

/// The answer of two deciders asked in turn of one goal, the second where
/// the first did not prove it: a proof, then a budget spent, then the
/// failure of the first, which read the goal, then the second's answer.
/// The splits the second names are kept with the first's failure.
pub fn first_failure(first: Answer, second: Answer) -> Answer {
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
