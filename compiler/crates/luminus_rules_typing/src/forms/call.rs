//! The rule of a call, and of a tuple, as a value its driver advances.
//!
//! **A rule as a value.** A rule of typing whose premises depend on the
//! premises before them is a value, as in Andromeda's nucleus, where
//! `rule_application` holds the boundary of the next premise and the
//! rest of the rule (`lib/nucleus/form_rule.ml`). `Check::call` gives the
//! rule of a call, and `Check::tuple` that of a tuple, as its first step:
//! a `CallStep`, which says what the rule asks next. The driver walks
//! that part its own way and gives it; the rule checks it and answers
//! its next step. The rule keeps the order of its steps and its checks,
//! and calls nothing of its driver: no closure crosses into it, and it
//! hands nothing to its run in the middle of its steps.
//!
//! **What a step answers** (`CallStep`):
//!
//! - `Asks`: the argument of a binder (`Asking::parameter`: its type
//!   under the arguments before it, its mark, its default). The rule
//!   entered the position of the binder for the count of uses before it
//!   answers, so the driver walks the part there, then gives it
//!   (`Asking::answer`) or gives it last (`Asking::answer_last`). Before
//!   it does, it may read the result under the arguments given so far,
//!   with an unknown made ahead for each binder left out that it names
//!   (`result_before`): what the place of a call meets before its
//!   entries are checked.
//! - `OthersWalked`: each argument given in its turn is walked, and
//!   those given last are asked next. What must stand before them the
//!   driver does now, in no position of a binder (the checker's search
//!   for tokens writes its moves in front there), then goes on
//!   (`OthersWalked::go_on`).
//! - `AsksAgain`: a binder given last, at its type under what is given
//!   then (`AskingAgain::answer`), which cannot be given last again.
//! - `Waits`: a comparison of the step is blocked (`Waiting`,
//!   `undecided.rs`), with the pairs conversion could not decide and the
//!   two types. The step has done nothing it must undo: the part is
//!   held, not taken. The driver solves what it can from the pairs, the
//!   rules ask them again (`Waiting::answered`), owing the comparison
//!   where some are still blocked (`owed.rs`), and the rule goes on from
//!   that step; nothing walked is walked again.
//! - `Typed`: the call, typed, and its node written.
//!
//! A refusal is the error of the method that advances (`Refusal`); a
//! read that waits on an unknown, as the class of the type of a binder,
//! is `Refusal::Stuck`, and the driver gives up the call there, as it
//! gives up any part.
//!
//! **The order is in the types.** Each value is taken by the method that
//! advances it, which gives the next: a part is given only where a step
//! asks it, and once, a binder is given last only in its turn, and the
//! typed call comes only from the last step. A value holds no borrow, so
//! the driver holds it on its own stack between two steps, or keeps it
//! where it keeps a step that waits and takes it up later. It adds no
//! depth: a call inside an argument nests as the term nests, through
//! `Check::nested` where the driver walks the argument, and each step
//! returns to the driver's loop. The driver of a finished term is
//! `infer_application` and `check_tuple` (`walk.rs`), the
//! checker's `call::driven` (`luminus_checker`).
//!
//! **The pattern, for every rule that is a value.** What the call shows
//! holds of each such rule, and so does this:
//!
//! - A rule whose every premise is a part has one step, `PartStep`
//!   (`parts.rs`): its state is an enum of where it stands, each variant
//!   holding the parts given before it, which says which part it asks
//!   and takes it.
//! - A question that always comes at one place, first or after one
//!   answer, is a struct the method before it answers, not a variant:
//!   `AskingMotive` first, and the default of a binder after its type
//!   (`AskingDefault`, `binders.rs`). Two rules whose steps are the same
//!   share them through a type parameter that names the rule, which says
//!   what differs and what the rule ends with (`SplitKind`: a `match`
//!   and a statement that takes a value apart, `matching.rs`; `Closing`:
//!   a function type, which asks its result, and a tuple type).
//! - A step that takes its part in more than one form has a method for
//!   each (`Asking::answer` and `answer_last`; a binder of a function
//!   `answer_written` or `answer_stated`). A rule whose parts are given where it begins
//!   asks none of them (`function_of` takes its binders from the term of
//!   its type).
//! - What a rule puts in force for a part, as the refinement of a
//!   branch, the step that asks the part holds while the driver walks
//!   it, and the answer ends: a part is given only under what its own
//!   step put in force, and nothing outlives its step. So does a binder
//!   the writer opens: it stays open in the rule across the driver's
//!   walk of what stands under it, and closes in the rule's last step.
//! - A step that asks a part carries what the rule bound since the step
//!   before (`AskingBinder::bound`, `AskingFunctionBinder::entered`),
//!   which the driver brings into its scope before it walks the part;
//!   what is bound after the last part asked is told to no one.
//! - A structure of the driver that a rule writes into, as a sequence,
//!   is an argument of each step that writes it; the rule holds none. The
//!   comparison of a part comes in the step before the one that writes
//!   it (`Binding::answer`, then `Valued::bound`), so a step that waits
//!   holds none of it, and a sequence stays a loop over one frame.
//! - A refusal carries what the driver says of it, as the constructor
//!   that has no branch (`Wrong::MissingBranch`).
//! - A step waits where it compares the type of a part with what it
//!   asks of it (`has_type_or_waits`, or a type that is to fit the
//!   part's, `fit_or_waits`). A step that compares one part answers
//!   `Next`, the step after it or that it waits; a rule of several steps
//!   has a variant that waits among them. What a comparison refused once
//!   the driver answered comes to is the rule's (`GoesOn::refused`): the
//!   refusal, as where conversion refuses at once, but the part given
//!   back for whoever casts where it was found where a type is asked
//!   (`Check::checked`), and what the rule holds open ended first
//!   (`sequence_ends`). What a rule checks of a type it read off a part
//!   against what it derives of its own values (a hypothesis a branch
//!   states, the equality a proof is of, the cell of a field) is
//!   conversion alone (`Check::fits_alone`): such a type is written from
//!   what the rule gives, so the check solves nothing, and where it is
//!   blocked the rule cannot go on (`Refusal::Stuck`).
//! - A part that stands where nothing is counted and is asked more than
//!   once, as the family of a cast, the driver holds and gives again
//!   (`Check::again`).
//! - A question asked before a rule that needs what only the driver
//!   knows walks once and asks it as a step (`GivenLast`: which binders
//!   left out the driver searches for).
//! - A step dropped after a refusal leaves what it entered: whoever goes
//!   on after a refusal gives the attempt up to its checkpoint, which
//!   takes back where the writer stood too (`luminus_checker`,
//!   `give_up`), and a statement that failed leaves nothing past itself.
//!
//! **The rule of a call.** The type of the function is a function type
//! of `count` binders, each argument has the type of its binder under the
//! arguments before it, and the call has the result type under them all.
//! The rule asks every argument and searches for none: each binder comes
//! with its default, as a value under the arguments before it, so that a
//! driver which reads a source that leaves the binder out has what to
//! answer. Each argument stands where its binder holds it: erased for a
//! binder held `ghost` and for every binder of an erased function, and
//! copied for one held `free`. A call of a function, not of a constructor
//! or of a former, has a verdict (`action.rs`): one that is no term
//! stands in no erased position, and gives a new value, which a statement
//! names (rule 6 of Rules). So the function and each argument hold no
//! such call themselves. A tuple is the same rule at a tuple type, each
//! field a binder.
//!
//! **Given last.** A driver may give a binder last: the rule gives the
//! binders after it a variable that stands for it, which `answer_last`
//! answers, walks the others, then asks each binder given last again, in
//! a position of its binder, at its type under what is given then, in a
//! telescope of its own, and asks each binder given in its turn at its
//! type again. So what a later argument bound in front of the statement
//! stands before a token left out and the binders its type reads, as the
//! walk of a finished term of the finished term has it. A written entry
//! that cannot begin without its type, whose type is a binder the call
//! leaves out that an entry after it reads, is given last so too: what
//! the entries after it fix is known where it is read, and, its driver
//! saying nothing in it runs, it is a term over
//! names in scope (`language/syntax.md`, Unification: what reads an
//! unknown "is read once it is fixed, as where it stands"), as Lean
//! postpones an anonymous constructor whose type expected is a
//! metavariable (`Elab/BuiltinNotation.lean`). Such an entry whose type
//! reads a binder given last is given last too, as Lean's `elabAsElim`
//! postpones the minor premises, whose types read the motive found after
//! them (`Elab/App.lean`, `postponeElabTerm`): read in its turn, it would
//! keep that binder in its turn, made before the moves of the token that
//! fixes it, whose values it could then not hold. Which binders a driver may
//! give last is `Check::given_last`; none the call computes (a key of a
//! call that is compiled), which has no variable to stand for it, and no
//! proposition for being read by one given last: a type reads a proof for
//! nothing but that it is one, so the driver answers it in its turn
//! (`language/syntax.md`, A proposition left out).
//!
//! Time: O(1) for each binder beside the class of its type and the
//! comparison of the part's type with it; where a binder is given last,
//! a telescope again, each type asked again. Space: the parts and the
//! values given, one slot for each binder.

use crate::kernel::readback::shape::ShapeForRules;
use crate::kernel::typed::TypedForRules;
use crate::kernel::typed::TypedPartsForRules;
use crate::kernel::types::TypesForRules;
use luminus_rules_conversion::checked::{Builds, ComputedArgument};
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::CallsForRules;
use luminus_rules_conversion::rules_only::CheckedForRules;
use luminus_rules_conversion::rules_only::EqualityForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::weak_head::SettledHead;
use luminus_rules_use_count::layer::{HoldsCountKept, HoldsCounting, ReadsCountKept};
use luminus_rules_use_count::rules_only::ActionForRules;
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_rules_use_count::rules_only::LogReadsForRules;
use luminus_rules_use_count::rules_only::LooksForRules;
use luminus_terms::{Class, Inferable, Kind, Known, Term};

use crate::kernel::layer::Typing;
use crate::kernel::readback::shape::DefaultShape;
use crate::kernel::steps::in_attempt::InAttempt;
use crate::kernel::steps::waiting::Compared;
use crate::kernel::steps::waiting::GoesOn;
use crate::kernel::steps::waiting::Waiting;
use crate::kernel::termination::holds::Holding;
use crate::kernel::typed::{Expected, Typed};
use crate::value::Value;
use luminus_rules_block_in_work::builder::Fresh;
use luminus_rules_block_in_work::entries::Leaned;
use luminus_rules_block_in_work::entries::Verdict;
use luminus_rules_block_in_work::run::FaultKind;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::Spot;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::class::Held;
use luminus_rules_conversion::telescope::Record;
use luminus_rules_conversion::telescope::Telescope;
use luminus_rules_use_count::log::{
    Computes, Entry, Given, Obligation, Raised, Subject, SubjectKind,
};

/// A binder of a call, of a constructor or of a tuple, as its rule asks
/// the driver for its argument.
#[derive(Clone, Copy, Debug)]
pub struct Parameter {
    /// Its number among the binders the rule asks for.
    pub position: usize,
    /// Its type, under the arguments before it: the type the rule asks
    /// the argument at.
    pub expected: Expected,
    pub mark: Option<Class>,
    /// Whether the callee is erased, so that every binder is held
    /// `ghost`.
    pub erased: bool,
    /// What a call that leaves it out gets, a given default as its value
    /// under the arguments before it. A driver that is shown every
    /// argument does not read it.
    pub default: DefaultShape,
    /// Whether the rule asks it again, once every other argument is
    /// walked, where the driver gave it last in its turn.
    pub last: bool,
}

/// What the rule of a call or of a tuple answers to a step: what it asks
/// next, or the call typed. Each value is advanced by its own method,
/// which takes it (the top of this module).
#[must_use]
pub enum CallStep {
    /// The argument of a binder, in its turn.
    Asks(InAttempt<Asking>),
    /// Each argument given in its turn is walked; those given last are
    /// asked next.
    OthersWalked(InAttempt<OthersWalked>),
    /// A binder given last, asked again.
    AsksAgain(InAttempt<AskingAgain>),
    /// A comparison of the step is blocked: boxed, since it is rare and
    /// the other steps are moved at each step.
    Waits(Box<Waiting<CallWaits>>),
    /// The call, typed.
    Typed(Typed),
}

/// The rule of a call or of a tuple in work, between two steps. Only the
/// rule makes one and advances it. It is one box for the call: a step
/// moves it for the price of an address, where moved whole it would be
/// some five hundred bytes copied at each step. With the one vector of
/// its parts and their values, a call allocates two blocks beside what
/// its callee asks.
pub struct Call {
    node: Fresh,
    ends: Ends,
    telescope: Telescope,
    /// Whether every argument stands erased: the callee is.
    erased: bool,
    builds: Option<Builds>,
    to: Given,
    /// How many binders it asks for, how many were given before, and
    /// how many of them are parameters of the former of a constructor.
    count: usize,
    first: usize,
    parameters: usize,
    /// The binder of a `Frame` of a call of `end_cell`.
    frame_binder: Option<usize>,
    /// What each binder was given: its part, none for one given last
    /// until it is asked again, and its value, a variable for one given
    /// last.
    arguments: Vec<GivenTo>,
    /// What each field of a value built holds that may not end.
    held: Vec<Option<Box<Holding>>>,
    /// Each binder given last, as it was asked, and whether it stands
    /// erased.
    last: Vec<(usize, Parameter, bool)>,
    at: At,
}

/// What a binder was given: its part, and its value.
type GivenTo = (Option<Typed>, Value);

/// Where the rule of a call stands.
enum At {
    /// The binder of that position is asked next, in its turn.
    InTurn(usize),
    /// The binders are asked again under what is given last: the
    /// telescope of its own, the position, and how many of those given
    /// last were asked again.
    Again {
        real: Telescope,
        position: usize,
        asked: usize,
    },
}

/// A binder of a call asked of its driver, where its argument stands,
/// and, for a key, where its constant standing was entered.
type Begun = (Parameter, Raised, Option<Entry>);

/// What a call or a tuple ends with.
enum Ends {
    /// A call: the function, what it holds that may not end, and, for a
    /// call of what builds no value, what its verdict reads.
    Call {
        function: Typed<Inferable>,
        holding: Option<Box<Holding>>,
        callee: Option<Box<Function>>,
    },
    /// A tuple at the type expected.
    Tuple { expected: Value },
}

/// What is called, read before its arguments: the binders of its type,
/// the mention of a member of an open cycle it is, what it builds a value
/// with where it does, and the callee as written.
struct Called {
    telescope: Telescope,
    kind: Kind,
    in_cycle: Option<usize>,
    builds: Option<Builds>,
    callee: Callee,
}

/// The callee of a call as written, forced and its definitions not
/// opened, as its one maker reads it (`Typing::callee_of`): its head is
/// what it is, or it is an unknown not solved yet at a call of kind
/// `Erased`, where nothing runs. An unknown at a call of any other kind
/// waits, so no reader of a callee that runs is handed one: each reader
/// says by this type what it answers of the erased one, and why.
#[derive(Clone, Copy)]
pub(crate) enum Callee {
    /// Its head is what it is (`settled_forced`).
    Known(
        luminus_rules_conversion::weak_head::Settled<luminus_rules_conversion::weak_head::Forced>,
    ),
    /// An unknown not solved yet, the callee of a call of kind `Erased`:
    /// a field a later field's type reads, left to its default, which
    /// the end of the statement gives, or a function an operation owes
    /// at a type the table of instances fills there.
    ///
    /// It is some function value of its type, as a binder
    /// `F: function (X: Type) -> Type` applied as `F(u8)` is, and the
    /// rule is right for it whatever is put for it later, a former
    /// among them. So each reader answers of it what it answers of a
    /// local of a function type. Two things a solution may be that a
    /// local cannot are handled apart: a member of the cycle of calls in
    /// work, whose mention the solution's writing logs (`solve_to`), so
    /// `callee_in_cycle` finds no call here; and `held`, which
    /// `held_in_hand` keeps and asks once the statement's entries are
    /// filled (`take_mentions`).
    ErasedUnknown,
}

/// What the rule of a call of what is no constructor and no former keeps
/// for its verdict and for the count, from its callee on.
struct Function {
    /// Where the call begins, not where its arguments end.
    place: Spot,
    called: Value,
    function_type: Value,
    in_cycle: Option<usize>,
    kind: Kind,
    verdict: Verdict,
    runs_action: bool,
    /// The members the verdict leans on, of the callee and of the
    /// arguments.
    members: Vec<Leaned>,
    /// The binders the type calls through, and the keys.
    called_through: Vec<u32>,
    /// Whether the call is of a tracked function where nothing runs: a
    /// look (`looks.rs`), or no term.
    looks: bool,
    /// Where its arguments begin in the log: the value of a call the
    /// checker runs reads them.
    arguments_begin: Entry,
}

/// The rule asks the argument of a binder in its turn: the position of
/// the binder is entered.
#[must_use]
pub struct Asking {
    call: Box<Call>,
    parameter: Parameter,
    raised: Raised,
    /// Where the constant standing of a key was entered.
    computed: Option<Entry>,
    /// Whether the argument stands erased.
    erased: bool,
}

/// The result of a call as the binder asked stands to it
/// (`InAttempt::<Asking>::result_before`).
#[derive(Clone, Debug)]
pub enum Ahead {
    /// The result, which names no binder from the one asked on but
    /// through the unknowns made ahead of their turn, by position.
    Result {
        result: Value,
        made: Vec<(usize, crate::kernel::readback::writes::MadeAhead)>,
    },
    /// The positions of the binders with an entry written that the
    /// result reaches, in order.
    Names(Vec<usize>),
}

/// The rule asks a binder given last again: its position is entered.
#[must_use]
pub struct AskingAgain {
    call: Box<Call>,
    parameter: Parameter,
    raised: Raised,
}

/// Each argument given in its turn is walked; the rule asks those given
/// last next.
#[must_use]
pub struct OthersWalked {
    call: Box<Call>,
}

/// Where the rule of a call stopped at a comparison that is blocked.
pub enum CallWaits {
    /// The part given in its turn, at the type of its binder.
    Given(Asking, Typed),
    /// The part of a binder given last.
    GivenAgain(AskingAgain, Typed),
    /// A part given in its turn at its binder's type under what is given
    /// last.
    Again(Box<Call>),
}

impl Asking {
    /// The binder it asks for.
    pub fn parameter(&self) -> Parameter {
        self.parameter
    }
}

impl<'s> InAttempt<Asking> {
    /// The result of the call under the arguments given before this
    /// binder: what the place of a call meets before the entries from
    /// this binder on are checked (`language/proofs.md`, Equal types).
    /// `written` says, by position, which binders have an entry written.
    /// The binders left are read over a telescope of their own, each a
    /// new variable; the result met is the result where the binders it
    /// names, and those their types read in turn, are each a new unknown
    /// of its type, made ahead of its turn (`Ahead::Result`), which the
    /// driver gives in its turn. Where these reach a binder with an entry
    /// written, the positions of those it reaches (`Ahead::Names`); none
    /// for a tuple. O(the binders left squared times the walk of a
    /// type).
    ///
    /// # Errors
    ///
    /// `Misplaced` where the attempt the step was made in was given up,
    /// and the bound of the check.
    pub fn result_before(
        &self,
        check: &mut Typing<'_, 's>,
        written: &[bool],
    ) -> Result<Option<Ahead>, Wrong> {
        let asking = self.read(&*check.work)?;
        let call = &asking.call;
        let (Ends::Call { function, .. }, At::InTurn(_)) = (&call.ends, &call.at) else {
            return Ok(None);
        };
        let function = check.value(function)?;
        let position = asking.parameter.position;
        let mut ahead = check.telescope_anew(&call.telescope)?;
        let mut binders = Vec::new();
        let mut types = Vec::new();
        while ahead.given() < ahead.count() {
            types.push(check.converting().parameter(&ahead)?);
            binders.push(check.converting().bind(&mut ahead)?);
        }
        let Some(result) = Self::result_read(check, function, &ahead)? else {
            return Ok(None);
        };
        // An unknown in the result was made before the binders left, so
        // no solution of it names one: what is named is what is written.
        let mut named = vec![false; binders.len()];
        for (at, binder) in binders.iter().enumerate() {
            named[at] = check
                .converting()
                .names_any_through(result, &[*binder], &[])?;
        }
        // The binders the types of those named read, from the last on.
        for at in (0..binders.len()).rev() {
            if !named[at] {
                continue;
            }
            for before in 0..at {
                if !named[before]
                    && check
                        .converting()
                        .names_any_through(types[at], &[binders[before]], &[])?
                {
                    named[before] = true;
                }
            }
        }
        let written_at = |at: usize| written.get(position + at).copied().unwrap_or(false);
        let reached: Vec<usize> = (0..binders.len())
            .filter(|&at| named[at] && written_at(at))
            .map(|at| position + at)
            .collect();
        if !reached.is_empty() {
            return Ok(Some(Ahead::Names(reached)));
        }
        if !named.contains(&true) {
            return Ok(Some(Ahead::Result {
                result,
                made: Vec::new(),
            }));
        }
        // Again, each binder reached an unknown of its type, which reads
        // only the arguments given and the unknowns before it.
        let mut ahead = check.telescope_anew(&call.telescope)?;
        let mut made = Vec::new();
        for reached in named {
            let at = ahead.given() - call.telescope.given();
            if !reached {
                check.converting().bind(&mut ahead)?;
                continue;
            }
            let type_ = check.converting().parameter(&ahead)?;
            let unknown = check.hole_ahead(type_)?;
            check.converting().give(&mut ahead, unknown.value())?;
            made.push((position + at as usize, unknown));
        }
        let Some(result) = Self::result_read(check, function, &ahead)? else {
            return Ok(None);
        };
        Ok(Some(Ahead::Result { result, made }))
    }

    /// The type of the call, read where the rule reads it: `outer` is of
    /// the record its `field` is a field of, which no variable is, so
    /// where that binder is still ahead there is no result to meet; nor
    /// where the result waits on an unknown. Any other refusal is the
    /// rule's to say where it types the call.
    fn result_read(
        check: &mut Typing<'_, 's>,
        function: Value,
        ahead: &Telescope,
    ) -> Result<Option<Value>, Wrong> {
        match check.converting().call_result(function, ahead) {
            Ok(result) => Ok(Some(result)),
            Err(Refusal::Wrong(Wrong::NotAFieldAddress) | Refusal::Stuck(_)) => Ok(None),
            Err(refusal) => Err(refusal.where_nothing_waits()),
        }
    }

    /// The argument, walked in the position the rule entered for it. Its
    /// type is asked to be the binder's.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`, `NewValueInsideExpression`, and what the
    /// class of the binder waits on.
    pub fn answer(self, check: &mut Typing<'_, 's>, part: Typed) -> Rule<CallStep> {
        let asking = self.taken(&*check.work)?;
        let expected = asking.parameter.expected;
        check.asked_at(expected)?;
        if part.type_() != expected.type_() {
            let compared = check.has_type_or_waits(part.type_(), expected.type_(), |check| {
                check.value(&part).map_err(Refusal::from)
            })?;
            if let Compared::Waits(blocked, comparison) = compared {
                let waits = CallWaits::Given(asking, part);
                return Ok(CallStep::Waits(Box::new(Waiting::new(
                    waits, blocked, comparison,
                ))));
            }
        }
        asking.taken(check, part)
    }

    /// The binder is given last: the binders after it read the variable
    /// that stands for it, which is answered beside the next step, until
    /// the rule asks it again once the others are walked.
    ///
    /// # Errors
    ///
    /// `Malformed` for a binder the call computes, and what the class of
    /// the binder waits on.
    pub fn answer_last(
        self,
        check: &mut Typing<'_, 's>,
    ) -> Rule<(CallStep, luminus_values::value::Local)> {
        let Asking {
            mut call,
            parameter,
            raised,
            computed,
            erased,
        } = self.taken(&*check.work)?;
        if computed.is_some() {
            return Err(Wrong::malformed().into());
        }
        let expected = parameter.expected.type_();
        let variable = check.new_variable(expected);
        let value = Value::from(variable);
        check.argument_ends(raised)?;
        call.given_to(check, parameter.position, parameter.mark, expected, value)?;
        if let Some(Builds::Constructor { .. }) = call.builds {
            call.held.push(None);
        }
        check.converting().give(&mut call.telescope, value)?;
        call.last.push((parameter.position, parameter, erased));
        call.arguments.push((None, value));
        call.at = At::InTurn(parameter.position + 1);
        Ok((call.next_in_turn(check)?, variable))
    }
}

impl<'s> Asking {
    /// The part, once its type is the binder's: taken where it stands,
    /// and its value given to the binder.
    fn taken(self, check: &mut Typing<'_, 's>, mut part: Typed) -> Rule<CallStep> {
        let Self {
            mut call,
            parameter,
            raised,
            computed,
            ..
        } = self;
        let (position, expected) = (parameter.position, parameter.expected.type_());
        // What a field holds that may not end is the value's, under the
        // field; an argument of a former stands (`holds.rs`).
        let holding = match call.builds {
            Some(_) => part.holding_taken(),
            None => None,
        };
        check.take_frame(&part, call.frame_binder == Some(call.first + position))?;
        let value = check.value(&part)?;
        if let Some(Builds::Constructor { .. }) = call.builds {
            call.held.push(holding);
        }
        if let Some(entry) = computed {
            check.count_kept_mut().constant_ends(entry, value, expected);
        }
        check.argument_ends(raised)?;
        call.given_to(check, position, parameter.mark, expected, value)?;
        if parameter.mark == Some(Class::Linear) {
            check
                .counting()
                .oblige(Obligation::InProgram { type_: expected })?;
        }
        check.converting().give(&mut call.telescope, value)?;
        call.arguments.push((Some(part), value));
        call.at = At::InTurn(position + 1);
        call.next_in_turn(check)
    }
}

impl<'s> InAttempt<OthersWalked> {
    /// Goes on to the binders given last, once what must stand before
    /// them is done.
    ///
    /// # Errors
    ///
    /// What the class of a binder waits on, and a comparison refused.
    pub fn go_on(self, check: &mut Typing<'_, 's>) -> Rule<CallStep> {
        let mut call = self.taken(&*check.work)?.call;
        // The types are asked again under what is given last, over a
        // telescope given what the call's was given when it began.
        let real = check.telescope_from(&call.telescope, call.first as u32)?;
        call.at = At::Again {
            real,
            position: 0,
            asked: 0,
        };
        call.next_again(check)
    }
}

impl AskingAgain {
    /// The binder it asks for.
    pub fn parameter(&self) -> Parameter {
        self.parameter
    }
}

impl<'s> InAttempt<AskingAgain> {
    /// The argument of a binder given last, walked in the position the
    /// rule entered for it, at the type of the binder.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`, `NewValueInsideExpression`.
    pub fn answer(self, check: &mut Typing<'_, 's>, part: Typed) -> Rule<CallStep> {
        let asking = self.taken(&*check.work)?;
        let expected = asking.parameter.expected;
        check.asked_at(expected)?;
        if part.type_() != expected.type_() {
            let compared = check.has_type_or_waits(part.type_(), expected.type_(), |check| {
                check.value(&part).map_err(Refusal::from)
            })?;
            if let Compared::Waits(blocked, comparison) = compared {
                let waits = CallWaits::GivenAgain(asking, part);
                return Ok(CallStep::Waits(Box::new(Waiting::new(
                    waits, blocked, comparison,
                ))));
            }
        }
        asking.taken(check, part)
    }
}

impl<'s> AskingAgain {
    fn taken(self, check: &mut Typing<'_, 's>, part: Typed) -> Rule<CallStep> {
        let Self {
            mut call, raised, ..
        } = self;
        check.take(&part)?;
        let value = check.value(&part)?;
        check.argument_ends(raised)?;
        let At::Again {
            mut real,
            position,
            asked,
        } = call.at
        else {
            return Err(Wrong::malformed().into());
        };
        check.converting().give(&mut real, value)?;
        call.arguments[position].0 = Some(part);
        call.at = At::Again {
            real,
            position: position + 1,
            asked,
        };
        call.next_again(check)
    }
}

impl GoesOn for CallWaits {
    type Step = CallStep;

    fn go_on<'s>(self, check: &mut Typing<'_, 's>) -> Rule<CallStep> {
        match self {
            Self::Given(asking, part) => asking.taken(check, part),
            Self::GivenAgain(asking, part) => asking.taken(check, part),
            Self::Again(mut call) => {
                let At::Again {
                    mut real,
                    position,
                    asked,
                } = call.at
                else {
                    return Err(Wrong::malformed().into());
                };
                check
                    .converting()
                    .give(&mut real, call.arguments[position].1)?;
                call.at = At::Again {
                    real,
                    position: position + 1,
                    asked,
                };
                call.next_again(check)
            }
        }
    }
}

impl crate::kernel::steps::waiting::sealed::Sealed for CallWaits {}

impl<'s> Call {
    /// The rule over the binders of a telescope that have no value, from
    /// the first; `erased` says every argument stands erased, `to`
    /// whether the binders are those of a call or the fields of a tuple.
    fn new(
        node: Fresh,
        ends: Ends,
        telescope: Telescope,
        (erased, builds): (bool, Option<Builds>),
        to: Given,
        frame_binder: Option<usize>,
    ) -> Box<Self> {
        let count = (telescope.count() - telescope.given()) as usize;
        // A value of a constructor holds its fields and no parameter of
        // its former: a parameter is given where nothing runs.
        let parameters = match builds {
            Some(Builds::Constructor { parameters }) => parameters as usize,
            _ => 0,
        };
        Box::new(Self {
            node,
            ends,
            erased,
            builds,
            to,
            count,
            first: telescope.given() as usize,
            telescope,
            parameters,
            frame_binder,
            arguments: Vec::with_capacity(count),
            held: Vec::new(),
            last: Vec::new(),
            at: At::InTurn(0),
        })
    }

    /// The next binder in its turn, or the step after them.
    fn next_in_turn(self: Box<Self>, check: &mut Typing<'_, 's>) -> Rule<CallStep> {
        let At::InTurn(position) = self.at else {
            return Err(Wrong::malformed().into());
        };
        if position < self.count {
            let erased = self.erased || self.first + position < self.parameters;
            let (parameter, raised, computed) =
                check.argument_begins(&self.telescope, position, erased, self.to)?;
            let asking = Asking {
                call: self,
                parameter,
                raised,
                computed,
                erased,
            };
            return Ok(CallStep::Asks(InAttempt::made(&*check.work, asking)));
        }
        if self.last.is_empty() {
            return (*self).ends(check);
        }
        let walked = OthersWalked { call: self };
        Ok(CallStep::OthersWalked(InAttempt::made(
            &*check.work,
            walked,
        )))
    }

    /// Asks the binders again under what is given last, each given in
    /// its turn at its type there, up to the next given last.
    fn next_again(mut self: Box<Self>, check: &mut Typing<'_, 's>) -> Rule<CallStep> {
        let At::Again {
            mut real,
            mut position,
            asked,
        } = std::mem::replace(&mut self.at, At::InTurn(0))
        else {
            return Err(Wrong::malformed().into());
        };
        while position < self.arguments.len() {
            let binder = check.converting().parameter(&real)?;
            let stood = self.arguments[position].1;
            let Some(&(_, again, erased)) =
                self.last.get(asked).filter(|(at, _, _)| *at == position)
            else {
                // A binder given in its turn has the type it was given at.
                if let Some(part) = &self.arguments[position].0
                    && part.type_() != binder
                {
                    let found = part.type_();
                    let compared =
                        check.has_type_or_waits(found, binder, |_| Ok::<_, Refusal>(stood))?;
                    if let Compared::Waits(blocked, comparison) = compared {
                        self.at = At::Again {
                            real,
                            position,
                            asked,
                        };
                        let waits = CallWaits::Again(self);
                        return Ok(CallStep::Waits(Box::new(Waiting::new(
                            waits, blocked, comparison,
                        ))));
                    }
                }
                check.converting().give(&mut real, stood)?;
                position += 1;
                continue;
            };
            let expected = check.expected(binder);
            let raised = check.counting().raised();
            if erased {
                check.count_kept_mut().enter_erased();
            } else {
                check.counting().enter_held(binder, again.mark, self.to)?;
            }
            check.count_kept_mut().given_starts(self.to.builds());
            let parameter = Parameter {
                expected,
                last: true,
                ..again
            };
            self.at = At::Again {
                real,
                position,
                asked: asked + 1,
            };
            let asking = AskingAgain {
                call: self,
                parameter,
                raised,
            };
            return Ok(CallStep::AsksAgain(InAttempt::made(&*check.work, asking)));
        }
        self.telescope = real;
        (*self).ends(check)
    }

    /// What an argument in its turn, or the variable that stands for one
    /// given last, gives the verdict of a call of a function: an argument
    /// for a binder in the program that may hold a code address is
    /// closed, and holds no action.
    fn given_to(
        &mut self,
        check: &mut Typing<'_, 's>,
        position: usize,
        mark: Option<Class>,
        type_: Value,
        value: Value,
    ) -> Rule<()> {
        let Ends::Call {
            callee: Some(function),
            ..
        } = &mut self.ends
        else {
            return Ok(());
        };
        if function.kind == Kind::Erased {
            return Ok(());
        }
        match check.converting().held(mark, type_, Held::Linear) {
            Ok(Held::Ghost | Held::Tracked) => return Ok(()),
            Ok(_) | Err(Refusal::Stuck(_)) => {}
            Err(wrong) => return Err(wrong),
        }
        if !check.counting().holds_code(type_)? {
            return Ok(());
        }
        let through = function.called_through.contains(&(position as u32));
        // An argument not known yet, as an instance the end of its
        // statement fills, is asked where it is known.
        if through {
            let forced = check.machine.force(check.writer, value)?;
            if check.machine.flexible(forced).is_some() {
                check
                    .counting()
                    .oblige(Obligation::CalledThrough { value })?;
                return Ok(());
            }
        }
        let before = function.members.len();
        let known = check.counting().known(value, &mut function.members)?;
        if through {
            // A binder the type calls through is given a function that
            // may stand in a type.
            match known {
                Verdict::Term => {}
                Verdict::Undecided => {
                    for member in function.members.split_off(before) {
                        check.count_kept_mut().lean_here(member);
                    }
                }
                Verdict::NoTerm => check.count_kept_mut().called_through_not_known(),
            }
            return Ok(());
        }
        function.verdict = function.verdict.max(known);
        Ok(())
    }

    /// The end of the rule: the call or the tuple typed, its node
    /// written.
    fn ends(self, check: &mut Typing<'_, 's>) -> Rule<CallStep> {
        let Self {
            node,
            ends,
            telescope,
            builds,
            arguments,
            held,
            ..
        } = self;
        let parts: Vec<Typed> = arguments
            .into_iter()
            .map(|(part, _)| part.ok_or(Wrong::malformed()))
            .collect::<Result<_, _>>()?;
        let typed = match ends {
            Ends::Tuple { expected } => {
                let holding = Typing::<'_, 's>::built_holds(
                    held.into_iter()
                        .zip(0u32..)
                        .map(|(holding, field)| (field, holding)),
                );
                let fields: Vec<Term> = parts.iter().map(|part| check.here(part)).collect();
                check.typed(node, expected, holding, |builder| builder.tuple(&fields))
            }
            Ends::Call {
                function,
                holding,
                callee,
            } => {
                let result = match callee {
                    Some(callee) => callee.ends(check, &telescope, &parts)?,
                    None => check.converting().result(&telescope)?,
                };
                let function = check.here(&function);
                let holding = match builds {
                    Some(Builds::Constructor { parameters }) => Typing::<'_, 's>::built_holds(
                        held.into_iter()
                            .zip(0u32..)
                            .filter(|(_, position)| *position >= parameters)
                            .map(|(holding, position)| (position - parameters, holding)),
                    ),
                    _ => check.call_holds(holding)?,
                };
                let arguments: Vec<Term> = parts.iter().map(|part| check.here(part)).collect();
                check.typed(node, result, holding, |builder| {
                    builder.application(function, &arguments).term()
                })
            }
        };
        Ok(CallStep::Typed(typed))
    }
}

impl<'s> Function {
    /// The end of the rule of a call of a function, once its arguments
    /// are given: what the count logs of the call, and its type.
    fn ends(
        self,
        check: &mut Typing<'_, 's>,
        telescope: &Telescope,
        parts: &[Typed],
    ) -> Rule<Value> {
        let Self {
            place,
            called: function,
            function_type,
            in_cycle,
            kind,
            verdict,
            runs_action,
            ..
        } = self;
        // The callee as written, read again where the call ends by its one
        // maker, as where it begins (`Typing::callee_of`).
        let callee = check.callee_of(function, kind)?;
        // What a binder the type calls through is given ends: the type
        // runs it (`language/theory.md`, rule 6 of Rules).
        for position in &self.called_through {
            if let Some(part) = parts.get(*position as usize) {
                check.given_called_through(part)?;
            }
        }
        let instruction = check.instruction(callee, telescope)?;
        let runs = kind == Kind::Runs && !check.kept.bodies().jumps_to(callee);
        check.count_kept_mut().called(
            place,
            kind,
            verdict,
            &self.members,
            (runs_action, runs),
            instruction,
        );
        check.held_in_hand(callee, function, telescope)?;
        if self.looks {
            let given = check.converting().given(telescope);
            let arguments: Vec<Value> = (0..given.count())
                .map(|position| check.machine.region().argument(given, position))
                .collect::<Option<_>>()
                .ok_or(Wrong::malformed())?;
            match check.counting().looks(function_type, &arguments)? {
                Some(positions) => {
                    let tokens = positions
                        .iter()
                        .map(|&position| arguments[position])
                        .collect();
                    check.count_kept_mut().look(tokens, false);
                }
                None => check
                    .count_kept_mut()
                    .fault(FaultKind::NoTermWhereNothingRuns, None, None),
            }
        }
        let result = check.converting().call_result(function, telescope)?;
        // A call of a function the checker runs, where its value leaves
        // the checker's memory, in code that runs or in a tracked
        // function, stands as the value form it computes
        // (`language/values.md`, Functions the checker runs): it is judged
        // as a constant is, so an address or a token of the checker's
        // memory never reaches the program. It stands at the call and
        // reads its arguments, so what refused one is the call's error.
        // A call of the static cell runs nowhere: it is a cell of static
        // memory where it is the whole value of a definition, whose
        // content is judged there (`brackets.rs`, `definition_ends`), and
        // is refused anywhere else (`static_mentioned`).
        if kind == Kind::Checked
            && check.count_kept().leaves_the_checker()
            && !check.converting().is_the_static_cell(function)?
        {
            let given = check.converting().given(telescope);
            let value = check.machine.applied(check.writer, function, given)?;
            let entry = check.counting().enter_constant(result, Computes::Always);
            check.count_kept_mut().constant_ends(entry, value, result);
            check
                .count_kept_mut()
                .constant_of_call(entry, self.arguments_begin, place);
            check.count_kept_mut().leave();
        }
        // A call compiled here of a function with instance binders may
        // demand a copy, which the replay reads once its arguments are
        // known.
        if kind == Kind::Runs
            && check.count_kept().compiled_here()
            && check
                .converting()
                .chooses_at_compile_time(telescope.closure())?
        {
            let arguments = check.converting().given(telescope);
            let member = check
                .kept
                .bodies()
                .member_in_work()
                .map(|(member, _)| member);
            check
                .count_kept_mut()
                .copy_called(function, arguments, member);
        }
        if let Some(mention) = in_cycle {
            let arguments = check.converting().given(telescope);
            let instances = match kind == Kind::Runs && check.count_kept().compiled_here() {
                true => check.instance_arguments(function_type, arguments)?,
                false => Box::default(),
            };
            check.called_in_cycle(mention, arguments, instances)?;
        }
        let arguments = check.converting().given(telescope);
        // A join point and a label are locals: an erased callee not known
        // yet is neither.
        if let Callee::Known(callee) = callee {
            check.join_called(callee, arguments)?;
            if let Some(local) = callee.local()
                && let crate::value::Origin::Join { .. } = check.machine.region()[local].origin()
            {
                check.count_kept_mut().join_point_called(local);
            }
        }
        Ok(result)
    }
}

/// The binders of a call a driver gives last, between the walk of the
/// telescope and the driver's answer of which binders left out it
/// searches for (`Check::given_last`).
#[must_use]
pub struct GivenLast {
    left_out: Vec<bool>,
    locals: Vec<crate::value::Local>,
    types: Vec<Value>,
    /// Each binder given last by its class, so far.
    last: Vec<bool>,
    /// The binders left out whose type the driver says it searches for.
    asked: Vec<usize>,
    computed: Vec<bool>,
    /// Of each written entry that waits for its type, the binder left out
    /// its type is.
    waits_on: Vec<Option<usize>>,
    /// Each written entry that waits for its type.
    waits: Vec<bool>,
}

impl GivenLast {
    /// The binders left out that are no token by their class, each with
    /// its type under the binders before it: the driver says which it
    /// searches for.
    #[must_use]
    pub fn asked(&self) -> Vec<(usize, Value)> {
        self.asked
            .iter()
            .map(|&position| (position, self.types[position]))
            .collect()
    }
}

impl InAttempt<GivenLast> {
    /// Which binders are given last, the driver searching for the type of
    /// each of `searched`, among those asked; none where no binder is.
    ///
    /// # Errors
    ///
    /// `Malformed` for a binder searched that was not asked, and the
    /// bound of the check.
    pub fn answer<'s>(
        self,
        check: &mut Typing<'_, 's>,
        searched: &[usize],
    ) -> Result<Option<Vec<bool>>, Wrong> {
        let this = self.taken(&*check.work)?;
        let mut last = this.last;
        for &position in searched {
            if !this.asked.contains(&position) {
                return Err(Wrong::malformed());
            }
            last[position] = true;
        }
        let (locals, types, computed) = (this.locals, this.types, this.computed);
        if !last.contains(&true) && this.waits_on.iter().all(Option::is_none) {
            return Ok(None);
        }
        let mut reads = Vec::with_capacity(types.len());
        for (position, &type_) in types.iter().enumerate() {
            let mut read = Vec::new();
            for (before, &local) in locals[..position].iter().enumerate() {
                if check.converting().names_local(type_, local)? {
                    read.push(before);
                }
            }
            reads.push(read);
        }
        // A written entry that waits for its type goes last where an entry
        // after it, given in its turn, reads the binder its type is, and so
        // may fix it first.
        for (position, waits_on) in this.waits_on.iter().enumerate() {
            let Some(head) = *waits_on else { continue };
            if (position + 1..types.len()).any(|later| {
                this.left_out.get(later) != Some(&true)
                    && this.waits_on[later].is_none()
                    && reads[later].contains(&head)
            }) {
                last[position] = true;
            }
        }
        if !last.contains(&true) {
            return Ok(None);
        }
        // What a binder given last reads and is left out goes last too,
        // the last first, so the reads of each are known; but a
        // proposition, which a type reads for nothing but that its proof
        // is one: any proof converts, so no request needs it open, and it
        // is given in its turn (`language/syntax.md`, A proposition left
        // out).
        let mut read_by_last = vec![false; types.len()];
        for position in (0..types.len()).rev() {
            if last[position] {
                for &read in &reads[position] {
                    if this.left_out.get(read) == Some(&true)
                        && !check.converting().is_proposition(types[read])?
                    {
                        last[read] = true;
                        read_by_last[read] = true;
                    }
                }
            }
        }
        // A binder left out whose type reads one given last is asked
        // after it. So is a written entry that waits for its type and
        // reads a binder that one given last reads, which only what is
        // found for that one fixes: it is read once that is fixed
        // (`language/syntax.md`, Unification), and given in its turn it
        // would keep the binder it reads in its turn, made before the moves
        // of the token that fixes it.
        for position in 0..types.len() {
            let after_last = match this.left_out.get(position) == Some(&true) {
                true => reads[position].iter().any(|&read| last[read]),
                false => {
                    this.waits[position] && reads[position].iter().any(|&read| read_by_last[read])
                }
            };
            if !last[position] && after_last {
                last[position] = true;
            }
        }
        // None that the call computes: `fill` gives a computed binder no
        // variable to stand for it, so it is given in its turn, and the
        // binder given last that reads it fixes it.
        for (position, &computed) in computed.iter().enumerate() {
            if computed {
                last[position] = false;
            }
        }
        // None that a binder given in its turn reads, the last first, so
        // what one taken back reads is taken back too.
        for position in (0..types.len()).rev() {
            if !last[position] {
                for &read in &reads[position] {
                    last[read] = false;
                }
            }
        }
        Ok(Some(last))
    }
}

impl<'s> Typing<'_, 's> {
    /// The rule of a call (the top of this module): its first step.
    /// `function` is the function, which the driver walked as `subject`,
    /// and `count` the arguments the driver has for it.
    ///
    /// # Errors
    ///
    /// `NotAFunction`, `ArgumentCount`, and the unknown the function type
    /// waits on.
    pub fn call(
        &mut self,
        node: Fresh,
        function: Typed<Inferable>,
        subject: &Subject,
        count: usize,
    ) -> Rule<CallStep> {
        // The call stands where it begins, not where its arguments end.
        let place = self.count_kept().count_place();
        let holding = self.take_passing(&function)?;
        let function_type = function.type_();
        let called = self.value(&function)?;
        let Called {
            telescope,
            kind,
            in_cycle,
            builds,
            callee,
        } = self.callee(called, function_type, subject, count)?;
        let erased = kind == Kind::Erased;
        let call = match builds {
            Some(builds) => {
                let ends = Ends::Call {
                    function,
                    holding,
                    callee: None,
                };
                Call::new(
                    node,
                    ends,
                    telescope,
                    (erased, Some(builds)),
                    Given::built(),
                    None,
                )
            }
            None => {
                let mut members = Vec::new();
                // A tracked call where nothing runs is a look, or no term:
                // which, its arguments say (`Function::ends`).
                let looks = kind == Kind::Tracked && self.count_kept().position_here().erased();
                let (verdict, runs_action) = self.callee_verdict(
                    (called, callee),
                    function_type,
                    kind,
                    looks,
                    &mut members,
                )?;
                // A key is called through as a binder its type calls
                // through is: each copy is given a known function
                // (`language/values.md`, Keys).
                let called_through = if erased {
                    Vec::new()
                } else {
                    let mut through = self.called_through(telescope.closure())?;
                    through.extend(self.keys(&telescope)?);
                    through
                };
                // `end_cell` takes the mark of its cell at its binder of
                // a `Frame`.
                let frame_binder = self.mark_binder(callee, &telescope)?;
                let to = if kind == Kind::Tracked {
                    Given::tracked_binder()
                } else {
                    Given::binder()
                };
                let callee = Function {
                    place,
                    called,
                    function_type,
                    in_cycle,
                    kind,
                    verdict,
                    runs_action,
                    members,
                    called_through,
                    looks,
                    arguments_begin: self.count_kept().entry(),
                };
                let ends = Ends::Call {
                    function,
                    holding,
                    callee: Some(Box::new(callee)),
                };
                Call::new(node, ends, telescope, (erased, None), to, frame_binder)
            }
        };
        call.next_in_turn(self)
    }

    /// The rule of a tuple: the type expected is a tuple type of `count`
    /// fields, and each field has the type of its binder under the fields
    /// before it, each asked as the argument of a call is. Its first
    /// step.
    ///
    /// # Errors
    ///
    /// `TupleUnexpected`, `FieldCount`, and the unknown the type waits
    /// on.
    pub fn tuple(&mut self, node: Fresh, expected: Expected, count: usize) -> Rule<CallStep> {
        let asked = self.asked_at(expected)?;
        let telescope = match self.converting().settled_head(asked)?.head() {
            SettledHead::TupleType(closure) => self.converting().telescope_of(closure)?,
            // The tuple type of the indices of a `type`.
            SettledHead::Over(over) if self.machine.region()[over].indices().is_some() => {
                let indices = luminus_rules_conversion::telescope::TupleType::Indices(over);
                self.converting().tuple_telescope(indices)?
            }
            // A proof of an equality that stands for a tuple of them.
            other @ (SettledHead::Sort(..)
            | SettledHead::FunctionType(_)
            | SettledHead::Function(_)
            | SettledHead::Rigid(_)
            | SettledHead::Constructed(_)
            | SettledHead::Tuple(_)
            | SettledHead::Local(_)
            | SettledHead::Neutral(_)
            | SettledHead::Over(_)
            | SettledHead::Literal(_)) => match self.converting().equality(other.into())? {
                Some(_) => match self.converting().record(other.into())? {
                    Some(Record {
                        telescope: Some(telescope),
                        ..
                    }) => telescope,
                    _ => return Err(Wrong::TupleUnexpected.into()),
                },
                None => return Err(Wrong::TupleUnexpected.into()),
            },
        };
        if (telescope.count() - telescope.given()) as usize != count {
            return Err(Wrong::FieldCount.into());
        }
        let ends = Ends::Tuple {
            expected: expected.type_(),
        };
        let builds = Some(Builds::Constructor { parameters: 0 });
        let call = Call::new(node, ends, telescope, (false, builds), Given::field(), None);
        call.next_in_turn(self)
    }

    /// What is called, before its arguments: the binders of its type,
    /// the mention of a member of an open cycle it is, and whether it
    /// builds a value.
    fn callee(
        &mut self,
        function: Value,
        function_type: Value,
        subject: &Subject,
        count: usize,
    ) -> Rule<Called> {
        let telescope = self.converting().telescope(function_type)?;
        let kind = self.converting().telescope_kind(&telescope)?;
        let callee = self.callee_of(function, kind)?;
        let in_cycle = self.callee_in_cycle(callee)?;
        self.counting().names_its_value(subject)?;
        self.count_kept_mut().take_subject(
            subject,
            SubjectKind::Callee {
                type_: function_type,
            },
        );
        if (telescope.count() - telescope.given()) as usize != count {
            return Err(Wrong::ArgumentCount.into());
        }
        Ok(Called {
            builds: self.builds_a_value(callee)?,
            telescope,
            kind,
            in_cycle,
            callee,
        })
    }

    /// The callee of a call as written, read once where the call begins
    /// and once where it ends, by the one maker of a `Callee`: forced,
    /// its definitions not opened (`settled_forced`). An unknown not
    /// solved at its head, or met on the way to it, is an erased one at a
    /// call of kind `Erased`, which the readers answer for without it
    /// (`Callee::ErasedUnknown`); at any other kind the call waits on it,
    /// as every reader of a head not known yet does. O(forcing it).
    ///
    /// # Errors
    ///
    /// The unknown it waits on, at a call that is not erased.
    fn callee_of(&mut self, function: Value, kind: Kind) -> Rule<Callee> {
        match self.converting().settled_forced(function) {
            Ok(settled) => Ok(Callee::Known(settled)),
            Err(Refusal::Stuck(_)) if kind == Kind::Erased => Ok(Callee::ErasedUnknown),
            Err(refusal) => Err(refusal),
        }
    }

    /// The argument of each instance binder of a function type, by its
    /// position: a key, or a binder whose type is a sort or a family of
    /// types (`language/values.md`, Keys). O(the binders).
    fn instance_arguments(
        &mut self,
        function_type: Value,
        arguments: crate::value::Arguments,
    ) -> Result<crate::kernel::termination::recursion::Instances, Wrong> {
        let mut telescope = match self.converting().telescope(function_type) {
            Ok(telescope) => telescope,
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong),
            Err(Refusal::Stuck(_)) => return Ok(Box::default()),
        };
        let mut instances = Vec::new();
        for position in 0..arguments.count() {
            if telescope.given() >= telescope.count() {
                break;
            }
            let value = self
                .machine
                .region()
                .argument(arguments, position)
                .ok_or(Wrong::malformed())?;
            let binder = self.converting().next_binder(&telescope)?;
            let type_ = self.converting().parameter(&telescope)?;
            if self
                .converting()
                .computed_argument(telescope.kind(), &binder, type_)?
                .computed()
            {
                instances.push((position, value));
            }
            self.converting().give(&mut telescope, value)?;
        }
        Ok(instances.into())
    }

    /// What a callee builds a value with: a constructor or a former,
    /// whose application is no call. An erased callee not known yet
    /// builds none, as a local of a function type builds none, whatever
    /// is put for either later (`Callee::ErasedUnknown`).
    fn builds_a_value(&mut self, callee: Callee) -> Result<Option<Builds>, Wrong> {
        let callee = match callee {
            Callee::Known(callee) => callee,
            Callee::ErasedUnknown => return Ok(None),
        };
        let Some(rigid) = callee.member_applied(self.machine.region()) else {
            return Ok(None);
        };
        self.converting().builds(rigid.global())
    }

    /// Refuses a call of a member stated `Held` (`held`, `held_bounded`)
    /// whose value is not one the program has in hand
    /// (`Check::in_hand_value`): only of such a value does it hold.
    /// O(the nodes of the value).
    /// An erased callee not known yet may be filled with `held`, which is
    /// erased: the call is kept and asked where the open entries of its
    /// statement are filled (`Recursion::held_owed`, `take_mentions`).
    fn held_in_hand(
        &mut self,
        callee: Callee,
        function: Value,
        telescope: &Telescope,
    ) -> Result<(), Wrong> {
        let callee = match callee {
            Callee::Known(callee) => callee,
            Callee::ErasedUnknown => {
                self.kept.recursion_mut().held_owed(function);
                return Ok(());
            }
        };
        let Some(rigid) = callee.member_applied(self.machine.region()) else {
            return Ok(());
        };
        let global = rigid.global();
        if self.converting().known_name(global) != Some(Known::Held) {
            return Ok(());
        }
        let given = self.converting().given(telescope);
        let value = self
            .machine
            .region()
            .argument(given, given.count() - 1)
            .ok_or(Wrong::malformed())?;
        let held = self
            .machine
            .region()
            .argument(given, 0)
            .ok_or(Wrong::malformed())?;
        let in_hand = matches!(self.counting().in_hand_value(value, held), Ok(true));
        if in_hand {
            Ok(())
        } else {
            Err(Wrong::Fault(
                luminus_rules_block_in_work::run::FaultKind::NotInHand,
            ))
        }
    }

    /// The position of the binder of a `Frame` where the callee is stated
    /// `end_cell`, which alone takes the mark of a cell in the frame. The
    /// binders are walked over a frame of their own: the call gives its
    /// arguments to the frame of its telescope.
    /// `end_cell` is a tracked function: an erased callee not known yet
    /// is none.
    fn mark_binder(
        &mut self,
        callee: Callee,
        telescope: &Telescope,
    ) -> Result<Option<usize>, Wrong> {
        let callee = match callee {
            Callee::Known(callee) => callee,
            Callee::ErasedUnknown => return Ok(None),
        };
        let Some(rigid) = callee.member_applied(self.machine.region()) else {
            return Ok(None);
        };
        let global = rigid.global();
        if self.converting().known_name(global) != Some(Known::EndCell) {
            return Ok(None);
        }
        let mut telescope = self.telescope_anew(telescope)?;
        while telescope.given() < telescope.count() {
            let position = telescope.given() as usize;
            let binder = self.converting().parameter(&telescope)?;
            // The declared type of `end_cell`, read as the callee is.
            let read = self
                .converting()
                .weak_head(binder)?
                .as_it_stands_or_fault()?;
            if self.converting().known_head_of(read) == Some(Known::Frame) {
                return Ok(Some(position));
            }
            self.converting().bind(&mut telescope)?;
        }
        Ok(None)
    }

    /// Which binders of a telescope, from where it is, a driver gives
    /// last, given which it leaves out: each binder of class `tracked`,
    /// or of a type that may be of that class once the call fixes it,
    /// or whose type the driver searches for (a fact of a checker)
    /// left out; each written binder whose entry the driver says waits
    /// for its type (`waits_for_its_type`) and whose type is a binder left
    /// out, which a written binder after it, given in its turn, reads;
    /// each binder left out that the type of one given last
    /// reads but a proposition, and each binder left out or written
    /// binder whose entry waits for its type whose type reads one given
    /// last,
    /// but none the call computes (`computed_argument`) and none that a
    /// binder given in its turn reads. Its first step walks the
    /// telescope once and asks the driver which of the binders left out
    /// it searches for (`GivenLast::asked`, `GivenLast::answer`). A walk
    /// of the types; the answer is O(the binders squared), each a walk of
    /// a type, where a binder is given last.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn given_last(
        &mut self,
        telescope: &Telescope,
        left_out: &[bool],
        waits_for_its_type: &[bool],
    ) -> Result<InAttempt<GivenLast>, Wrong> {
        let mut walk = self.telescope_anew(telescope)?;
        let mut locals = Vec::new();
        let mut types = Vec::new();
        let mut last = Vec::new();
        let mut asked = Vec::new();
        // Where the call may be compiled, as `argument_begins` reads it: a
        // kind not known yet may be one that runs.
        let compiled = !matches!(walk.kind(), Some(Kind::Erased | Kind::Tracked))
            && self.count_kept().compiled_here();
        let mut computed = Vec::new();
        let mut waits_on = Vec::new();
        let mut waits = Vec::new();
        while walk.given() < walk.count() {
            let position = locals.len();
            let binder = self.converting().next_binder(&walk)?;
            let type_ = self.converting().parameter(&walk)?;
            computed.push(
                compiled
                    && self
                        .converting()
                        .computed_argument(walk.kind(), &binder, type_)?
                        .computed(),
            );
            // A token, or a binder whose type may be one where the call
            // fixes it, as a variable of `tracked Type`: its driver reads
            // what it is once the other arguments are walked.
            let open = left_out.get(position) == Some(&true) && !binder.constant;
            let token = open
                && matches!(self.converting().class_of(type_), Ok(class)
                    if class.in_program != luminus_rules_conversion::class::Answer::Yes
                        && class.used_once != luminus_rules_conversion::class::Answer::No);
            if open && !token {
                asked.push(position);
            }
            // A written entry that cannot begin without its type, where
            // that type is a binder left out: the binder it waits on.
            let written_waits = waits_for_its_type.get(position) == Some(&true)
                && left_out.get(position) != Some(&true);
            waits.push(written_waits);
            let waiting = match written_waits {
                true => self
                    .converting()
                    .weak_head(type_)?
                    .as_it_stands_or_fault()?
                    .local()
                    .and_then(|head| locals.iter().position(|&before| before == head))
                    .filter(|&head| left_out.get(head) == Some(&true)),
                false => None,
            };
            waits_on.push(waiting);
            last.push(token);
            types.push(type_);
            let local = self.converting().bind(&mut walk)?;
            locals.push(local);
        }
        let given = GivenLast {
            left_out: left_out.to_vec(),
            locals,
            types,
            last,
            asked,
            computed,
            waits_on,
            waits,
        };
        Ok(InAttempt::made(&*self.work, given))
    }

    /// The next binder of a telescope as a parameter, and where its
    /// argument stands.
    fn argument_begins(
        &mut self,
        telescope: &Telescope,
        position: usize,
        erased: bool,
        to: Given,
    ) -> Result<Begun, Wrong> {
        let binder = self.converting().next_binder(telescope)?;
        let mark = binder.mark;
        let expected = self.converting().parameter(telescope)?;
        let default = self.default_of(telescope)?;
        // A key of a call that is compiled, and a binder chosen at
        // compile time, is given a value the checker computes
        // (`constant.rs`).
        let compiled = !erased && to.is_argument() && self.count_kept().compiled_here();
        let mut computed = None;
        let computes = match compiled {
            true => self
                .converting()
                .computed_argument(telescope.kind(), &binder, expected)?,
            false => ComputedArgument::Held,
        };
        match (erased, computes) {
            (true, _) => self.count_kept_mut().enter_erased(),
            (false, ComputedArgument::Closed) => {
                computed = Some(self.counting().enter_constant(expected, Computes::Always));
            }
            // A type, computed up to the variables of the program it
            // mentions, which are erased in it.
            (false, ComputedArgument::UpToVariables) => {
                computed = Some(
                    self.counting()
                        .enter_constant(expected, Computes::UpToVariables),
                );
            }
            (false, ComputedArgument::Held) => self.counting().enter_held(expected, mark, to)?,
        }
        self.count_kept_mut().given_starts(to.builds());
        let parameter = Parameter {
            position,
            expected: self.expected(expected),
            mark,
            erased,
            default,
            last: false,
        };
        Ok((parameter, self.counting().raised(), computed))
    }

    /// The end of an argument. What a call that is no term gives has a
    /// name: it is no part of a value given to a binder. Where no such
    /// call may stand, it is refused as one where nothing runs, and this
    /// rests on that (rule 6 of `language/theory.md`, Rules).
    pub(crate) fn argument_ends(&mut self, raised: Raised) -> Result<(), Wrong> {
        self.count_kept_mut().given_starts(false);
        self.count_kept_mut().leave();
        if self.count_kept().verdict_since(raised) == Verdict::NoTerm
            && self.count_kept().position_here().new_value_stands()
        {
            return Err(Wrong::NewValueInsideExpression);
        }
        Ok(())
    }
}
