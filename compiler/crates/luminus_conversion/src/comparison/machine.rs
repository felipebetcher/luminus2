//! Conversion: whether two values are one, up to computation.
//!
//! It answers equal, apart, or blocked, and calls no one: what it cannot
//! decide it gives back as pairs (`undecided.rs`), and whoever runs the
//! rules solves from them. A difference is made in one place
//! (`readings.rs`).
//!
//! The order of work:
//!
//! 1. The same value is equal, and so is a pair found equal before in this
//!    check: O(1).
//! 2. Two calls of one definition are compared as written, arguments
//!    against arguments, with nothing opened and no unknown solved. If
//!    that shows them equal they are. If not, both are opened and compared
//!    with every definition opened from there on, so no part is tried as
//!    written twice: at most twice the work of the opened comparison
//!    (smalltt, `src/Unification.hs`, the states `Rigid`, `Flex`, `Full`).
//! 3. Of two different definitions the one of greater height is opened,
//!    and both at equal heights (Lean, `reducibility_hints` in
//!    `src/kernel/declaration.h`).
//! 4. A side whose head is an unsolved unknown makes the pair blocked on
//!    it, the other side as found, a call as the call; the comparison goes
//!    on with the other pairs, so one that is apart decides. Where that
//!    side is a reading stuck on the unknown, as a `match` of it, and the
//!    other opens to a reading stuck on the same one, the two are
//!    compared opened, as Agda compares two terms both blocked once
//!    reduced (`TypeChecking/Conversion.hs`, `compareAtom`): one step of
//!    weak head more, where the pair would be blocked.
//!
//! The pairs found equal are a set, not a union of classes. Under a bound
//! conversion is not transitive in what it finishes, so a closure would
//! make an answer depend on the order of the questions (Lean,
//! `src/kernel/type_checker.h`, the comment on its caches). A pair is kept
//! because a local is never used for two variables and a solved unknown
//! stays solved, with what its comparison read (`answers.rs`); a
//! comparison that is given up takes its pairs with it
//! (`Check::rollback`). A pair decided in its own turn is not kept: it
//! costs what a lookup does, and on the base of the library half the
//! pairs equal are so and few are asked again. The key is the pair in its direction, and a fit is
//! another key than a conversion, so no answer follows which side was
//! written first (Lean's issue 15706 is an unordered key over a comparison
//! that is not symmetric). Another way of comparing than conversion would
//! keep its pairs apart.
//!
//! **The machine.** Conversion is one loop over a stack of its own, in
//! the heap (`Check::machine`, `Rest`), as evaluation is (`luminus_values`, `machine.rs`,
//! `Pending`): a pair asked is a turn pushed, and a rule that compares
//! several pairs (the arguments of two calls, the binders of two function
//! types, the fields under eta, what two cases read, the levels of
//! two spines, the rows of two equalities) pushes what it does once a pair
//! is answered, a `Rest` with its cursor and the answer so far, and asks
//! the pair. The last pair of a turn is the turn's next pair, not a pair
//! asked, so a long chain of constructors is one turn. Nothing of
//! conversion nests on the stack of the thread, and a value nested a
//! hundred thousand deep through any of its fields is compared as one
//! nested through its last. A question conversion asks of another rule
//! is that rule's (the class of a type, the type of a value that waits,
//! a cast opened by its rules), and may run the machine again inside a
//! step; so does a comparison tried as written, once.
//!
//! The stack is taken last in, first out, which is the order of the
//! recursion it replaces: a pair is answered only once every pair asked
//! after it is. So everything a pair's comparison read lies between where
//! its reading began and its answer, a span of what the region notes
//! (`luminus_values`, `readings.rs`, Readings), and the turn alone holds where its answer goes
//! (`Turn`, its first pair and its start). An order that took the pairs
//! of two turns by turns would put what one read in the span of the
//! other: an answer kept with more than it read, and a difference
//! blocked on an unknown its turn never met, which is another answer.
//! The pairs of a comparison of several are taken first to last, and
//! that order is the rule's: they are a telescope. The sides of two
//! equalities are of one type once the types are one, an argument of a
//! call is typed by the arguments before it, the value of a cast by its
//! type `from`, a branch of a `match` by its motive. A later pair is
//! asked only where the pairs before it hold or are blocked, so two
//! values of two types are never compared: taken last first, `a: u8`
//! against `natural(a)` beside `Equal(a, 7)` against
//! `Equal(natural(a), 7)` runs to the bound of steps where the types,
//! apart, answer at once.
//!
//! Time: the nodes of the two values it reads, each pair of values with a
//! node once in a check, and for two values that wait the steps of their
//! heads and one elimination for each level of their spines
//! (`opened_side`, `KeptAnswers::stuck`). Space: one entry for each such pair
//! found equal, and one rest on the stack of the machine for each pair
//! waited on at one time, at most the depth of the two values.
//!
//! A definition whose body is not written yet does not open: two calls of
//! it are compared by their arguments, and it differs from anything else.
//! Asked at last (`Check::at_last`), as a checker asks when a
//! definition ends, two calls of one definition whose opened forms wait on
//! an unknown are compared by their arguments, which may solve it
//! (`language/syntax.md`, Unification). Whoever asks it gives the
//! comparison up when it does not answer equal.
//!
//! **Equalities.** Two `Equal`s are compared as written, and by what
//! each stands for where that would say they differ (`equality.rs`).
//!
//! A comparison tried as written and the rows of two equalities run the
//! machine again inside a turn, once: these and the turn are one cycle
//! of calls, bounded at two levels, in this module.
//!
//! tidy(as_it_stands): the machine of conversion: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::comparison::arguments::ArgumentsRest;
use crate::comparison::arguments::ArgumentsThen;
use crate::comparison::arguments::BindersRest;
use crate::comparison::arguments::TelescopesRest;
use crate::comparison::matches::ArmsRest;
use crate::comparison::matches::CastsRest;
use crate::comparison::matches::ReadsRest;
use crate::comparison::readings::Comparing;
use crate::comparison::readings::No;
use crate::comparison::readings::Trial;
use crate::comparison::spines::SpineAt;
use crate::comparison::spines::SpineRest;
use crate::comparison::undecided::Conversion;
use crate::comparison::undecided::{Difference, Side, Undecided};
use crate::comparison::waiting::EtaRest;
use crate::comparison::waiting::Opened;
use crate::layer::Converting;
use crate::rules_only::ClassForRules;
use crate::rules_only::EqualityForRules;
use crate::rules_only::HeldForRules;
use crate::rules_only::LevelForRules;
use crate::rules_only::ReadingsForRules;
use crate::rules_only::TelescopeForRules;
use crate::value::{Blocking, Head, Value};
use luminus_work::run::Wrong;

/// What the comparisons in work stand inside of, which a checkpoint
/// keeps by a copy.
#[derive(Clone, Default)]
pub(crate) struct Comparisons {
    /// Whether two calls of one definition that wait are compared by their
    /// arguments (`Check::at_last`).
    at_last: bool,
    /// How many comparisons that set levels aside are in work
    /// (`Check::levels_aside`).
    levels_aside: u32,
    /// The pairs of equalities of types whose rows a comparison is
    /// inside of, the outermost first (`compare_equalities`).
    rows_in_work: Vec<[Value; 2]>,
    /// How many rows of equalities a comparison is inside of.
    rows_depth: u32,
    /// The pairs of the terms of two cases whose arms a comparison is
    /// inside of (`cases_begin`).
    matches_in_work: Vec<Matches>,
    /// The reading of the turn of conversion in work, which a difference
    /// found in it rests on (`readings.rs`, `different`).
    comparing: Option<Comparing>,
}

/// The pair of the terms of two cases whose arms are compared.
type Matches = [(crate::value::Instance, luminus_terms::Term); 2];

/// What the other modules of conversion change of the comparisons in
/// work. O(1) each, but `match_begins`, O(the pairs of cases in work).
impl Comparisons {
    /// Says whether two calls of one definition that wait are compared by
    /// their arguments, and gives what was said before.
    pub(crate) fn compare_at_last(&mut self, at_last: bool) -> bool {
        std::mem::replace(&mut self.at_last, at_last)
    }

    /// A comparison that sets levels aside begins or ends.
    pub(crate) fn levels_aside(&mut self, begins: bool) {
        match begins {
            true => self.levels_aside += 1,
            false => self.levels_aside -= 1,
        }
    }

    /// A comparison that sets levels aside begins, giving the count that
    /// stood, to put back (`levels_aside_back`).
    pub(crate) fn levels_aside_put(&mut self) -> u32 {
        let before = self.levels_aside;
        self.levels_aside = before + 1;
        before
    }

    /// Puts back the count of comparisons that set levels aside.
    pub(crate) fn levels_aside_back(&mut self, before: u32) {
        self.levels_aside = before;
    }

    /// Whether a comparison that sets levels aside is in work.
    pub(crate) fn sets_levels_aside(&self) -> bool {
        self.levels_aside > 0
    }

    /// The reading of the turn of conversion in work.
    pub(crate) fn comparing(&self) -> Option<Comparing> {
        self.comparing
    }

    /// The arms of two cases begin to be compared, where they are not
    /// already: a comparison inside them that meets them again stops.
    pub(crate) fn match_begins(&mut self, pair: Matches) -> bool {
        if self.matches_in_work.contains(&pair) {
            return false;
        }
        self.matches_in_work.push(pair);
        true
    }

    /// The arms of the two cases compared last end.
    pub(crate) fn match_ends(&mut self) {
        self.matches_in_work.pop();
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    /// Definitions are opened as needed, and two calls of one definition
    /// are first tried as written.
    Lazy,
    /// Nothing is opened and no unknown solved: equal, or not shown.
    AsWritten,
    /// Every definition is opened.
    Opened,
}

/// What a step of conversion comes to (`Check::machine`).
pub(super) enum Step<A = No> {
    /// The answer of what was asked last: the turn on top of the stack
    /// ends with it, or the rest on top is taken up with it.
    Answer(Conversion<A>),
    /// The answer is that of another pair, in the same turn, with
    /// `before` holding too. `keeps` says the pair is the one asked,
    /// opened: it is compared in the direction the first was.
    Pair {
        before: Conversion<A>,
        left: Value,
        right: Value,
        mode: Mode,
        keeps: bool,
    },
    /// A pair compared in a turn of its own. Its answer goes to the rest
    /// on top of the stack; where a turn is on top, it is that turn's
    /// answer.
    Ask {
        left: Value,
        right: Value,
        mode: Mode,
        fit: bool,
    },
}

/// The turns of one pair asked (`Check::turn`): the pair in work, what
/// the turns before it answered, and the key its answer goes to. The
/// reading of the answer began at `start`: everything compared until
/// the turn ends lies between, since the machine takes a pair up only
/// once every pair asked after it is answered.
#[derive(Clone, Copy)]
pub(in crate::comparison) struct Turn<A> {
    left: Value,
    right: Value,
    mode: Mode,
    fit: bool,
    answer: Conversion<A>,
    /// The pair asked, as it was first found: the key its answer goes
    /// to where it is equal.
    first: Option<crate::value::Pair>,
    start: crate::value::ReadingStart,
    /// The steps left where the turn began.
    steps: u64,
    /// A pair compared with its levels aside says nothing of levels.
    keeps_pairs: bool,
    /// The arithmetic is asked of the first pair with a head it reads,
    /// and not again of the pairs that come of it.
    linear_asked: bool,
    /// The turn in work where this one began, back in work once it ends.
    outer: Option<Comparing>,
}

/// The places of `count` pairs, taken first to last: the pairs of a
/// comparison of several are a telescope (the top of the module).
#[derive(Clone, Copy)]
pub(super) struct Cursor {
    taken: u32,
    pub(super) count: u32,
}

impl Cursor {
    pub(super) fn new(count: u32) -> Self {
        Self { taken: 0, count }
    }

    /// The next place, none once every one is taken.
    pub(super) fn next(&mut self) -> Option<u32> {
        if self.taken == self.count {
            return None;
        }
        self.taken += 1;
        Some(self.taken - 1)
    }
}

/// What a rule of conversion does once a pair it asked is answered: an
/// entry of the stack of the machine. Each holds what its rule held
/// across the pair, and the answer of the pairs it compared so far.
pub(super) enum Rest<A> {
    Turn(Turn<A>),
    /// Two runs of arguments, a pair at a time.
    Arguments(ArgumentsRest<A>),
    /// Two function types or tuple types, binder by binder, then the
    /// results and the kinds.
    Binders(BindersRest<A>),
    /// Two telescopes, binder by binder, then the results.
    Telescopes(TelescopesRest<A>),
    /// The sides of two equalities, with the rows found where they are
    /// compared inside rows: the largest rest, and a rare one.
    Sides(Box<SidesRest<A>>),
    /// The rows of two equalities, in work: `of_types` says the pair is
    /// one of `rows_in_work`.
    Rows {
        of_types: bool,
    },
    /// A pair compared with its levels aside (`levels_aside`).
    LevelsAside,
    /// Two values that wait on one head, compared as written: their
    /// spines, then the mentions of the definition at their head.
    Written {
        left: Value,
        right: Value,
    },
    /// Two values that wait and differ as written: equal where their
    /// type has one value.
    UnlessOneValue {
        waiting: Value,
    },
    /// Two values that wait and that neither opens: a cast between two
    /// function types answers by eta where they differ as written.
    Unopened {
        left: Value,
        right: Value,
        mode: Mode,
    },
    /// Two values of one head, opened: at last, the two are one where
    /// their arguments are.
    Opened {
        left: Value,
        right: Value,
    },
    /// What the arguments of two values of one head answered at last,
    /// beside the answer of the two opened.
    AtLast {
        opened: Conversion<A>,
    },
    /// A level of two spines of one shape so far.
    Spine(SpineRest<A>),
    /// What two cases of one term read of their environments.
    Reads(ReadsRest<A>),
    /// Two cases of two terms, arm by arm.
    Arms(ArmsRest<A>),
    /// The two types and the value of two casts.
    Casts(CastsRest<A>),
    /// The fields of a constructor or a tuple against those of a value
    /// that waits (eta); the last is a pair of the turn.
    Eta(EtaRest<A>),
}

/// What is done where the sides of two equalities do not answer.
enum SidesThen {
    /// The outermost pair: its rows are found and compared.
    Outer { left: Value, right: Value },
    /// Inside rows, where a row does not open: the rows found are
    /// compared.
    Inner {
        left: Value,
        right: Value,
        one: crate::types::equality::Equality,
        other: crate::types::equality::Equality,
        rows: (
            Option<crate::types::equality::Row>,
            Option<crate::types::equality::Row>,
        ),
    },
}

pub(in crate::comparison) struct SidesRest<A> {
    one: crate::types::equality::Equality,
    other: crate::types::equality::Equality,
    cursor: Cursor,
    same: bool,
    trial: Trial,
    mode: Mode,
    written: Conversion<A>,
    then: SidesThen,
}

pub(crate) type Answer<T> = Result<T, Wrong>;

impl<'s> Converting<'_, 's> {
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    pub(super) fn compare<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Conversion<A>> {
        self.compare_towards(left, right, mode, false)
    }

    /// Compares two values; `fit` says the left one is to fit the right
    /// one, and not to be it.
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    pub(super) fn compare_towards<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
        fit: bool,
    ) -> Answer<Conversion<A>> {
        self.run(|_, _| {
            Ok(Step::Ask {
                left,
                right,
                mode,
                fit,
            })
        })
    }

    /// One run of the machine: what `begins` pushes and asks, to the
    /// answer of the whole. The turn in work where it began is in work
    /// again where it ends; where it is refused, what the rests set
    /// while their pairs ran (levels aside, the rows in work) is put
    /// back as it was.
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    pub(super) fn run<A: Difference>(
        &mut self,
        begins: impl FnOnce(&mut Self, &mut Vec<Rest<A>>) -> Answer<Step<A>>,
    ) -> Answer<Conversion<A>> {
        let outer = self.kept.comparisons().comparing;
        let levels_aside = self.kept.comparisons().levels_aside;
        let rows_depth = self.kept.comparisons().rows_depth;
        let rows_in_work = self.kept.comparisons().rows_in_work.len();
        let matches_in_work = self.kept.comparisons().matches_in_work.len();
        let mut rests = Vec::new();
        let answer = match begins(self, &mut rests) {
            Ok(step) => self.machine(&mut rests, step),
            Err(wrong) => Err(wrong),
        };
        self.kept.comparisons_mut().comparing = outer;
        if answer.is_err() {
            self.kept.comparisons_mut().levels_aside = levels_aside;
            self.kept.comparisons_mut().rows_depth = rows_depth;
            self.kept
                .comparisons_mut()
                .rows_in_work
                .truncate(rows_in_work);
            self.kept
                .comparisons_mut()
                .matches_in_work
                .truncate(matches_in_work);
        }
        answer
    }

    /// The loop of conversion: a pair asked is a turn pushed, the next
    /// pair of a turn goes on in it, and an answer ends the turn on top
    /// or takes up the rest on top. Nothing nests on the stack of the
    /// thread: what a rule does once a pair is answered waits on the
    /// stack of rests.
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn machine<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut step: Step<A>,
    ) -> Answer<Conversion<A>> {
        loop {
            step = match step {
                Step::Ask {
                    left,
                    right,
                    mode,
                    fit,
                } => {
                    let turn = self.turn_begins(left, right, mode, fit);
                    rests.push(Rest::Turn(turn));
                    self.holds(rests)?;
                    self.turn(rests)?
                }
                Step::Pair {
                    before,
                    left,
                    right,
                    mode,
                    keeps,
                } => {
                    let Some(Rest::Turn(turn)) = rests.last_mut() else {
                        return Err(Wrong::malformed());
                    };
                    turn.answer = self.and(turn.answer, before);
                    (turn.left, turn.right, turn.mode) = (left, right, mode);
                    turn.fit = turn.fit && keeps;
                    self.turn(rests)?
                }
                Step::Answer(answer) => match rests.pop() {
                    None => return Ok(answer),
                    Some(Rest::Turn(turn)) => Step::Answer(self.turn_ends(turn, answer)),
                    Some(rest) => self.resume(rests, rest, answer)?,
                },
            };
        }
    }

    /// The bytes the stack of the machine holds are bounded by those of
    /// the check (`Limits::space`), which no collection changes: a pair
    /// nested deeper than the bound allows is refused, never answered.
    pub(super) fn holds<A>(&self, rests: &[Rest<A>]) -> Answer<()> {
        if rests.len().saturating_mul(size_of::<Rest<A>>()) > self.work.limits().space {
            return Err(Wrong::Bound(luminus_work::run::Budget::Space));
        }
        Ok(())
    }

    fn turn_begins<A>(&mut self, left: Value, right: Value, mode: Mode, fit: bool) -> Turn<A> {
        Turn {
            left,
            right,
            mode,
            fit,
            answer: Conversion::Equal,
            first: None,
            start: self.machine.values().reading_starts(),
            steps: self.machine.steps_left(),
            keeps_pairs: self.kept.comparisons().levels_aside == 0,
            linear_asked: false,
            outer: self.kept.comparisons().comparing,
        }
    }

    /// The turn on top of the stack, taken on to what it asks or
    /// answers.
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn turn<A: Difference>(&mut self, rests: &mut Vec<Rest<A>>) -> Answer<Step<A>> {
        let at = rests.len().wrapping_sub(1);
        let Some(Rest::Turn(turn)) = rests.last() else {
            return Err(Wrong::malformed());
        };
        let mut turn = *turn;
        let step = self.turn_steps(rests, &mut turn);
        rests[at] = Rest::Turn(turn);
        step
    }

    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn turn_steps<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        turn: &mut Turn<A>,
    ) -> Answer<Step<A>> {
        loop {
            let (mut left, mut right, mode, fit) = (turn.left, turn.right, turn.mode, turn.fit);
            // Each turn is a reading of its own: a difference found in
            // it rests on what it read (`different`).
            self.kept.comparisons_mut().comparing = Some(Comparing {
                start: self.machine.values().reading_starts(),
                as_written: mode == Mode::AsWritten,
                left,
                right,
                fit,
            });
            self.machine.step()?;
            left = self.machine.force(self.writer, left)?;
            right = self.machine.force(self.writer, right)?;
            if left == right {
                return Ok(Step::Answer(Conversion::Equal));
            }
            // Two values of a type of one value, before either is opened.
            if self.work.limits().tuning.shortcuts.single {
                // It only ends the turn: where it does not, what it read
                // is no part of the answer.
                let met = self.machine.region().met_mark();
                if self.single(left)? && self.single(right)? {
                    return Ok(Step::Answer(Conversion::Equal));
                }
                self.machine.values().unmet(met);
            }
            // A pair blocked on an unknown holds the other side as found,
            // which whoever solves it solves it with: a call stays the call.
            if mode == Mode::Opened
                && self.machine.flexible(left).is_none()
                && self.machine.flexible(right).is_none()
            {
                // A number is read before it is opened: its weak head, a
                // `match` of its definition stuck on a variable, is no
                // number the reading reads.
                if !turn.linear_asked && (self.is_arithmetic(left) || self.is_arithmetic(right)) {
                    turn.linear_asked = true;
                    let met = self.machine.region().met_mark();
                    if self.linear_one(left, right, true)? == Some(true) {
                        return Ok(Step::Answer(Conversion::Equal));
                    }
                    self.machine.values().unmet(met);
                }
                (left, _) = self.compared_head(left)?;
                (right, _) = self.compared_head(right)?;
                if left == right {
                    return Ok(Step::Answer(Conversion::Equal));
                }
            }
            let pair = (left, right, fit);
            let kept = left.has_node() && right.has_node();
            if kept
                && self.work.limits().tuning.shortcuts.pairs
                && let Some(kept) = self.kept_answer::<crate::memos::Pairs>(pair)
            {
                self.machine.values().answer(kept);
                return Ok(Step::Answer(Conversion::Equal));
            }
            if kept && turn.keeps_pairs && turn.first.is_none() {
                turn.first = Some(pair);
            }
            if !turn.linear_asked && (self.is_arithmetic(left) || self.is_arithmetic(right)) {
                turn.linear_asked = true;
                // It only accepts: where it does not, what it read is no
                // part of the answer the turn goes on to find.
                let met = self.machine.region().met_mark();
                if self.linear_one(left, right, mode != Mode::AsWritten)? == Some(true) {
                    return Ok(Step::Answer(Conversion::Equal));
                }
                self.machine.values().unmet(met);
            }
            match self.compare_heads(rests, left, right, mode, fit)? {
                Step::Pair {
                    before,
                    left,
                    right,
                    mode,
                    keeps,
                } => {
                    turn.answer = self.and(turn.answer, before);
                    (turn.left, turn.right, turn.mode) = (left, right, mode);
                    turn.fit = fit && keeps;
                }
                step @ (Step::Answer(_) | Step::Ask { .. }) => return Ok(step),
            }
        }
    }

    /// A turn ends with what its last pair found. A pair decided in its
    /// own turn, with nothing nested and nothing opened, is decided again
    /// for what a lookup costs: it is not kept. Each turn is a step.
    fn turn_ends<A: Difference>(&mut self, turn: Turn<A>, found: Conversion<A>) -> Conversion<A> {
        let answer = self.and(turn.answer, found);
        let went_past_its_turn = turn.steps.saturating_sub(self.machine.steps_left()) > 1;
        if let (Conversion::Equal, Some(pair)) = (&answer, turn.first)
            && went_past_its_turn
        {
            let reads = self.reads_since(turn.start);
            self.kept
                .memos_mut()
                .keep_answer::<crate::memos::Pairs>(pair, (), reads);
        }
        self.kept.comparisons_mut().comparing = turn.outer;
        answer
    }

    /// A rest taken up with the answer of the pair it asked.
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn resume<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        rest: Rest<A>,
        answer: Conversion<A>,
    ) -> Answer<Step<A>> {
        match rest {
            Rest::Turn(_) => Err(Wrong::malformed()),
            Rest::Arguments(mut rest) => {
                rest.answer = self.and(rest.answer, answer);
                if rest.answer.ends() {
                    return self.arguments_end(rest);
                }
                self.arguments_next(rests, rest)
            }
            Rest::Binders(mut rest) => {
                rest.answer = self.and(rest.answer, answer);
                if rest.position == rest.count || rest.answer.ends() {
                    return self.binders_end(rest);
                }
                let left_binder = self.machine.binder(self.writer, rest.left, rest.position)?;
                let right_binder = self
                    .machine
                    .binder(self.writer, rest.right, rest.position)?;
                let marks = self.marks_one(left_binder.mark, right_binder.mark, rest.type_);
                let next = self.answer_of(marks)?;
                rest.answer = self.and(rest.answer, next);
                if rest.answer.ends() {
                    return self.binders_end(rest);
                }
                let local = self.machine.values().local(rest.type_);
                for frame in rest.frames {
                    self.machine
                        .values()
                        .give_in_frame(frame, rest.position as u32, local);
                }
                rest.position += 1;
                self.binders_next(rests, rest)
            }
            Rest::Telescopes(mut rest) => {
                rest.answer = self.and(rest.answer, answer);
                let Some(parameter) = rest.parameter else {
                    return Ok(Step::Answer(rest.answer));
                };
                if rest.answer.ends() {
                    return Ok(Step::Answer(rest.answer));
                }
                let marks = (
                    self.next_binder(&rest.left)?.mark,
                    self.next_binder(&rest.right)?.mark,
                );
                let held = self.marks_one(marks.0, marks.1, parameter);
                let next = self.answer_of(held)?;
                rest.answer = self.and(rest.answer, next);
                if rest.answer.ends() {
                    return Ok(Step::Answer(rest.answer));
                }
                let variable = self.machine.values().local(parameter);
                self.give(&mut rest.left, variable)?;
                self.give(&mut rest.right, variable)?;
                self.telescopes_next(rests, rest)
            }
            Rest::Sides(mut rest) => {
                rest.written = self.and(rest.written, answer);
                self.sides_next(rests, *rest)
            }
            Rest::Rows { of_types } => {
                self.kept.comparisons_mut().rows_depth -= 1;
                if of_types {
                    self.kept.comparisons_mut().rows_in_work.pop();
                }
                Ok(Step::Answer(answer))
            }
            Rest::LevelsAside => {
                self.kept.comparisons_mut().levels_aside -= 1;
                Ok(Step::Answer(answer))
            }
            Rest::Written { left, right } => self.written_ends(left, right, answer),
            Rest::UnlessOneValue { waiting } => {
                Ok(Step::Answer(self.unless_one_value(answer, waiting)?))
            }
            Rest::Unopened { left, right, mode } => self.unopened_ends(left, right, mode, answer),
            Rest::Opened { left, right } => match answer {
                // At last, the two are one where their arguments are:
                // what the arguments leave blocked is solved from, as
                // their pairs make the two one.
                Conversion::Blocked(_) if self.kept.comparisons().at_last => {
                    rests.push(Rest::AtLast { opened: answer });
                    self.written_begins(rests, left, right, Mode::Lazy)
                }
                Conversion::Equal | Conversion::Apart(_) | Conversion::Blocked(_) => {
                    Ok(Step::Answer(answer))
                }
            },
            Rest::AtLast { opened } => Ok(Step::Answer(match answer {
                Conversion::Apart(_) => opened,
                written @ (Conversion::Equal | Conversion::Blocked(_)) => written,
            })),
            Rest::Spine(rest) => match rest.at {
                SpineAt::Value => {
                    self.spine_level(rests, rest.left, rest.right, rest.mode, answer, true)
                }
                SpineAt::Heads => {
                    let shaped = !answer.differs();
                    self.spine_level(rests, rest.left, rest.right, rest.mode, answer, shaped)
                }
                SpineAt::Below(Some(shaped)) => {
                    self.spine_level(rests, rest.left, rest.right, rest.mode, answer, shaped)
                }
                SpineAt::Below(None) => Err(Wrong::malformed()),
                SpineAt::Last { before, shaped } => {
                    let answer = self.and(before, answer);
                    Ok(Self::spine_answers(rests, answer, shaped))
                }
            },
            Rest::Reads(mut rest) => {
                rest.answer = self.and(rest.answer, answer);
                if rest.answer.ends() {
                    return Ok(Step::Answer(rest.answer));
                }
                self.reads_next(rests, rest)
            }
            Rest::Arms(mut rest) => {
                rest.answer = self.and(rest.answer, answer);
                if rest.answer.ends() {
                    return self.matches_end(rest.answer);
                }
                self.arms_next(rests, rest)
            }
            Rest::Casts(mut rest) => {
                rest.answer = self.and(rest.answer, answer);
                if rest.answer.ends() {
                    return Ok(Step::Answer(rest.answer));
                }
                self.casts_next(rests, rest)
            }
            Rest::Eta(mut rest) => {
                rest.answer = self.and(rest.answer, answer);
                if rest.answer.ends() {
                    // A proof that waits, as a `match` does, against one
                    // that is written.
                    return Ok(Step::Answer(
                        self.unless_one_value(rest.answer, rest.waiting)?,
                    ));
                }
                self.eta_next(rests, rest)
            }
        }
    }

    /// Two values of which one at least is an `Equal`: by what each
    /// stands for, its row (`equality.rs`). None where neither is an
    /// `Equal`.
    ///
    /// The outermost pair is compared by its sides first, where two calls
    /// of one definition are one as written. Inside rows, two sides that
    /// convert give rows that convert, so where both rows open the rows
    /// alone answer, and the sides are compared directly only where a row
    /// does not open (a side that waits, an unknown). The rows of two
    /// equalities whose sides differ deep down are then read once down to
    /// where they differ, O(the nodes read), where comparing the sides
    /// first at each level of the rows read them again at each.
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn compare_equalities<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Option<Step<A>>> {
        let equality = |check: &Self, value: Value| match value
            .as_it_stands()
            .member_applied(check.machine.region())
        {
            Some(rigid) => check.equality_of(rigid),
            None => None,
        };
        let (one, other) = (equality(self, left), equality(self, right));
        if one.is_none() && other.is_none() {
            return Ok(None);
        }
        if let (Some(one), Some(other)) = (one, other)
            && self.kept.comparisons().rows_depth == 0
        {
            let then = SidesThen::Outer { left, right };
            return self.sides_begin(rests, one, other, mode, then).map(Some);
        }
        self.equalities_by_rows(rests, left, right, mode, one, other)
            .map(Some)
    }

    /// The sides of two equalities, compared as written first: what was
    /// tried is given up where they do not show the two one.
    // tidy(bounded): two levels: the sides of two equalities are compared first where no row is in
    // work, and again from the rows only where one is, so the sides begin again from the rows once
    fn sides_begin<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        one: crate::types::equality::Equality,
        other: crate::types::equality::Equality,
        mode: Mode,
        then: SidesThen,
    ) -> Answer<Step<A>> {
        let trial = self.trial();
        let same = self
            .machine
            .same_global(one.former.global(), other.former.global());
        let written = self.equal_if(same);
        let rest = SidesRest {
            one,
            other,
            cursor: Cursor::new(3),
            same,
            trial,
            mode,
            written,
            then,
        };
        self.sides_next(rests, rest)
    }

    // tidy(bounded): two levels: the sides of two equalities are compared first where no row is in
    // work, and again from the rows only where one is, so the sides begin again from the rows once
    fn sides_next<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        mut rest: SidesRest<A>,
    ) -> Answer<Step<A>> {
        if !rest.written.ends()
            && let Some(at) = rest.cursor.next()
        {
            let (one, other) = (rest.one, rest.other);
            let [left, right] = [
                [one.of, other.of],
                [one.left, other.left],
                [one.right, other.right],
            ][at as usize];
            let mode = rest.mode;
            rests.push(Rest::Sides(Box::new(rest)));
            return Ok(Step::Ask {
                left,
                right,
                mode,
                fit: false,
            });
        }
        // The sides of two formers that differ stand at no one place.
        let written = Self::nothing_beside(rest.written, rest.same);
        // As written, what does not show the two one is given up.
        if written.differs() || (rest.mode == Mode::AsWritten && !written.is_equal()) {
            self.give_up(rest.trial);
        }
        if !written.differs() {
            return Ok(Step::Answer(written));
        }
        match rest.then {
            SidesThen::Outer { left, right } => self.equalities_by_rows(
                rests,
                left,
                right,
                rest.mode,
                Some(rest.one),
                Some(rest.other),
            ),
            SidesThen::Inner {
                left,
                right,
                one,
                other,
                rows,
            } => self.equalities_rows(rests, left, right, rest.mode, Some(one), Some(other), rows),
        }
    }

    /// Two equalities by their rows, past their sides as written where
    /// the pair is the outermost.
    // tidy(bounded): two levels: the sides of two equalities are compared first where no row is in
    // work, and again from the rows only where one is, so the sides begin again from the rows once
    fn equalities_by_rows<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
        one: Option<crate::types::equality::Equality>,
        other: Option<crate::types::equality::Equality>,
    ) -> Answer<Step<A>> {
        let row = |check: &mut Self, equality, value| match equality {
            Some(equality) => check.row(equality),
            None => Ok(Some(crate::types::equality::Row::Type(value))),
        };
        let rows = (row(self, one, left)?, row(self, other, right)?);
        if let (Some(one), Some(other)) = (one, other)
            && self.kept.comparisons().rows_depth > 0
            && !matches!(rows, (Some(_), Some(_)))
        {
            let then = SidesThen::Inner {
                left,
                right,
                one,
                other,
                rows,
            };
            return self.sides_begin(rests, one, other, mode, then);
        }
        self.equalities_rows(rests, left, right, mode, one, other, rows)
    }

    /// What two equalities stand for, found.
    #[expect(
        clippy::too_many_arguments,
        reason = "the two values, their equalities and their rows"
    )]
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn equalities_rows<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
        one: Option<crate::types::equality::Equality>,
        other: Option<crate::types::equality::Equality>,
        rows: (
            Option<crate::types::equality::Row>,
            Option<crate::types::equality::Row>,
        ),
    ) -> Answer<Step<A>> {
        let both = one.is_some() && other.is_some();
        // Of two equalities, one that stands for nothing else is compared
        // as it is with what the other stands for:
        // `Equal(natural(a), natural(b))` beside the `Equal(a, b)` of two
        // integers of a fixed type.
        let (one_row, other_row) = match rows {
            (Some(one), Some(other)) => (one, other),
            (Some(one), None) if both => (one, crate::types::equality::Row::Type(right)),
            (None, Some(other)) if both => (crate::types::equality::Row::Type(left), other),
            _ => return Ok(Step::Answer(self.different())),
        };
        // The row of the equality of two applications of a `type` that
        // holds itself holds that equality again. The rows are
        // unfoldings, so two equalities are one where no depth of their
        // rows tells them apart: a pair met inside its own rows is one.
        // This is how two recursive types are compared (recalled, not
        // read: Amadio and Cardelli, "Subtyping recursive types", TOPLAS
        // 1993). Only an equality of types holds itself so: the rows of
        // an equality of values go down the fields of the sides, which
        // end. O(the pairs of types in work) comparisons as written, each
        // a run of its own, which compares nothing but as written.
        let of_types = match one.or(other) {
            Some(equality) => self
                .weak_head(equality.of)?
                .as_it_stands()
                .sort_parts()
                .is_some(),
            None => false,
        };
        if of_types {
            for at in 0..self.kept.comparisons().rows_in_work.len() {
                let [earlier_left, earlier_right] = self.kept.comparisons().rows_in_work[at];
                let trial = self.trial();
                let one: Conversion = self.compare(left, earlier_left, Mode::AsWritten)?;
                let mut same = one.is_equal();
                if same {
                    let other: Conversion = self.compare(right, earlier_right, Mode::AsWritten)?;
                    same = other.is_equal();
                }
                if same {
                    return Ok(Step::Answer(Conversion::Equal));
                }
                self.passed_over(trial);
            }
            self.kept.comparisons_mut().rows_in_work.push([left, right]);
        }
        self.kept.comparisons_mut().rows_depth += 1;
        rests.push(Rest::Rows { of_types });
        self.rows_one(rests, one_row, other_row, mode)
    }

    /// Whether what two equalities stand for is one.
    fn rows_one<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: crate::types::equality::Row,
        right: crate::types::equality::Row,
        mode: Mode,
    ) -> Answer<Step<A>> {
        use crate::types::equality::Row;
        let (left, right) = match (left, right) {
            // A type a row gives is mentioned at no level of its own: an
            // equality is at every level.
            (Row::Type(one), Row::Type(other)) => {
                self.kept.comparisons_mut().levels_aside += 1;
                rests.push(Rest::LevelsAside);
                return Ok(Step::Ask {
                    left: one,
                    right: other,
                    mode,
                    fit: false,
                });
            }
            (Row::Type(type_), row) | (row, Row::Type(type_)) => {
                match self.row_of_binders(type_)? {
                    Some(binders) => (row, binders),
                    None => return Ok(Step::Answer(self.different())),
                }
            }
            pair => pair,
        };
        match (left, right) {
            (Row::Pointwise(one), Row::Pointwise(other)) => {
                self.telescopes_begin(rests, one, other, true, mode)
            }
            (Row::Fields(one, _), Row::Fields(other, _)) => {
                self.telescopes_begin(rests, one, other, false, mode)
            }
            _ => Ok(Step::Answer(self.different())),
        }
    }

    /// Two values that wait, a local or a neutral each.
    // tidy(decides opened_value): a side of a comparison opened: conversion's own step
    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn compare_waiting<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
        fit: bool,
    ) -> Answer<Step<A>> {
        let (Some(left_head), Some(right_head)) = (self.head(left), self.head(right)) else {
            return Err(Wrong::malformed());
        };
        let same = match (left_head, right_head) {
            (Head::Local(left), Head::Local(right)) => left == right,
            (Head::Definition(left), Head::Definition(right)) => {
                self.machine.same_global(left.global(), right.global())
            }
            // Two casts are compared by their parts, and two proofs the
            // checker wrote are one.
            (Head::Cast(_), Head::Cast(_))
            | (Head::Ap(_), Head::Ap(_))
            | (Head::Decided(_), Head::Decided(_)) => true,
            // Two moves are one where they are one term in one place.
            (Head::Unopened(left), Head::Unopened(right)) => {
                let (left, right) = (self.machine.region()[left], self.machine.region()[right]);
                self.machine.same_term(left, right) && left.environment() == right.environment()
            }
            // What two declared members give is compared with the
            // members at their arguments.
            (Head::Member(_), Head::Member(_)) => true,
            // Two join points of one statement of one term, compared by
            // what the term reads of their scopes.
            (Head::Join(left, at), Head::Join(right, there)) => {
                at == there
                    && self
                        .machine
                        .same_term(self.machine.region()[left], self.machine.region()[right])
            }
            _ => false,
        };
        let (left_order, right_order) = (
            self.opening_order(left_head),
            self.opening_order(right_head),
        );
        if mode == Mode::AsWritten {
            return self.written_or_alike(rests, same, left, right, mode);
        }
        // A held definition opens against a value of another head,
        // whatever its arguments, but in a `match` that waits, which
        // opens to no other head (`waiting_match`).
        if !same {
            for (one, one_head, other, left_side) in [
                (left, left_head, right, true),
                (right, right_head, left, false),
            ] {
                if let (Some(neutral), Some(held)) =
                    (one.as_it_stands().neutral(), one_head.definition())
                    && self.machine.only_when_closed(self.writer, held.global())
                    && !self.waiting_match(one)?
                {
                    // Against a number the call is an atom, and the
                    // linear forms, read before, have answered.
                    if self.is_arithmetic(other) {
                        if self.held_step(neutral, false)?.is_none() {
                            return Ok(Step::Answer(self.different()));
                        }
                        break;
                    }
                    let Some(step) = self.held_step(neutral, true)? else {
                        continue;
                    };
                    let (left, right) = if left_side {
                        (step, right)
                    } else {
                        (left, step)
                    };
                    return Ok(Step::Pair {
                        before: Conversion::Equal,
                        left,
                        right,
                        mode,
                        keeps: true,
                    });
                }
            }
        }
        if left_order.is_none() && right_order.is_none() {
            // Neither head opens, but a `match` on a proof may be its
            // branch by its indices.
            let (left_opened, right_opened) = (self.opened_value(left)?, self.opened_value(right)?);
            if left_opened.is_some() || right_opened.is_some() {
                return Ok(Step::Pair {
                    before: Conversion::Equal,
                    left: left_opened.unwrap_or(left),
                    right: right_opened.unwrap_or(right),
                    mode,
                    keeps: true,
                });
            }
            rests.push(Rest::UnlessOneValue { waiting: left });
            return self.written_or_alike(rests, same, left, right, mode);
        }
        if same && mode == Mode::Lazy {
            // Tried as written, in a run of its own that compares nothing
            // but as written: what it kept goes where it does not show
            // the two to be one.
            let trial = self.trial();
            let written: Conversion =
                self.run(|check, rests| check.written_begins(rests, left, right, Mode::AsWritten))?;
            if written.is_equal() {
                return Ok(Step::Answer(Conversion::Equal));
            }
            self.passed_over(trial);
        }
        // Of two different heads the one that opens first is opened, and
        // both where neither comes first; of two of one head, both. A
        // `match` that waits stays as it stands, and then the other side
        // is opened.
        let (open_left, open_right) = if same || mode == Mode::Opened {
            (true, true)
        } else {
            (left_order >= right_order, right_order >= left_order)
        };
        let mut left_side = if open_left {
            self.side_opened(left, mode)?
        } else {
            Opened::Not
        };
        let mut right_side = if open_right {
            self.side_opened(right, mode)?
        } else {
            Opened::Not
        };
        if !same && left_side.value().is_none() && right_side.value().is_none() {
            // The one chosen does not open: the other may.
            if !open_left {
                left_side = self.side_opened(left, mode)?;
            }
            if !open_right {
                right_side = self.side_opened(right, mode)?;
            }
        }
        Ok(match (left_side, right_side) {
            // Two `match`es that wait: by the values they were given and
            // their cases.
            (Opened::Waits, Opened::Waits) => {
                rests.push(Rest::UnlessOneValue { waiting: left });
                return self.cases_alike(rests, left, right, mode);
            }
            (Opened::To(left_value), Opened::To(right_value)) if same => {
                rests.push(Rest::Opened { left, right });
                Step::Ask {
                    left: left_value,
                    right: right_value,
                    mode: Mode::Opened,
                    fit,
                }
            }
            (Opened::To(left_value), _) => Step::Pair {
                before: Conversion::Equal,
                left: left_value,
                right: right_side.value().unwrap_or(right),
                mode,
                keeps: true,
            },
            (_, Opened::To(right_value)) => Step::Pair {
                before: Conversion::Equal,
                left,
                right: right_value,
                mode,
                keeps: true,
            },
            _ => {
                rests.push(Rest::Unopened { left, right, mode });
                return self.written_or_alike(rests, same, left, right, mode);
            }
        })
    }

    // tidy(bounded): two levels: a comparison tried as written runs the machine again, and as
    // written no comparison is tried nor an equality read by its rows (`compare_waiting`,
    // `compare_heads`), so a run begins inside a run once
    fn compare_heads<A: Difference>(
        &mut self,
        rests: &mut Vec<Rest<A>>,
        left: Value,
        right: Value,
        mode: Mode,
        fit: bool,
    ) -> Answer<Step<A>> {
        let (left_unknown, right_unknown) =
            (self.machine.flexible(left), self.machine.flexible(right));
        let headed = match (left_unknown, right_unknown) {
            (Some(unknown), _) => Some((unknown, Side::Left)),
            (None, Some(unknown)) => Some((unknown, Side::Right)),
            (None, None) => None,
        };
        if let Some((unknown, side)) = headed {
            if mode == Mode::AsWritten {
                return Ok(Step::Answer(self.different()));
            }
            // One unknown applied to values that convert is one value
            // whatever it is solved to, as Agda and Lean answer a
            // metavariable against itself at spines that convert: the
            // spines compared, in a run of its own, and passed over where
            // it does not show them one, since the unknown may drop what
            // differs.
            if left_unknown == right_unknown {
                if let (Some(left), Some(right)) = (
                    left.as_it_stands().unknown(),
                    right.as_it_stands().unknown(),
                ) && self.one_reading(left, right)
                {
                    return Ok(Step::Answer(Conversion::Equal));
                }
                let trial = self.trial();
                let written: Conversion =
                    self.run(|check, rests| check.written_begins(rests, left, right, mode))?;
                if written.is_equal() {
                    return Ok(Step::Answer(Conversion::Equal));
                }
                self.passed_over(trial);
            }
            // A reading stuck on the unknown, as a `match` of it, against
            // a value of no unknown that opens to a reading stuck on the
            // same one: the two are compared opened, as Agda compares two
            // terms blocked once both are reduced (`Conversion.hs`,
            // `compareAtom`, `reduceB`). Else the other side stays as it
            // was found, which whoever solves the pair solves it with.
            if left_unknown.is_none() || right_unknown.is_none() {
                let (stuck, other) = match side {
                    Side::Left => (left, right),
                    Side::Right => (right, left),
                };
                if stuck.as_it_stands().unknown().is_none() {
                    let met = self.machine.region().met_mark();
                    let opened = self.weak_head(other)?;
                    if opened != other && self.machine.flexible(opened) == Some(unknown) {
                        let (left, right) = match side {
                            Side::Left => (left, opened),
                            Side::Right => (opened, right),
                        };
                        return Ok(Step::Pair {
                            before: Conversion::Equal,
                            left,
                            right,
                            mode,
                            keeps: true,
                        });
                    }
                    self.machine.values().unmet(met);
                }
            }
            return Ok(Step::Answer(self.blocked(Undecided::new(
                left,
                right,
                unknown,
                Some(side),
                fit,
                self.kept.comparisons().levels_aside > 0,
            ))));
        }
        // A held call whose arguments wait on an unknown, against a number,
        // where it is an atom until they are closed: it waits on the
        // unknown, as a call stuck on one does.
        if mode != Mode::AsWritten {
            let met = self.machine.region().met_mark();
            if let Some(unknown) = self.held_against_number(left, right)? {
                return Ok(Step::Answer(self.blocked_on(unknown)?));
            }
            // Where it answers none, what it read is no part of the answer.
            self.machine.values().unmet(met);
        }
        // What a member with no body gives is read by a rule on it.
        if mode != Mode::AsWritten {
            let read_left = self.declared_call_read(left)?;
            let read_right = self.declared_call_read(right)?;
            if read_left.is_some() || read_right.is_some() {
                return Ok(Step::Pair {
                    before: Conversion::Equal,
                    left: read_left.unwrap_or(left),
                    right: read_right.unwrap_or(right),
                    mode,
                    keeps: true,
                });
            }
        }
        if mode != Mode::AsWritten
            && let Some(next) = self.compare_literals(rests, left, right, mode)?
        {
            return Ok(next);
        }
        let waits = |value: Value| match value.blocking() {
            Blocking::OnAVariable(_) => true,
            Blocking::Whole | Blocking::OnAnUnknown | Blocking::Suspended => false,
        };
        match (waits(left), waits(right)) {
            (true, true) => return self.compare_waiting(rests, left, right, mode, fit),
            (true, false) => return self.compare_with_waiting(rests, left, right, mode, false),
            (false, true) => return self.compare_with_waiting(rests, right, left, mode, true),
            (false, false) => {}
        }
        if mode != Mode::AsWritten
            && let Some(step) = self.compare_equalities(rests, left, right, mode)?
        {
            return Ok(step);
        }
        // A row type against a function type, or another row type: binder
        // by binder, then the two results.
        if left.as_it_stands().over().is_some() || right.as_it_stands().over().is_some() {
            return Ok(match (self.binders_of(left)?, self.binders_of(right)?) {
                (Some(one), Some(other)) => self.telescopes_begin(rests, one, other, true, mode)?,
                _ => Step::Answer(self.different()),
            });
        }
        // A member applied, of any kind, against another.
        let region = self.machine.region();
        if let Some(left) = left.as_it_stands().application(region) {
            let Some(right) = right.as_it_stands().application(region) else {
                return Ok(Step::Answer(self.different()));
            };
            // Two proofs are one, with or without the shortcut that
            // asks it before either is opened (`single`).
            if self.machine.gives_proof(self.writer, left.global())
                && self.machine.gives_proof(self.writer, right.global())
            {
                return Ok(Step::Answer(Conversion::Equal));
            }
            if !self.machine.same_global(left.global(), right.global()) {
                // An array is the list of its cells: it fits a list
                // of the contents of its element.
                if fit {
                    let met = self.machine.region().met_mark();
                    if let Some(next) = self.array_as_cells(left, right, mode)? {
                        return Ok(next);
                    }
                    self.machine.values().unmet(met);
                }
                return Ok(Step::Answer(self.different()));
            }
            let (Some(left_given), Some(right_given)) = (left.arguments(), right.arguments())
            else {
                let bare = left.arguments().is_none() && right.arguments().is_none();
                let one = bare && self.rigids_one(left, right, fit)?;
                return Ok(Step::Answer(self.equal_if(one)));
            };
            // The arguments first: two mentions are one where their
            // arguments are. Where the mentions read one instance
            // nothing is asked, and the last pair is left to the loop.
            let (left_at, right_at) = (left.mention().reading(), right.mention().reading());
            let skipped = self.skipped_positions(left.global(), left_given.count())?;
            if left_at == right_at {
                return self.compare_calls(rests, left_given, right_given, mode, skipped);
            }
            let trial = self.trial();
            let then = ArgumentsThen::Mentions {
                left,
                right,
                fit,
                trial,
            };
            return self.arguments_begin(
                rests,
                left_given,
                right_given,
                left_given.count(),
                mode,
                skipped,
                then,
            );
        }
        // Two values of two kinds differ: each kind of the left reads the
        // right as its own kind or answers that.
        let answer = match left {
            Value::Sort(left, left_level) => {
                let Some((right, right_level)) = right.as_it_stands().sort_parts() else {
                    return Ok(Step::Answer(self.different()));
                };
                let levels = if fit {
                    self.levels_at_most(left_level, 0, right_level)?
                } else {
                    self.levels_equal(left_level, right_level)?
                };
                self.equal_if(left == right && levels)
            }
            Value::FunctionType(left) => {
                let Some(right) = right.as_it_stands().function_type() else {
                    return Ok(Step::Answer(self.different()));
                };
                return self.binders_begin(rests, left, right, mode, fit);
            }
            Value::TupleType(left) => {
                let Some(right) = right.as_it_stands().tuple_type() else {
                    return Ok(Step::Answer(self.different()));
                };
                return self.binders_begin(rests, left, right, mode, false);
            }
            Value::Function(left) => {
                let Some(right) = right.as_it_stands().function() else {
                    return Ok(Step::Answer(self.different()));
                };
                return self.compare_functions(left, right, mode);
            }
            Value::Tuple(left) => {
                let Some(right) = right.as_it_stands().tuple() else {
                    return Ok(Step::Answer(self.different()));
                };
                let (left, right) = (
                    self.machine.region()[left].fields(),
                    self.machine.region()[right].fields(),
                );
                return self.compare_calls(rests, left, right, mode, None);
            }
            // Read before: a member applied, a value that waits, a number
            // or a list.
            Value::Rigid(_)
            | Value::Constructed(_)
            | Value::Local(_)
            | Value::Unknown(_)
            | Value::Neutral(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => self.different(),
        };
        Ok(Step::Answer(answer))
    }

    /// The answer, holding no pair beside a difference where the two
    /// compared are not of one shape.
    pub(super) fn nothing_beside<A: Difference>(
        answer: Conversion<A>,
        shaped: bool,
    ) -> Conversion<A> {
        match answer {
            Conversion::Apart(apart) if !shaped => Conversion::Apart(apart.holding(None)),
            answer @ (Conversion::Equal | Conversion::Apart(_) | Conversion::Blocked(_)) => answer,
        }
    }
}
