//! Opening: forcing a value, opening a neutral one step or to its weak
//! head, and what a neutral waits on.
//!
//! A level that waits for a value which itself waits becomes the
//! elimination of a neutral, and opening the neutral pushes it back. So
//! an evaluation that stops is kept as the spine of a neutral, each link
//! with the cell that holds it opened, and is taken up from there and
//! never run again. Evaluation calls no comparison and is never rolled
//! back inside, so the stack is empty between two runs of the machine;
//! a refusal leaves it as it was.
//!
//! **What a cell keeps.** The cell of a neutral holds the neutral with
//! its head opened one step, which is what lets a comparison try two
//! calls as written. Once an opening ends at a value that is no neutral,
//! with nothing read that a refinement gave, the cell of the neutral it
//! began at holds that value (`Pending::Opening`), and the steps
//! between are held by nothing: a collection drops them (`collect.rs`).
//! A comparison that wants the step makes it again (`stepped`).
//!
//! Time: O(1) to force a value where each cell on the way is filled,
//! and for each step of an opening, which runs in the loop of the
//! machine; whether values are closed as they stand, O(the values
//! reached), each once, on a stack of its own.

use crate::evaluate::machine::{Control, OperandPlace, Pending};
use crate::evaluate::state::State;
use crate::limits::{Shortcut, Wrong};
use crate::value::{
    Arguments, ClosureNode, Elimination, Environment, Head, Neutral, ReadingStart, Since, Value,
};
use luminus_structures::Set;
use luminus_terms::TermBuilder;
use luminus_terms::Unknown;
use luminus_terms::{Declaration, Ends, Read, SequenceStatement, Term};

impl<'s> State<'s> {
    /// Whether values mention no variable and no unknown as they stand,
    /// nothing computed: a literal, a former or a constructor, a tuple or
    /// a call of a member on such values, a binding of one, and a
    /// suspension, a closure or a `match` that waits whose environment
    /// holds only such values. A variable, an unknown and any other form
    /// answer no, which may be wrong only that way: a rule that compares
    /// computes what is suspended and asks again (`Check::is_closed`).
    ///
    /// Time and space: O(the values reached), each once, on a stack of
    /// its own.
    // tidy(ends): each value once, by `seen`
    fn closed_as_they_stand(&mut self, arguments: Arguments) -> Result<bool, Wrong> {
        use crate::value::Elimination;
        let mut stack = Vec::new();
        let mut seen: Set<Value> = Set::default();
        let environment = |region: &crate::value::Region,
                           stack: &mut Vec<Value>,
                           mut at: Environment|
         -> Result<(), Wrong> {
            while let Some(frame) = at.frame {
                for position in 0..at.visible {
                    stack.push(
                        region
                            .frame_value(frame, position)
                            .ok_or(Wrong::malformed())?,
                    );
                }
                at = region.frames[frame.0].parent;
            }
            Ok(())
        };
        let push = |region: &crate::value::Region,
                    stack: &mut Vec<Value>,
                    given: Arguments|
         -> Result<(), Wrong> {
            for value in region.arguments(given) {
                stack.push(value.ok_or(Wrong::malformed())?);
            }
            Ok(())
        };
        push(&self.region, &mut stack, arguments)?;
        while let Some(value) = stack.pop() {
            if !seen.insert(value) {
                continue;
            }
            match value {
                Value::Literal(_) | Value::Sort(..) => {}
                Value::Rigid(rigid) => {
                    if let Some(given) = self.region.rigids[rigid.0].arguments {
                        push(&self.region, &mut stack, given)?;
                    }
                }
                Value::Tuple(tuple) => {
                    push(&self.region, &mut stack, self.region.tuples[tuple.0].fields)?;
                }
                Value::Constructed(constructed) => {
                    let node = self.region.constructeds[constructed.0];
                    push(&self.region, &mut stack, node.arguments)?;
                }
                Value::Local(local) => match self.opened_local(local) {
                    Some(bound) => stack.push(bound),
                    None => return Ok(false),
                },
                Value::Suspended(suspended) => {
                    let node = self.region.suspensions[suspended.0];
                    match node.forced {
                        Some(forced) => stack.push(forced),
                        None => environment(&self.region, &mut stack, node.closure.environment)?,
                    }
                }
                Value::Function(closure)
                | Value::FunctionType(closure)
                | Value::TupleType(closure) => {
                    let environment_of = self.region.closures[closure.0].environment;
                    environment(&self.region, &mut stack, environment_of)?;
                }
                Value::Neutral(start) => {
                    let mut at = Some(start);
                    while let Some(here) = at {
                        let node = self.region.neutrals[here.0];
                        match node.elimination {
                            None => {}
                            Some(Elimination::Apply(given)) => {
                                push(&self.region, &mut stack, given)?
                            }
                            Some(Elimination::Project(_)) => {}
                            Some(Elimination::Case(closure, _)) => {
                                let environment_of = self.region.closures[closure.0].environment;
                                environment(&self.region, &mut stack, environment_of)?;
                            }
                            Some(Elimination::Address(..)) => return Ok(false),
                        }
                        if node.of.is_none() {
                            match node.head {
                                Head::Definition(_) | Head::Member(_) => {}
                                Head::Local(local) => stack.push(Value::Local(local)),
                                Head::Unknown(_)
                                | Head::Cast(_)
                                | Head::Ap(_)
                                | Head::Decided(_)
                                | Head::Unopened(_)
                                | Head::Join(..) => return Ok(false),
                            }
                        }
                        at = node.of;
                    }
                }
                Value::Unknown(_) | Value::Over(_) => return Ok(false),
            }
        }
        Ok(true)
    }

    /// The value with what is suspended computed and a solved unknown at
    /// its head replaced. No definition is opened. O(1) where each cell
    /// on the way is filled.
    pub fn force(&mut self, work: &TermBuilder<'s>, mut value: Value) -> Result<Value, Wrong> {
        loop {
            let kept = match value {
                Value::Suspended(suspended) => self.region.suspensions[suspended.0].forced,
                Value::Unknown(flexible) => {
                    let node = self.region.flexibles[flexible.0];
                    if node.solved.is_none() && work.solution(node.unknown).is_none() {
                        self.region.met(node.unknown);
                        return Ok(value);
                    }
                    node.solved
                }
                Value::Neutral(neutral)
                    if self.region.neutrals[neutral.0].head.unknown().is_some() =>
                {
                    self.region.neutrals[neutral.0].unfolded
                }
                Value::Sort(..)
                | Value::FunctionType(_)
                | Value::Function(_)
                | Value::Rigid(_)
                | Value::Constructed(_)
                | Value::TupleType(_)
                | Value::Tuple(_)
                | Value::Local(_)
                | Value::Neutral(_)
                | Value::Over(_)
                | Value::Literal(_) => return Ok(value),
            };
            match kept {
                Some(kept) => value = kept,
                None => {
                    let forced =
                        self.machine(work, Some(Pending::Forcing), Control::Return(value))?;
                    return Ok(self.read(forced));
                }
            }
        }
    }

    /// A neutral with its head opened one step: the body of the definition
    /// or the solution of the unknown, under the neutral's eliminations.
    /// None where the head is a variable, an unsolved unknown or a
    /// definition whose body is not written yet. Computed once for each
    /// neutral.
    pub fn unfolded(
        &mut self,
        work: &TermBuilder<'s>,
        neutral: Neutral,
    ) -> Result<Option<Value>, Wrong> {
        let kept = self.region.neutrals[neutral.0].unfolded;
        if kept.is_some() {
            return Ok(kept);
        }
        let opened = self.machine(work, None, Control::Unfold(neutral))?;
        Ok((opened != Value::Neutral(neutral)).then_some(opened))
    }

    /// A neutral with its head opened one step, for a comparison that
    /// tries each step as written (`luminus_conversion`, `opened.rs`). Where the
    /// cell holds the weak head, the step is made again: two calls that
    /// meet at one call are then one as written there, and neither is
    /// computed to its end a second time (Lean keeps the weak head of a
    /// term and makes each step of `lazy_delta_reduction` again). What
    /// the step gives has the same weak head, kept in its cell, so each
    /// step after it costs a step too.
    ///
    /// Time: one step of the head, each time it is asked.
    pub fn stepped(
        &mut self,
        work: &TermBuilder<'s>,
        neutral: Neutral,
    ) -> Result<Option<Value>, Wrong> {
        let node = self.region.neutrals[neutral.0];
        let (true, Some(weak)) = (node.whole, node.unfolded) else {
            return self.unfolded(work, neutral);
        };
        // The cell is emptied for the step and given back: the weak
        // head is older than the run, so no collection moves it.
        self.region.neutrals[neutral.0].unfolded = None;
        let step = self.machine(work, None, Control::Unfold(neutral));
        self.region.give_weak_head(neutral, weak);
        let step = step?;
        if let Some(next) = step.as_it_stands().neutral()
            && next != neutral
            && self.region.neutrals[next.0].unfolded.is_none()
        {
            self.region.give_weak_head(next, weak);
        }
        Ok(Some(if step == Value::Neutral(neutral) {
            weak
        } else {
            step
        }))
    }

    /// One step of opening a neutral, the measures before `measure` of
    /// the call it is being asked already: the neutral it eliminates is
    /// opened first, in the loop of the machine, so a long spine nests
    /// nothing. What is read from `since` on says whether the step is
    /// kept.
    pub(super) fn unfold(
        &mut self,
        work: &TermBuilder<'s>,
        neutral: Neutral,
        measure: u32,
        computed: bool,
        since: Since,
    ) -> Result<Control, Wrong> {
        let node = self.region.neutrals[neutral.0];
        if let Some(unfolded) = node.unfolded {
            // A cell that a rule which compares filled, or that read a
            // variable a refinement defined, rests on the refinements
            // in force.
            let rests = node.compared || self.region.rests(node.head);
            if rests {
                self.region.read_refined(None);
            }
            return Ok(Control::Return(unfolded));
        }
        // A call of a function the rules compute: its operands are
        // opened first, each on the stack of the machine.
        // A function computed with no definition has no other way.
        if computed
            && let Some(call) = self.computed_call(work, neutral)
            && (self.takes(Shortcut::Computing) || !call.is_definition())
        {
            let opened = self.operand_slots(&call);
            self.pending.push(Pending::Operand {
                neutral,
                opened,
                position: OperandPlace::FIRST,
                since,
            });
            self.pending.push(self.opening());
            return Ok(Control::Return(
                self.operand(&call, Self::opened_at(&call, 0))?,
            ));
        }
        // A call of a definition that unfolds only on closed arguments
        // opens here where they are closed as they stand; otherwise a rule
        // that compares, which computes them, opens it (`luminus_conversion`,
        // `held.rs`, `held_step`).
        if let (Some(of), Some(arguments)) =
            (node.of, node.elimination.and_then(Elimination::arguments))
            && let crate::value::NeutralNode {
                head,
                of: None,
                elimination: None,
                ..
            } = self.region.neutrals[of.0]
            && let Some(mention) = head.definition()
            && self.only_when_closed(work, mention.global())
            && !self.closed_as_they_stand(arguments)?
        {
            return Ok(Control::Kept(neutral));
        }
        if let (Some(of), Some(arguments)) =
            (node.of, node.elimination.and_then(Elimination::arguments))
            && let crate::value::NeutralNode {
                head,
                of: None,
                elimination: None,
                ..
            } = self.region.neutrals[of.0]
            && let Some((sequence, cursor)) = head.join()
            && let (_, _, Ends::Rest(_)) =
                self.join_statement(work, self.region.closures[sequence.0], cursor)?
        {
            // What the label's rest gives is the value of the call itself:
            // nothing of the call is left to run on it.
            self.pending.push(Pending::Unfolded { neutral, since });
            return self.label_called(work, sequence, cursor, of, arguments);
        }
        if let (Some(of), Some(arguments)) =
            (node.of, node.elimination.and_then(Elimination::arguments))
            && let crate::value::NeutralNode {
                head,
                of: None,
                elimination: None,
                ..
            } = self.region.neutrals[of.0]
            && (head.definition().is_some() || head.join().is_some())
            && let Some((argument, next)) = self.measured(work, head, arguments, measure)?
        {
            self.pending.push(Pending::Piece {
                neutral,
                measure: next,
            });
            self.pending.push(self.opening());
            return Ok(Control::Return(argument));
        }
        Ok(match (node.of, node.head) {
            (Some(of), _) => {
                self.pending.push(Pending::Opened { neutral, since });
                Control::Unfold(of)
            }
            (None, Head::Local(local)) => match self.opened_local(local) {
                Some(opened) => self.opened(neutral, opened, since),
                None => Control::Kept(neutral),
            },
            (None, Head::Unknown(flexible)) => {
                self.pending.push(Pending::Opened { neutral, since });
                match self.solving(work, flexible) {
                    Some(control) => control,
                    None => {
                        self.pending.pop();
                        Control::Kept(neutral)
                    }
                }
            }
            // A cast computes by rules that compare (`cast.rs`), which
            // keep what they find in this cell.
            (None, Head::Unopened(_)) => Control::Kept(neutral),
            (None, Head::Cast(_) | Head::Ap(_) | Head::Decided(_) | Head::Member(_)) => {
                Control::Kept(neutral)
            }
            // A join point is its function under its own name, which is
            // this head: an `unbounded` one never opens.
            (None, Head::Join(sequence, cursor)) => {
                let node = self.region.closures[sequence.0];
                match self.join_statement(work, node, cursor)? {
                    (_, value, Ends::Order(_)) => {
                        let frame = self.region.frame(node.environment, 1);
                        self.region.give_in_frame(frame, 0, Value::Neutral(neutral));
                        self.pending.push(Pending::Opened { neutral, since });
                        Control::Enter(ClosureNode {
                            instance: node.instance,
                            term: value,
                            environment: Environment::of(node.environment, frame, 1),
                        })
                    }
                    // A label opens where it is called (`label_called`).
                    (_, _, Ends::Unbounded | Ends::Rest(_)) => Control::Kept(neutral),
                }
            }
            // A call of an action never reduces.
            (None, Head::Definition(mention)) if self.is_action(work, mention.global()) => {
                Control::Kept(neutral)
            }
            // A function the checker runs opens by a rule that compares,
            // which runs it with the checker's memory to a value form
            // (`constant.rs`, `checked_call`).
            (None, Head::Definition(mention)) if self.runs_in_checker(work, mention) => {
                Control::Kept(neutral)
            }
            // Nor does a definition that may not end.
            (None, Head::Definition(mention)) if self.not_ending(work, mention.global()) => {
                Control::Kept(neutral)
            }
            // Nor does a lemma: what uses it depends on its type alone.
            (None, Head::Definition(mention)) if self.gives_proof(work, mention.global()) => {
                Control::Kept(neutral)
            }
            // Nor does a definition of the block in work whose cycle of
            // calls is not whole: it is not known to end yet.
            (None, Head::Definition(mention))
                if self.block_of(mention.global()).is_none() && {
                    self.region.read_position();
                    !self.whole(work, mention.global().member)
                } =>
            {
                Control::Kept(neutral)
            }
            (None, Head::Definition(mention)) => match self.declaration(work, mention.global()) {
                Some(Declaration::Definition { body, .. }) => {
                    self.pending.push(Pending::Opened { neutral, since });
                    Control::Enter(ClosureNode {
                        instance: mention.reading(),
                        term: body,
                        environment: Environment::EMPTY,
                    })
                }
                Some(Declaration::Declared { .. }) => Control::Kept(neutral),
                _ => return Err(Wrong::malformed()),
            },
        })
    }

    /// What a reading that began at `start` read that may change, the
    /// unknowns asked of `run` (`Region::reads_since`).
    #[inline]
    pub fn reads_since(
        &self,
        work: &TermBuilder<'s>,
        start: ReadingStart,
    ) -> Option<crate::answers::Reads> {
        self.region
            .reads_since(start, |unknown| work.solution(unknown).is_none())
    }

    /// Whether a neutral waits on its head alone: a variable with no
    /// value or an unknown not solved, under calls and projections only
    /// (`NeutralNode::plain`). No rule opens such a spine: evaluation
    /// opens a neutral only through its head, and each step of a rule
    /// that compares reads a cast, a definition, a declared member or a
    /// move at the head, or a `match` on the way (`spine.rs`). Every
    /// level holds the head, so what the spine waits on is read in O(1),
    /// and nothing is kept for it.
    // tidy(decides plain): a spine of calls and projections on a variable opens by no rule
    pub fn waits_on_its_head(&self, work: &TermBuilder<'s>, neutral: Neutral) -> bool {
        let node = &self.region.neutrals[neutral.0];
        node.plain
            && match node.head {
                Head::Local(local) => self.region.locals[local.0].value.is_none(),
                Head::Unknown(flexible) => work
                    .solution(self.region.flexibles[flexible.0].unknown)
                    .is_none(),
                Head::Definition(_)
                | Head::Cast(_)
                | Head::Ap(_)
                | Head::Decided(_)
                | Head::Member(_)
                | Head::Unopened(_)
                | Head::Join(..) => false,
            }
    }

    /// Whether a neutral is kept as waiting, while what was read when it
    /// was found to still holds: by evaluation, or, where `compared`, by
    /// every rule that compares too. One found by a reading whose answer
    /// lasts the check, which read no refinement, no unknown and no member
    /// of the block in work, keeps it itself (`Region::waits_kept`), as
    /// its cell keeps what it opens to; any other is an answer of
    /// `Region::stuck`, the shortcut. What it rested on is read again. A
    /// neutral whose head is an unknown hangs on it.
    pub fn waits(&mut self, work: &TermBuilder<'s>, neutral: Neutral, compared: bool) -> bool {
        if let Some(passed) = self.region.waits_kept(neutral, compared) {
            if passed {
                self.region.passed_a_variable();
            }
            return true;
        }
        if !self.takes(Shortcut::Stuck) {
            return false;
        }
        let kept = self
            .region
            .stuck
            .get(neutral, |unknown| work.solution(unknown).is_none());
        match kept {
            Some(kept) if kept.answer || !compared => {
                self.region.answer(kept);
                true
            }
            _ => false,
        }
    }

    /// Keeps that a neutral waits, with what was read since `start`, and
    /// the unknown at its head where one is: by evaluation, or, where
    /// `compared`, by every rule that compares too. One kept as waiting by
    /// every rule stays so. Where its answer lasts the check, the neutral
    /// keeps it itself (`waits`).
    pub fn keep_waiting(
        &mut self,
        work: &TermBuilder<'s>,
        neutral: Neutral,
        start: ReadingStart,
        compared: bool,
    ) {
        let unsolved = |unknown| work.solution(unknown).is_none();
        if !compared
            && (self.region.waits_kept(neutral, true).is_some()
                || self
                    .region
                    .stuck
                    .get(neutral, unsolved)
                    .is_some_and(|kept| kept.answer))
        {
            return;
        }
        let mut reads = self.reads_since(work, start);
        if let (Some(reads), Some(flexible)) =
            (&mut reads, self.region.neutrals[neutral.0].head.unknown())
        {
            reads.wait_on(self.region.flexibles[flexible.0].unknown);
        }
        if let Some(reads) = reads.as_ref().filter(|reads| reads.lasts_the_check()) {
            self.region.keep_waits(neutral, compared, reads.passed());
            return;
        }
        self.region.stuck.keep(neutral, compared, reads);
    }

    /// A neutral opened towards its weak head, for `Opening`. A neutral
    /// that eliminates an elimination waits on the stack while what it
    /// eliminates is opened to its weak head, and its own elimination
    /// then runs once. One step at a time would run every level of a
    /// spine again at each step of the head under them: the square of
    /// the steps, for a function that calls itself and reads the
    /// answer. Any other neutral is opened one step.
    ///
    /// The cell of the neutral is left alone. It holds one step, which
    /// reads no variable, and what a rule of computation reads on the
    /// way is found through it (`rules_of_computation.rs`). What is found here
    /// may read a variable a branch defined, so it is kept as an answer
    /// (`Region::through`).
    pub(super) fn towards_weak_head(
        &mut self,
        work: &TermBuilder<'s>,
        neutral: Neutral,
    ) -> Control {
        let node = self.region.neutrals[neutral.0];
        let spine = node
            .of
            .filter(|of| node.unfolded.is_none() && self.region.neutrals[of.0].of.is_some());
        let Some(of) = spine else {
            return Control::Unfold(neutral);
        };
        if self.waits_on_its_head(work, neutral) {
            return Control::Kept(neutral);
        }
        if self.takes(Shortcut::Through)
            && let Some(kept) = self
                .region
                .through
                .get(neutral, |unknown| work.solution(unknown).is_none())
        {
            return Control::Return(self.region.answer(kept));
        }
        // A spine found to wait is told so again while nothing it read
        // changed: without it, each level of a spine that waits is
        // walked to its head each time it is asked, and a comparison
        // asks at each level.
        if self.waits(work, neutral, false) {
            return Control::Kept(neutral);
        }
        let start = self.region.reading_starts();
        self.pending.push(Pending::Weak { neutral, start });
        self.pending.push(self.opening());
        Control::Return(Value::Neutral(of))
    }

    /// What a neutral eliminates is opened to a value: the neutral's own
    /// elimination runs on it, and what that gives is kept as the
    /// neutral opened.
    pub(super) fn opened(&mut self, neutral: Neutral, value: Value, since: Since) -> Control {
        match self.region.neutrals[neutral.0].elimination {
            None => {
                self.region.keep_step(neutral, value, since);
            }
            Some(elimination) => {
                self.pending.push(Pending::Unfolded { neutral, since });
                self.pending.push(Pending::Eliminate(elimination));
            }
        }
        Control::Return(value)
    }

    /// Whether a call of a definition, its head and its arguments, waits
    /// on an unknown by its list: an argument at a place of the list
    /// waits on one where it stands, so whether the call unfolds is not
    /// known yet (`Pending::Piece`). A rule that compares opens such a
    /// call one step against a value of another head (`luminus_conversion`,
    /// `held.rs`, `held_call`). Time: the weak head of each argument of the list, to
    /// the first that waits on an unknown.
    pub fn waits_by_its_list(
        &mut self,
        work: &TermBuilder<'s>,
        head: Neutral,
        arguments: Arguments,
    ) -> Result<bool, Wrong> {
        let head = self.region.neutrals[head.0].head;
        let mut measure = 0;
        while let Some((argument, next)) = self.measured(work, head, arguments, measure)? {
            let opened = self.weak_head(work, argument)?;
            if self.region.piece_of(opened).is_some() {
                return Ok(false);
            }
            if self.flexible(opened).is_some() {
                return Ok(true);
            }
            measure = next;
        }
        Ok(false)
    }

    /// The next argument of a call of a definition, from a measure on,
    /// that stands at a parameter its list names, with the measure after
    /// it. A call does not unfold where such an argument is a projection
    /// or an application of a variable that waits (`language/syntax.md`,
    /// Termination): the call goes down by it without taking a
    /// constructor apart, so opening it would open the next call, and
    /// the one after, with no end. Nor does it unfold where such an
    /// argument waits on an unknown, which may be solved to such a piece:
    /// it waits on the unknown, so a value does not follow when its
    /// unknowns were solved (`waits_by_its_list`). O(the measures passed
    /// over).
    fn measured(
        &self,
        work: &TermBuilder<'s>,
        head: Head,
        arguments: Arguments,
        measure: u32,
    ) -> Result<Option<(Value, u32)>, Wrong> {
        let next = |positions: &mut dyn Iterator<Item = Option<u32>>| {
            for (index, position) in positions.enumerate().skip(measure as usize) {
                if let Some(position) = position
                    && let Some(argument) = self.region.argument(arguments, position)
                {
                    return Some((argument, index as u32 + 1));
                }
            }
            None
        };
        Ok(match head {
            Head::Definition(mention) => {
                let global = mention.global();
                let termination = match self.block_of(global) {
                    None => work.termination(global.member),
                    Some(block) => block.termination(global.member),
                };
                termination.and_then(|termination| {
                    next(&mut termination.order.iter().map(|measure| match *measure {
                        luminus_terms::Measure::Parameter(position) => Some(position),
                        luminus_terms::Measure::Rank(_) => None,
                    }))
                })
            }
            Head::Join(sequence, cursor) => {
                let node = self.region.closures[sequence.0];
                match self.join_statement(work, node, cursor)? {
                    (_, _, Ends::Order(order)) => next(&mut order.iter().map(|&at| Some(at))),
                    // A label is never called in its body: a call of it
                    // always opens.
                    (_, _, Ends::Unbounded | Ends::Rest(_)) => None,
                }
            }
            Head::Local(_)
            | Head::Unknown(_)
            | Head::Cast(_)
            | Head::Ap(_)
            | Head::Decided(_)
            | Head::Member(_)
            | Head::Unopened(_) => None,
        })
    }

    /// The type, the function and how it ends of the join point a
    /// sequence binds at a cursor. O(1).
    pub fn join_statement<'a>(
        &'a self,
        work: &'a TermBuilder<'s>,
        sequence: ClosureNode,
        cursor: u32,
    ) -> Result<(Term, Term, Ends<'a>), Wrong>
    where
        's: 'a,
    {
        let Some((statements, _)) = self.form(work, sequence.instance, sequence.term).sequence()
        else {
            return Err(Wrong::malformed());
        };
        match statements.read(statements.at(cursor)) {
            Some((
                SequenceStatement::Join {
                    type_, value, ends, ..
                },
                _,
            )) => Ok((type_, value, ends)),
            _ => Err(Wrong::malformed()),
        }
    }

    /// What an elimination comes to on a value.
    #[inline]
    pub fn eliminate_value(
        &mut self,
        work: &TermBuilder<'s>,
        value: Value,
        elimination: Elimination,
    ) -> Result<Value, Wrong> {
        let waiting = Pending::Eliminate(elimination);
        let value = self.machine(work, Some(waiting), Control::Return(value))?;
        Ok(self.read(value))
    }

    /// The value with definitions and bindings opened until its head is
    /// none.
    #[inline]
    pub fn weak_head(&mut self, work: &TermBuilder<'s>, value: Value) -> Result<Value, Wrong> {
        let opening = self.opening();
        let value = self.machine(work, Some(opening), Control::Return(value))?;
        Ok(self.read(value))
    }

    /// A value a rule reads the head of, given back: where that head is
    /// an unsolved unknown, the unknown is noted for whoever reads it
    /// (`Region::met`). The one place a read notes one, but for `force`
    /// of an unknown itself. Evaluating a term to an unknown reads
    /// nothing of it, and notes nothing.
    fn read(&mut self, value: Value) -> Value {
        if let Some(unknown) = self.flexible(value) {
            self.region.met(unknown);
        }
        value
    }

    /// An opening that begins here.
    pub(super) fn opening(&self) -> Pending {
        Pending::Opening {
            first: None,
            since: self.region.since(),
        }
    }

    /// The unknown at the head of a forced value, if one is.
    #[inline]
    pub fn flexible(&self, value: Value) -> Option<Unknown> {
        match value {
            Value::Unknown(flexible) => Some(self.region.flexibles[flexible.0].unknown),
            Value::Neutral(neutral) => self.region.neutrals[neutral.0]
                .head
                .unknown()
                .map(|flexible| self.region.flexibles[flexible.0].unknown),
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::Rigid(_)
            | Value::Constructed(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Local(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => None,
        }
    }
}
