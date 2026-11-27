//! The conversion as it ran before its machine, nested on the stack of
//! the thread, kept while the machine is built so that the tunings hold
//! the two against each other on every program (`Tuning::nested`). It
//! goes once the machine is whole.
//!
//! Time and space: those of `convert.rs`, but one frame of the thread for
//! each pair waited on.

use luminus_terms::Read as _;
use luminus_terms::{Kinded, Known, OneKind, Term};

use crate::rules::arithmetic::Cancelled;
use crate::rules::check::Check;
use crate::rules::convert::{Comparing, Mode, No};
use crate::rules::equality::Compare;
use crate::rules::evaluate::Arm;
use crate::rules::run::{Conversion, Wrong};
use crate::rules::typing::Telescope;
use crate::rules::undecided::{Difference, Side, Undecided};
use crate::rules::value::{
    Arguments, Closure, Elimination, Environment, Head, LiteralNode, Neutral, Value,
};

/// What comparing one pair comes to.
enum Next<A = No> {
    Answer(Conversion<A>),
    Pair {
        before: Conversion<A>,
        left: Value,
        right: Value,
        mode: Mode,
        keeps: bool,
    },
}

type Answer<T> = Result<T, Wrong>;

impl<'s> Check<'s> {
    fn nested_compare<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Conversion<A>> {
        self.nested_compare_towards(left, right, mode, false)
    }

    pub(crate) fn nested_compare_towards<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
        fit: bool,
    ) -> Answer<Conversion<A>> {
        // The turns of this comparison read from their own starts; the
        // turn that asked it goes on reading from its own once it ends.
        let outer = self.comparing;
        let answer = self.nested(|check| check.nested_compare_pairs(left, right, mode, fit));
        self.comparing = outer;
        answer
    }

    fn nested_compare_pairs<A: Difference>(
        &mut self,
        mut left: Value,
        mut right: Value,
        mut mode: Mode,
        mut fit: bool,
    ) -> Answer<Conversion<A>> {
        let mut answer = Conversion::Equal;
        // The pair asked, as it was first found, and where the reading of
        // its answer began: every turn after reads from there on.
        let mut first = None;
        let start = self.state.region.reading_starts();
        let steps = self.state.steps;
        // A pair compared with its levels aside says nothing of levels.
        let keeps_pairs = self.state.levels_aside == 0;
        // The arithmetic is asked of the first pair with a head it
        // reads, and not again of the pairs that come of it.
        let mut linear_asked = false;
        loop {
            // Each turn is a reading of its own: a difference found in
            // it rests on what it read (`different`).
            self.comparing = Some(Comparing {
                start: self.state.region.reading_starts(),
                as_written: mode == Mode::AsWritten,
                left,
                right,
                fit,
            });
            self.state.step()?;
            left = self.state.force(&self.work, left)?;
            right = self.state.force(&self.work, right)?;
            if left == right {
                break;
            }
            // Two proofs of one proposition, or two tokens, before either
            // is opened.
            if self.state.shortcuts.single {
                // It only ends the turn: where it does not, what it read
                // is no part of the answer.
                let met = self.state.region.met_length();
                if self.single(left)? && self.single(right)? {
                    break;
                }
                self.state.region.unmet(met);
            }
            // A pair blocked on an unknown holds the other side as found,
            // which whoever solves it solves it with: a call stays the call.
            if mode == Mode::Opened
                && self.state.flexible(left).is_none()
                && self.state.flexible(right).is_none()
            {
                left = self.weak_head(left)?;
                right = self.weak_head(right)?;
                if left == right {
                    break;
                }
            }
            let pair = (left, right, fit);
            let kept = left.has_node() && right.has_node();
            if kept
                && self.state.shortcuts.pairs
                && let Some(kept) = self
                    .state
                    .region
                    .pairs
                    .get(pair, |unknown| self.work.solution(unknown).is_none())
            {
                self.state.region.answer(kept);
                break;
            }
            if kept && keeps_pairs && first.is_none() {
                first = Some(pair);
            }
            if !linear_asked && (self.is_arithmetic(left) || self.is_arithmetic(right)) {
                linear_asked = true;
                // It only accepts: where it does not, what it read is no
                // part of the answer the turn goes on to find.
                let met = self.state.region.met_length();
                if self.linear_one(left, right, mode != Mode::AsWritten)? == Some(true) {
                    break;
                }
                self.state.region.unmet(met);
            }
            match self.nested_compare_heads(left, right, mode, fit)? {
                Next::Answer(found) => {
                    answer = self.and(answer, found);
                    break;
                }
                Next::Pair {
                    before,
                    left: next_left,
                    right: next_right,
                    mode: next_mode,
                    keeps,
                } => {
                    answer = self.and(answer, before);
                    (left, right, mode) = (next_left, next_right, next_mode);
                    fit = fit && keeps;
                }
            }
        }
        // A pair decided in its own turn, with nothing nested and nothing
        // opened, is decided again for what a lookup costs: it is not
        // kept. Each turn is a step.
        let went_past_its_turn = steps.saturating_sub(self.state.steps) > 1;
        if let (Conversion::Equal, Some(pair)) = (&answer, first)
            && went_past_its_turn
        {
            let reads = self.reads_since(start);
            self.state.region.pairs.keep(pair, (), reads);
        }
        Ok(answer)
    }

    fn nested_compare_heads<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
        fit: bool,
    ) -> Answer<Next<A>> {
        let headed = match (self.state.flexible(left), self.state.flexible(right)) {
            (Some(unknown), _) => Some((unknown, Side::Left)),
            (None, Some(unknown)) => Some((unknown, Side::Right)),
            (None, None) => None,
        };
        if let Some((unknown, side)) = headed {
            if mode == Mode::AsWritten {
                return Ok(Next::Answer(self.different()));
            }
            return Ok(Next::Answer(self.blocked(Undecided::new(
                left,
                right,
                unknown,
                Some(side),
                fit,
                self.state.levels_aside > 0,
            ))));
        }
        // A held call whose arguments wait on an unknown, against a number,
        // where it is an atom until they are closed: it waits on the
        // unknown, as a call stuck on one does.
        if mode != Mode::AsWritten {
            let met = self.state.region.met_length();
            if let Some(unknown) = self.held_against_number(left, right)? {
                return Ok(Next::Answer(self.blocked_on(unknown)?));
            }
            // Where it answers none, what it read is no part of the answer.
            self.state.region.unmet(met);
        }
        // What a member with no body gives is read by a rule on it.
        if mode != Mode::AsWritten {
            let read_left = self.declared_call_read(left)?;
            let read_right = self.declared_call_read(right)?;
            if read_left.is_some() || read_right.is_some() {
                return Ok(Next::Pair {
                    before: Conversion::Equal,
                    left: read_left.unwrap_or(left),
                    right: read_right.unwrap_or(right),
                    mode,
                    keeps: true,
                });
            }
        }
        if mode != Mode::AsWritten
            && let Some(next) = self.nested_compare_literals(left, right, mode)?
        {
            return Ok(next);
        }
        let waits = |value| matches!(value, Value::Local(_) | Value::Neutral(_));
        match (waits(left), waits(right)) {
            (true, true) => return self.nested_compare_waiting(left, right, mode, fit),
            (true, false) => return self.nested_compare_with_waiting(left, right, mode, false),
            (false, true) => return self.nested_compare_with_waiting(right, left, mode, true),
            (false, false) => {}
        }
        if mode != Mode::AsWritten
            && let Some(answer) = self.nested_compare_equalities(left, right, mode)?
        {
            return Ok(Next::Answer(answer));
        }
        let answer = match (left, right) {
            (Value::Sort(left, left_level), Value::Sort(right, right_level)) => {
                let levels = if fit {
                    self.levels_at_most(left_level, 0, right_level)?
                } else {
                    self.levels_equal(left_level, right_level)?
                };
                self.equal_if(left == right && levels)
            }
            (Value::FunctionType(left), Value::FunctionType(right)) => {
                self.nested_compare_binders(left, right, mode, fit)?
            }
            // A row type against a function type, or another row type:
            // binder by binder, then the two results.
            (Value::Over(_), _) | (_, Value::Over(_)) => {
                match (self.binders_of(left)?, self.binders_of(right)?) {
                    (Some(one), Some(other)) => {
                        let mut compare =
                            |check: &mut Self, one, other| check.nested_compare(one, other, mode);
                        self.nested_telescopes_one(one, other, true, &mut compare)?
                    }
                    _ => self.different(),
                }
            }
            (Value::TupleType(left), Value::TupleType(right)) => {
                self.nested_compare_binders(left, right, mode, false)?
            }
            (Value::Function(left), Value::Function(right)) => {
                self.nested_compare_functions(left, right, mode)?
            }
            (Value::Rigid(left), Value::Rigid(right)) => {
                let (left, right) = (
                    self.state.region.rigids[left.0],
                    self.state.region.rigids[right.0],
                );
                if !self.state.same_global(left.global(), right.global()) {
                    // An array is the list of its cells: it fits a list
                    // of the contents of its element.
                    if fit {
                        let met = self.state.region.met_length();
                        if let Some(next) = self.nested_array_as_cells(left, right, mode)? {
                            return Ok(next);
                        }
                        self.state.region.unmet(met);
                    }
                    return Ok(Next::Answer(self.different()));
                }
                let (Some(left_given), Some(right_given)) = (left.arguments, right.arguments)
                else {
                    let bare = left.arguments.is_none() && right.arguments.is_none();
                    let one = bare && self.rigids_one(left, right, fit)?;
                    return Ok(Next::Answer(self.equal_if(one)));
                };
                // The arguments first: two mentions are one where their
                // arguments are. Where the mentions read one instance
                // nothing is asked, and the last pair is left to the loop.
                let (left_at, right_at) = (left.mention.reading(), right.mention.reading());
                let skipped = self.skipped_positions(left.global(), left_given.count)?;
                if left_at == right_at {
                    return self.nested_compare_calls(left_given, right_given, mode, skipped);
                }
                let trial = self.trial();
                let mut answer = self.nested_compare_arguments(
                    left_given,
                    right_given,
                    left_given.count,
                    mode,
                    skipped,
                )?;
                // The two mentions are one beside their arguments: where
                // those are blocked, the answer is once they are solved.
                if !answer.differs() && !self.rigids_one(left, right, fit)? {
                    answer = self.different();
                }
                if answer.differs() {
                    self.give_up(trial);
                }
                answer
            }
            (Value::Tuple(left), Value::Tuple(right)) => {
                let (left, right) = (
                    self.state.region.tuples[left.0].fields,
                    self.state.region.tuples[right.0].fields,
                );
                return self.nested_compare_calls(left, right, mode, None);
            }
            _ => self.different(),
        };
        Ok(Next::Answer(answer))
    }

    fn nested_array_as_cells<A: Difference>(
        &mut self,
        array: crate::rules::value::RigidNode,
        list: crate::rules::value::RigidNode,
        mode: Mode,
    ) -> Answer<Option<Next<A>>> {
        let is_array = matches!(
            self.known_name(array.global()),
            Some(Known::Former {
                table: Some(luminus_terms::Table::Array),
                ..
            })
        );
        if !is_array || self.known_name(list.global()) != Some(Known::List) {
            return Ok(None);
        }
        let (Some(array_given), Some(list_given)) = (array.arguments, list.arguments) else {
            return Ok(None);
        };
        if array_given.count != 2 || list_given.count != 1 {
            return Ok(None);
        }
        let held = self
            .state
            .region
            .value(array_given.start)
            .ok_or(Wrong::Malformed)?;
        let of = self
            .state
            .region
            .value(list_given.start)
            .ok_or(Wrong::Malformed)?;
        let of = self.state.force(&self.work, of)?;
        let content = if self.state.flexible(of).is_some() {
            match self.library_applied(
                crate::rules::stated::StatedRow::Content,
                Known::Content,
                &[held],
            )? {
                Some(content) => content,
                None => return Ok(None),
            }
        } else {
            match self.known_applied(of)? {
                Some((Known::Content, given)) if given.len() == 1 => {
                    return Ok(Some(Next::Pair {
                        before: Conversion::Equal,
                        left: held,
                        right: given[0],
                        mode,
                        keeps: false,
                    }));
                }
                _ => return Ok(None),
            }
        };
        Ok(Some(Next::Pair {
            before: Conversion::Equal,
            left: content,
            right: of,
            mode,
            keeps: false,
        }))
    }

    fn nested_compare_literals<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Option<Next<A>>> {
        let node = |check: &Self, value| match value {
            Value::Literal(literal) => Some(check.state.region.literals[literal.0]),
            _ => None,
        };
        let pair = |left, right| Next::Pair {
            before: Conversion::Equal,
            left,
            right,
            mode,
            keeps: false,
        };
        let (left_node, right_node) = (node(self, left), node(self, right));
        if !self.is_natural_literal(left) && !self.is_natural_literal(right) {
            return Ok(match (left_node, right_node) {
                (
                    Some(LiteralNode::Word {
                        negative: left_negative,
                        magnitude: left_magnitude,
                        ..
                    }),
                    Some(LiteralNode::Word {
                        negative: right_negative,
                        magnitude: right_magnitude,
                        ..
                    }),
                ) => {
                    let same = left_negative == right_negative
                        && *self.state.region.words(left_magnitude)
                            == *self.state.region.words(right_magnitude);
                    Some(Next::Answer(self.equal_if(same)))
                }
                (
                    Some(LiteralNode::List {
                        items: left_items,
                        repeated: None,
                        ..
                    }),
                    Some(LiteralNode::List {
                        items: right_items,
                        repeated: None,
                        ..
                    }),
                ) => Some(if left_items.count == right_items.count {
                    self.nested_compare_calls(left_items, right_items, mode, None)?
                } else {
                    Next::Answer(self.different())
                }),
                // One item repeated as many times on each side is that
                // item on each side; any other pair with a repeat is
                // compared a copy at a time.
                (
                    Some(LiteralNode::List {
                        items: left_items,
                        repeated: Some(left_count),
                        ..
                    }),
                    Some(LiteralNode::List {
                        items: right_items,
                        repeated: Some(right_count),
                        ..
                    }),
                ) if *self.state.region.words(left_count)
                    == *self.state.region.words(right_count) =>
                {
                    Some(self.nested_compare_calls(left_items, right_items, mode, None)?)
                }
                (Some(LiteralNode::List { .. }), Some(LiteralNode::List { .. })) => Some(pair(
                    self.state.constructor_form(&self.work, left)?,
                    self.state.constructor_form(&self.work, right)?,
                )),
                (Some(LiteralNode::List { .. }), None) if matches!(right, Value::Rigid(_)) => {
                    Some(pair(self.state.constructor_form(&self.work, left)?, right))
                }
                (None, Some(LiteralNode::List { .. })) if matches!(left, Value::Rigid(_)) => {
                    Some(pair(left, self.state.constructor_form(&self.work, right)?))
                }
                _ => None,
            });
        }
        let Some(cancelled) = self.cancelled(left, right)? else {
            return Ok(None);
        };
        // What is left of two closed numbers, or of a closed number
        // against more than a value: zero is never more than anything.
        let Some(Cancelled {
            one,
            other,
            left: left_now,
            right: right_now,
            dropped,
        }) = cancelled
        else {
            return Ok(Some(Next::Answer(self.different())));
        };
        // A value that waits against a number above it, with nothing
        // dropped and no unknown to solve, is another value.
        let waits = |check: &Self, value| {
            !matches!(value, Value::Literal(_)) && check.state.flexible(value).is_none()
        };
        Ok(Some(
            if !dropped
                && ((waits(self, left_now) && !other.closed.is_empty())
                    || (waits(self, right_now) && !one.closed.is_empty())
                    || (waits(self, left_now) && other.rest.is_none())
                    || (waits(self, right_now) && one.rest.is_none()))
            {
                Next::Answer(self.different())
            } else {
                pair(left_now, right_now)
            },
        ))
    }

    fn nested_compare_equalities<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Option<Conversion<A>>> {
        let equality = |check: &Self, value| match value {
            Value::Rigid(rigid) => check.equality_of(check.state.region.rigids[rigid.0]),
            _ => None,
        };
        let (one, other) = (equality(self, left), equality(self, right));
        if one.is_none() && other.is_none() {
            return Ok(None);
        }
        let as_sides = |check: &mut Self,
                        one: crate::rules::equality::Equality,
                        other: crate::rules::equality::Equality,
                        mode|
         -> Answer<Conversion<A>> {
            let trial = check.trial();
            let same = check
                .state
                .same_global(one.former.global(), other.former.global());
            let mut written = check.equal_if(same);
            for (one, other) in [
                (one.of, other.of),
                (one.left, other.left),
                (one.right, other.right),
            ] {
                if written.ends() {
                    break;
                }
                let next = check.nested_compare(one, other, mode)?;
                written = check.and(written, next);
            }
            // The sides of two formers that differ stand at no one place.
            let written = Self::nothing_beside(written, same);
            // As written, what does not show the two one is given up.
            if written.differs() || (mode == Mode::AsWritten && !written.is_equal()) {
                check.give_up(trial);
            }
            Ok(written)
        };
        if let (Some(one), Some(other)) = (one, other)
            && self.state.rows_depth == 0
        {
            let written = as_sides(self, one, other, mode)?;
            if !written.differs() {
                return Ok(Some(written));
            }
        }
        let row = |check: &mut Self, equality, value| match equality {
            Some(equality) => check.row(equality),
            None => Ok(Some(crate::rules::equality::Row::Type(value))),
        };
        let both = one.is_some() && other.is_some();
        let rows = (row(self, one, left)?, row(self, other, right)?);
        if let (Some(one), Some(other)) = (one, other)
            && self.state.rows_depth > 0
            && !matches!(rows, (Some(_), Some(_)))
        {
            let written = as_sides(self, one, other, mode)?;
            if !written.differs() {
                return Ok(Some(written));
            }
        }
        // Of two equalities, one that stands for nothing else is compared
        // as it is with what the other stands for:
        // `Equal(natural(a), natural(b))` beside the `Equal(a, b)` of two
        // integers of a fixed type.
        let (one_row, other_row) = match rows {
            (Some(one), Some(other)) => (one, other),
            (Some(one), None) if both => (one, crate::rules::equality::Row::Type(right)),
            (None, Some(other)) if both => (crate::rules::equality::Row::Type(left), other),
            _ => return Ok(Some(self.different())),
        };
        // The row of the equality of two applications of a `type` that
        // holds itself holds that equality again. The rows are
        // unfoldings, so two equalities are one where no depth of their
        // rows tells them apart: a pair met inside its own rows is one.
        // This is how two recursive types are compared (recalled, not
        // read: Amadio and Cardelli, "Subtyping recursive types", TOPLAS
        // 1993). Only an equality of types holds itself so: the rows of
        // an equality of values go down the fields of the sides, which
        // end. O(the pairs of types in work) comparisons as written.
        let of_types = match one.or(other) {
            Some(equality) => matches!(self.weak_head(equality.of)?, Value::Sort(..)),
            None => false,
        };
        if of_types {
            for at in 0..self.state.rows_in_work.len() {
                let [earlier_left, earlier_right] = self.state.rows_in_work[at];
                let trial = self.trial();
                let same = self
                    .nested_compare::<No>(left, earlier_left, Mode::AsWritten)?
                    .is_equal()
                    && self
                        .nested_compare::<No>(right, earlier_right, Mode::AsWritten)?
                        .is_equal();
                if same {
                    return Ok(Some(Conversion::Equal));
                }
                self.passed_over(trial);
            }
            self.state.rows_in_work.push([left, right]);
        }
        self.state.rows_depth += 1;
        let answer = self.nested_rows_one(one_row, other_row, mode);
        self.state.rows_depth -= 1;
        if of_types {
            self.state.rows_in_work.pop();
        }
        answer.map(Some)
    }

    fn nested_rows_one<A: Difference>(
        &mut self,
        left: crate::rules::equality::Row,
        right: crate::rules::equality::Row,
        mode: Mode,
    ) -> Answer<Conversion<A>> {
        use crate::rules::equality::Row;
        let mut compare = |check: &mut Self, one, other| check.nested_compare(one, other, mode);
        match (left, right) {
            // A type a row gives is mentioned at no level of its own: an
            // equality is at every level.
            (Row::Type(one), Row::Type(other)) => {
                self.levels_aside(|check| check.nested_compare(one, other, mode))
            }
            (Row::Type(type_), row) | (row, Row::Type(type_)) => {
                match self.row_of_binders(type_)? {
                    Some(binders) => self.nested(|check| check.nested_rows_one(row, binders, mode)),
                    None => Ok(self.different()),
                }
            }
            (Row::Pointwise(one), Row::Pointwise(other)) => {
                self.nested_telescopes_one(one, other, true, &mut compare)
            }
            (Row::Fields(one, _), Row::Fields(other, _)) => {
                self.nested_telescopes_one(one, other, false, &mut compare)
            }
            _ => Ok(self.different()),
        }
    }

    pub(crate) fn nested_written_one<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Conversion<A>> {
        let written = self.nested_compare_spines_of(left, right, mode)?;
        if written.differs() {
            return Ok(written);
        }
        // The two mentions are one beside their spines: where those are
        // blocked, the answer is once they are solved.
        let (Some(Head::Definition(left_mention)), Some(Head::Definition(right_mention))) =
            (self.head(left), self.head(right))
        else {
            return Ok(written);
        };
        let kind = if self.is_call(left) && self.is_call(right) {
            OneKind::Calls
        } else {
            OneKind::Mentions
        };
        let one = self.mentions_one(left_mention, right_mention, kind)?;
        let next = self.equal_if(one);
        Ok(self.and(written, next))
    }

    fn nested_compare_waiting<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
        fit: bool,
    ) -> Answer<Next<A>> {
        let (Some(left_head), Some(right_head)) = (self.head(left), self.head(right)) else {
            return Err(Wrong::Malformed);
        };
        let same = match (left_head, right_head) {
            (Head::Local(left), Head::Local(right)) => left == right,
            (Head::Definition(left), Head::Definition(right)) => {
                self.state.same_global(left.global(), right.global())
            }
            // Two casts are compared by their parts, and two proofs the
            // checker wrote are one.
            (Head::Cast(_), Head::Cast(_))
            | (Head::Ap(_), Head::Ap(_))
            | (Head::Decided(_), Head::Decided(_)) => true,
            // Two moves are one where they are one term in one place.
            (Head::Unopened(left), Head::Unopened(right)) => {
                let (left, right) = (
                    self.state.region.closures[left.0],
                    self.state.region.closures[right.0],
                );
                self.state.same_term(left, right) && left.environment == right.environment
            }
            // What two declared members give is compared with the
            // members at their arguments.
            (Head::Member(_), Head::Member(_)) => true,
            // Two join points of one statement of one term, compared by
            // what the term reads of their scopes.
            (Head::Join(left, at), Head::Join(right, there)) => {
                at == there
                    && self.state.same_term(
                        self.state.region.closures[left.0],
                        self.state.region.closures[right.0],
                    )
            }
            _ => false,
        };
        let (left_order, right_order) = (
            self.opening_order(left_head),
            self.opening_order(right_head),
        );
        if mode == Mode::AsWritten {
            return Ok(Next::Answer(if same {
                self.nested_written_one(left, right, mode)?
            } else {
                self.nested_matches_alike(left, right, mode)?
            }));
        }
        // A held definition opens against a value of another head,
        // whatever its arguments.
        if !same {
            for (one, one_head, other, left_side) in [
                (left, left_head, right, true),
                (right, right_head, left, false),
            ] {
                if let (Value::Neutral(neutral), Head::Definition(held)) = (one, one_head)
                    && self.state.only_when_closed(&self.work, held.global())
                {
                    // Against a number the call is an atom, and the
                    // linear forms, read before, have answered.
                    if self.is_arithmetic(other) {
                        if self.held_step(neutral, false)?.is_none() {
                            return Ok(Next::Answer(self.different()));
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
                    return Ok(Next::Pair {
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
                return Ok(Next::Pair {
                    before: Conversion::Equal,
                    left: left_opened.unwrap_or(left),
                    right: right_opened.unwrap_or(right),
                    mode,
                    keeps: true,
                });
            }
            let written = if same {
                self.nested_written_one(left, right, mode)?
            } else {
                self.nested_matches_alike(left, right, mode)?
            };
            return Ok(Next::Answer(self.unless_one_value(written, left)?));
        }
        if same && mode == Mode::Lazy {
            // Tried as written: what it kept goes where it does not show
            // the two to be one.
            let trial = self.trial();
            if self
                .nested_written_one::<No>(left, right, Mode::AsWritten)?
                .is_equal()
            {
                return Ok(Next::Answer(Conversion::Equal));
            }
            self.passed_over(trial);
        }
        // Of two different heads the one that opens first is opened, and
        // both where neither comes first; of two of one head, both.
        let (open_left, open_right) = if same || mode == Mode::Opened {
            (true, true)
        } else {
            (left_order >= right_order, right_order >= left_order)
        };
        let mut left_opened = if open_left {
            self.opened_side(left, mode)?
        } else {
            None
        };
        let mut right_opened = if open_right {
            self.opened_side(right, mode)?
        } else {
            None
        };
        if left_opened.is_none() && right_opened.is_none() && !same {
            // The one chosen does not open: the other may.
            left_opened = self.opened_side(left, mode)?;
            right_opened = self.opened_side(right, mode)?;
        }
        Ok(match (left_opened, right_opened) {
            (None, None) => {
                let written = if same {
                    self.nested_written_one(left, right, mode)?
                } else {
                    self.nested_matches_alike(left, right, mode)?
                };
                // A cast that waits between two function types is a
                // function up to eta: both are called on new variables,
                // where the cast computes.
                if written.differs() {
                    let between = match self.cast_to_function(left)? {
                        Some(to) => Some(to),
                        None => self.cast_to_function(right)?,
                    };
                    if let Some(to) = between {
                        let mut telescope = self.telescope_of(to)?;
                        let count = telescope.count();
                        let given = self.state.region.reserve(count as usize);
                        for position in 0..count {
                            let variable = self.bind(&mut telescope)?;
                            self.state.region.give(given.start + position, variable);
                        }
                        return Ok(Next::Pair {
                            before: Conversion::Equal,
                            left: self.state.applied(&self.work, left, given)?,
                            right: self.state.applied(&self.work, right, given)?,
                            mode,
                            keeps: false,
                        });
                    }
                }
                Next::Answer(self.unless_one_value(written, left)?)
            }
            (Some(left_value), Some(right_value)) if same => {
                let opened =
                    self.nested_compare_towards(left_value, right_value, Mode::Opened, fit)?;
                // At last, the two are one where their arguments are: what
                // the arguments leave blocked is solved from, as their
                // pairs make the two one.
                Next::Answer(match opened {
                    Conversion::Blocked(_) if self.state.at_last => {
                        match self.nested_written_one(left, right, Mode::Lazy)? {
                            Conversion::Apart(_) => opened,
                            written => written,
                        }
                    }
                    _ => opened,
                })
            }
            (left_value, right_value) => Next::Pair {
                before: Conversion::Equal,
                left: left_value.unwrap_or(left),
                right: right_value.unwrap_or(right),
                mode,
                keeps: true,
            },
        })
    }

    fn nested_compare_with_waiting<A: Difference>(
        &mut self,
        waiting: Value,
        other: Value,
        mode: Mode,
        right: bool,
    ) -> Answer<Next<A>> {
        if mode == Mode::AsWritten {
            return Ok(Next::Answer(self.different()));
        }
        match self.nested_compare_with_waiting_by_eta(waiting, other, mode, right)? {
            // A proof that waits, as a `match` does, against one that is
            // written.
            Next::Answer(written @ Conversion::Apart(_)) => {
                Ok(Next::Answer(self.unless_one_value(written, waiting)?))
            }
            next => Ok(next),
        }
    }

    fn nested_compare_with_waiting_by_eta<A: Difference>(
        &mut self,
        waiting: Value,
        other: Value,
        mode: Mode,
        right: bool,
    ) -> Answer<Next<A>> {
        // Nothing is tried as written against a value that does not
        // wait, so the one that waits is opened to its weak head at
        // once: a step at a time would run each level of its spine
        // again at every step of the head (`evaluate.rs`,
        // `towards_weak_head`).
        let mut opened = self.weak_head(waiting)?;
        // A held definition opens against a value that does not wait,
        // whatever its arguments, but a number, where it is an atom.
        if opened == waiting
            && let Value::Neutral(neutral) = waiting
            && !self.is_arithmetic(other)
            && let Some(step) = self.held_step(neutral, true)?
        {
            opened = step;
        }
        if opened != waiting {
            let (left, right) = if right {
                (other, opened)
            } else {
                (opened, other)
            };
            return Ok(Next::Pair {
                before: Conversion::Equal,
                left,
                right,
                mode,
                keeps: true,
            });
        }
        let (fields, skipped) = match other {
            Value::Function(function) => {
                return self.nested_compare_with_function(waiting, function, mode);
            }
            Value::Tuple(tuple) => {
                let fields = self.state.region.tuples[tuple.0].fields;
                let Some(record) = self.record_of(waiting)? else {
                    return Ok(Next::Answer(self.different()));
                };
                if record.constructor.is_some() || record.fields() != fields.count {
                    return Ok(Next::Answer(self.different()));
                }
                (fields, 0)
            }
            Value::Rigid(rigid) => {
                let rigid = self.state.region.rigids[rigid.0];
                // An equality against a type that waits: what it stands
                // for, where that is a type of its own.
                if let Some(equality) = self.equality_of(rigid) {
                    return Ok(match self.row(equality)? {
                        Some(crate::rules::equality::Row::Type(type_)) => {
                            let (left, right) = if right {
                                (type_, waiting)
                            } else {
                                (waiting, type_)
                            };
                            Next::Pair {
                                before: Conversion::Equal,
                                left,
                                right,
                                mode,
                                keeps: false,
                            }
                        }
                        _ => Next::Answer(self.different()),
                    });
                }
                let Some(record) = self.record_of(waiting)? else {
                    return Ok(Next::Answer(self.different()));
                };
                let same = record.constructor.is_some_and(|constructor| {
                    self.state.same_global(constructor.global(), rigid.global())
                });
                let fields = rigid.arguments.unwrap_or(Arguments::NONE);
                if !same || fields.count != record.parameters + record.fields() {
                    return Ok(Next::Answer(self.different()));
                }
                (fields, record.parameters)
            }
            _ => return Ok(Next::Answer(self.different())),
        };
        // Each field against that field of the value that waits; the last
        // pair is left to the caller's loop.
        let count = fields.count - skipped;
        let mut answer = Conversion::Equal;
        for field in 0..count {
            let written = self
                .state
                .region
                .value(fields.start + skipped + field)
                .ok_or(Wrong::Malformed)?;
            let projected = self.state.project(&self.work, waiting, field)?;
            if field + 1 == count {
                return Ok(Next::Pair {
                    before: answer,
                    left: written,
                    right: projected,
                    mode,
                    keeps: false,
                });
            }
            let next = self.nested_compare(written, projected, mode)?;
            answer = self.and(answer, next);
            if answer.ends() {
                break;
            }
        }
        Ok(Next::Answer(answer))
    }

    fn nested_compare_with_function<A: Difference>(
        &mut self,
        waiting: Value,
        function: Closure,
        mode: Mode,
    ) -> Answer<Next<A>> {
        let mut telescope = self.telescope_of(function)?;
        let count = telescope.count();
        let given = self.state.region.reserve(count as usize);
        for position in 0..count {
            let variable = self.bind(&mut telescope)?;
            self.state.region.give(given.start + position, variable);
        }
        let body = self.result(&telescope)?;
        let applied = self.state.applied(&self.work, waiting, given)?;
        Ok(Next::Pair {
            before: Conversion::Equal,
            left: body,
            right: applied,
            mode,
            keeps: false,
        })
    }

    fn nested_compare_spines_of<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Conversion<A>> {
        match (left, right) {
            (Value::Neutral(left), Value::Neutral(right)) => {
                self.nested_compare_spines(left, right, mode)
            }
            _ => Ok(self.equal_if(left == right)),
        }
    }

    fn nested_compare_spines<A: Difference>(
        &mut self,
        left: Neutral,
        right: Neutral,
        mode: Mode,
    ) -> Answer<Conversion<A>> {
        Ok(self.nested_spines_compared(left, right, mode)?.0)
    }

    fn nested_spines_compared<A: Difference>(
        &mut self,
        left: Neutral,
        right: Neutral,
        mode: Mode,
    ) -> Answer<(Conversion<A>, bool)> {
        if left == right {
            return Ok((Conversion::Equal, true));
        }
        let (left, right) = (
            self.state.region.neutrals[left.0],
            self.state.region.neutrals[right.0],
        );
        // What two `match`es wait on is compared as two values, so two
        // proofs are one whatever their heads; any other elimination is
        // of one head, compared from the head outward.
        let by_value = matches!(
            (left.elimination, right.elimination),
            (Some(Elimination::Match(_)), Some(Elimination::Match(_)))
                | (Some(Elimination::Take(..)), Some(Elimination::Take(..)))
        );
        let (before, shaped) = if by_value {
            let (left, right) = (
                left.eliminated().ok_or(Wrong::Malformed)?,
                right.eliminated().ok_or(Wrong::Malformed)?,
            );
            (self.nested_compare(left, right, mode)?, true)
        } else {
            match (left.of, right.of) {
                // Two heads: one variable or one definition, as whoever
                // asks has seen, or two casts, compared by their parts.
                (None, None) => {
                    let heads = match (left.head, right.head) {
                        (Head::Member(one), Head::Member(other)) if one != other => {
                            self.nested_compare(Value::Rigid(one), Value::Rigid(other), mode)?
                        }
                        (Head::Join(one, at), Head::Join(other, there)) if one != other => {
                            let node = self.state.region.closures[one.0];
                            if at != there
                                || !self
                                    .state
                                    .same_term(node, self.state.region.closures[other.0])
                            {
                                self.different()
                            } else {
                                let before = self.state.names_before(&self.work, node, at)?;
                                self.nested_compare_matches(one, other, before, None, mode)?
                            }
                        }
                        (Head::Cast(one), Head::Cast(other)) if one != other => {
                            let mut answer = Conversion::Equal;
                            for (one, other) in self.cast_parts(one, other) {
                                let next = self.nested_compare(one, other, mode)?;
                                answer = self.and(answer, next);
                                if answer.ends() {
                                    break;
                                }
                            }
                            answer
                        }
                        _ => Conversion::Equal,
                    };
                    let one = !heads.differs();
                    (heads, one)
                }
                (Some(left), Some(right)) => {
                    self.nested(|check| check.nested_spines_compared(left, right, mode))?
                }
                _ => (self.different(), false),
            }
        };
        let shaped = shaped
            && match (left.elimination, right.elimination) {
                (None, None)
                | (Some(Elimination::Match(_)), Some(Elimination::Match(_)))
                | (Some(Elimination::Take(..)), Some(Elimination::Take(..))) => true,
                (Some(Elimination::Apply(one)), Some(Elimination::Apply(other))) => {
                    one.count == other.count
                }
                (Some(Elimination::Project(one)), Some(Elimination::Project(other)))
                | (Some(Elimination::Address(_, one)), Some(Elimination::Address(_, other))) => {
                    one == other
                }
                _ => false,
            };
        if before.ends() || (A::GOES_ON && !shaped && before.differs()) {
            return Ok((Self::nothing_beside(before, shaped), shaped));
        }
        let last = match (left.elimination, right.elimination) {
            (None, None) => Conversion::Equal,
            (Some(Elimination::Apply(given)), Some(Elimination::Apply(right))) => {
                // The arguments a definition is called on first are at
                // the binders it declares.
                let skipped = match (left.head, left.of) {
                    (Head::Definition(mention), Some(of))
                        if self.state.region.neutrals[of.0].of.is_none() =>
                    {
                        self.skipped_positions(mention.global(), given.count)?
                    }
                    _ => None,
                };
                self.nested_compare_arguments(given, right, given.count, mode, skipped)?
            }
            (Some(Elimination::Match(closure)), Some(Elimination::Match(other))) => {
                let waited = left.eliminated().ok_or(Wrong::Malformed)?;
                self.nested_compare_matches(closure, other, 0, Some(waited), mode)?
            }
            (Some(Elimination::Take(closure, stopped)), Some(Elimination::Take(other, at))) => {
                let waited = left.eliminated().ok_or(Wrong::Malformed)?;
                self.nested_compare_takes((closure, stopped), (other, at), waited, mode)?
            }
            (Some(Elimination::Project(left)), Some(Elimination::Project(right))) => {
                self.equal_if(left == right)
            }
            // The type of the address of a field is that of the field of
            // the record at the address: the two addresses compare by it.
            (Some(Elimination::Address(_, left)), Some(Elimination::Address(_, right))) => {
                self.equal_if(left == right)
            }
            _ => self.different(),
        };
        let answer = self.and(before, last);
        Ok((Self::nothing_beside(answer, shaped), shaped))
    }

    pub(crate) fn nested_compare_arguments<A: Difference>(
        &mut self,
        left: Arguments,
        right: Arguments,
        count: u32,
        mode: Mode,
        skipped: Option<u32>,
    ) -> Answer<Conversion<A>> {
        if left.count != right.count {
            return Ok(self.different());
        }
        let mut answer = Conversion::Equal;
        for position in 0..count {
            let [left, right] = self.argument_pair(left, right, position)?;
            if self.skips(skipped, position, [left, right]) {
                continue;
            }
            let next = self.nested_compare(left, right, mode)?;
            answer = self.and(answer, next);
            if answer.ends() {
                break;
            }
        }
        Ok(answer)
    }

    fn nested_compare_calls<A: Difference>(
        &mut self,
        left: Arguments,
        right: Arguments,
        mode: Mode,
        skipped: Option<u32>,
    ) -> Answer<Next<A>> {
        let Some(last) = left.count.checked_sub(1) else {
            return Ok(Next::Answer(self.equal_if(right.count == 0)));
        };
        let before = self.nested_compare_arguments(left, right, last, mode, skipped)?;
        if before.ends() {
            return Ok(Next::Answer(before));
        }
        let [left, right] = self.argument_pair(left, right, last)?;
        if self.skips(skipped, last, [left, right]) {
            return Ok(Next::Answer(before));
        }
        Ok(Next::Pair {
            before,
            left,
            right,
            mode,
            keeps: false,
        })
    }

    fn nested_matches_alike<A: Difference>(
        &mut self,
        left: Value,
        right: Value,
        mode: Mode,
    ) -> Answer<Conversion<A>> {
        let (Value::Neutral(left), Value::Neutral(right)) = (left, right) else {
            return Ok(self.different());
        };
        let (left_node, right_node) = (
            self.state.region.neutrals[left.0],
            self.state.region.neutrals[right.0],
        );
        match (left_node.elimination, right_node.elimination) {
            (Some(Elimination::Match(_)), Some(Elimination::Match(_)))
            | (Some(Elimination::Take(..)), Some(Elimination::Take(..))) => {
                self.nested(|check| check.nested_compare_spines(left, right, mode))
            }
            _ => Ok(self.different()),
        }
    }

    fn nested_compare_matches<A: Difference>(
        &mut self,
        left: Closure,
        right: Closure,
        inner: u32,
        waited: Option<Value>,
        mode: Mode,
    ) -> Answer<Conversion<A>> {
        let (left, right) = (
            self.state.region.closures[left.0],
            self.state.region.closures[right.0],
        );
        if !self.state.same_term(left, right) {
            return match waited {
                Some(waited) => self.nested_compare_arms(left, right, waited, mode),
                None => Ok(self.different()),
            };
        }
        let mut answer = Conversion::Equal;
        let reads = self.state.reads(&self.work, left, waited.is_some())?;
        let whole = match reads {
            Some(_) => inner,
            None => inner + self.state.free_range(&self.work, left),
        };
        for index in 0..whole {
            let left = self.state.lookup(left.environment, index)?;
            let right = self.state.lookup(right.environment, index)?;
            let next = self.nested_compare(left, right, mode)?;
            answer = self.and(answer, next);
            if answer.ends() {
                return Ok(answer);
            }
        }
        let (start, count) = reads.unwrap_or((0, 0));
        for entry in start..start + count {
            let (index, field) = self.state.region.read_entries[entry as usize];
            let mut one = self.state.lookup(left.environment, inner + index)?;
            let mut other = self.state.lookup(right.environment, inner + index)?;
            if field != crate::rules::reads::WHOLE && one != other {
                one = self.state.project(&self.work, one, field)?;
                other = self.state.project(&self.work, other, field)?;
            }
            let next = self.nested_compare(one, other, mode)?;
            answer = self.and(answer, next);
            if answer.ends() {
                break;
            }
        }
        Ok(answer)
    }

    fn nested_compare_takes<A: Difference>(
        &mut self,
        (left, stopped): (Closure, u32),
        (right, at): (Closure, u32),
        waited: Value,
        mode: Mode,
    ) -> Answer<Conversion<A>> {
        let (one, other) = (
            self.state.region.closures[left.0],
            self.state.region.closures[right.0],
        );
        if stopped == at && self.state.same_term(one, other) {
            // The names bound before the statement stand in front of
            // what the sequence reads of its scope.
            let before = self.state.names_before(&self.work, one, stopped)?;
            return self.nested_compare_matches(left, right, before, None, mode);
        }
        if !self.matches_begin(one, other) {
            return Ok(self.different());
        }
        let answer =
            self.nested_takes_of_two(one, other, (left, stopped), (right, at), waited, mode);
        self.state.matches_in_work.pop();
        answer
    }

    fn nested_takes_of_two<A: Difference>(
        &mut self,
        one: crate::rules::value::ClosureNode,
        other: crate::rules::value::ClosureNode,
        (left, stopped): (Closure, u32),
        (right, at): (Closure, u32),
        waited: Value,
        mode: Mode,
    ) -> Answer<Conversion<A>> {
        let (constructor, mut others, default) = self.state.take_arms(&self.work, one, stopped)?;
        let (other_constructor, mut other_others, other_default) =
            self.state.take_arms(&self.work, other, at)?;
        others.sort_unstable();
        other_others.sort_unstable();
        if (constructor, &others, default) != (other_constructor, &other_others, other_default) {
            return Ok(self.different());
        }
        let Some(type_) = self.matched_type(waited)? else {
            return Ok(self.different());
        };
        let Value::Rigid(former) = self.weak_head(type_)? else {
            return Ok(self.different());
        };
        let former = self.state.region.rigids[former.0];
        let constructors = self.state.constructor_mentions(&self.work, former.mention);
        let mut arms = vec![constructor];
        arms.extend(&others);
        // The default stands for every other constructor alike: one is
        // enough to take both up at.
        if default
            && let Some(left_out) =
                (0..constructors.len() as u32).find(|number| !arms.contains(number))
        {
            arms.push(left_out);
        }
        let mut answer = Conversion::Equal;
        for number in arms {
            let Some(&constructor) = constructors.get(number as usize) else {
                return Err(Wrong::Malformed);
            };
            let built = self.constructed(former, constructor, Environment::EMPTY)?;
            let one = self.state.eliminate_value(
                &self.work,
                built.value,
                Elimination::Take(left, stopped),
            )?;
            let other = self.state.eliminate_value(
                &self.work,
                built.value,
                Elimination::Take(right, at),
            )?;
            let next = self.nested_compare(one, other, mode)?;
            answer = self.and(answer, next);
            if answer.ends() {
                break;
            }
        }
        Ok(answer)
    }

    fn nested_compare_arms<A: Difference>(
        &mut self,
        left: crate::rules::value::ClosureNode,
        right: crate::rules::value::ClosureNode,
        waited: Value,
        mode: Mode,
    ) -> Answer<Conversion<A>> {
        if !self.matches_begin(left, right) {
            return Ok(self.different());
        }
        let answer = self.nested_compare_arms_of_two(left, right, waited, mode);
        self.state.matches_in_work.pop();
        answer
    }

    fn nested_compare_arms_of_two<A: Difference>(
        &mut self,
        left: crate::rules::value::ClosureNode,
        right: crate::rules::value::ClosureNode,
        waited: Value,
        mode: Mode,
    ) -> Answer<Conversion<A>> {
        let (branches, default) = self.state.match_branches(&self.work, left)?;
        if (branches.clone(), default) != self.state.match_branches(&self.work, right)? {
            return Ok(self.different());
        }
        let Some(type_) = self.matched_type(waited)? else {
            return Ok(self.different());
        };
        let Value::Rigid(former) = self.weak_head(type_)? else {
            return Ok(self.different());
        };
        let former = self.state.region.rigids[former.0];
        let constructors = self.state.constructor_mentions(&self.work, former.mention);
        let scrutinee = self.state.region.local(type_);
        let mut arms = vec![(Arm::Motive, vec![scrutinee])];
        for (number, fields) in branches {
            let Some(&constructor) = constructors.get(number as usize) else {
                return Err(Wrong::Malformed);
            };
            let mut variables = Vec::new();
            if let (Some(mut telescope), _) = self.fields_of(former, constructor)? {
                while telescope.given() < telescope.count() {
                    variables.push(self.bind(&mut telescope)?);
                }
            }
            if variables.len() != fields {
                return Err(Wrong::Malformed);
            }
            arms.push((Arm::Constructor(number), variables));
        }
        if default {
            arms.push((Arm::Default, Vec::new()));
        }
        let mut answer = Conversion::Equal;
        for (arm, variables) in arms {
            let one = self.state.enter_branch(&self.work, left, arm, &variables)?;
            let other = self
                .state
                .enter_branch(&self.work, right, arm, &variables)?;
            let next = self.nested_compare(one, other, mode)?;
            answer = self.and(answer, next);
            if answer.ends() {
                break;
            }
        }
        Ok(answer)
    }

    fn nested_compare_binders<A: Difference>(
        &mut self,
        left: Closure,
        right: Closure,
        mode: Mode,
        fit: bool,
    ) -> Answer<Conversion<A>> {
        let (left, right) = (
            self.state.region.closures[left.0],
            self.state.region.closures[right.0],
        );
        let (left_kind, count, left_result) = self.state.shape(&self.work, left)?;
        let (right_kind, right_count, right_result) = self.state.shape(&self.work, right)?;
        if count != right_count {
            return Ok(self.different());
        }
        // Two kinds that are stated, or that one unknown stands for,
        // are compared as they stand. Otherwise the parts are compared
        // first: a kind that waits may wait on what they solve.
        let kinds_after = match (left_kind, right_kind) {
            (Kinded::Is(left), Kinded::Is(right)) if left != right => {
                return Ok(self.different());
            }
            (left, right) => left != right,
        };
        let parts =
            self.nested_compare_parts(left, right, count, left_result, right_result, mode, fit)?;
        if !kinds_after || parts.ends() {
            return Ok(parts);
        }
        let (left, right) = (self.kind_read(left), self.kind_read(right));
        let next = self.kinds_one(left, right)?;
        Ok(self.and(parts, next))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "the two types and how they are compared"
    )]
    fn nested_compare_parts<A: Difference>(
        &mut self,
        left: crate::rules::value::ClosureNode,
        right: crate::rules::value::ClosureNode,
        count: usize,
        left_result: Option<Term>,
        right_result: Option<Term>,
        mode: Mode,
        fit: bool,
    ) -> Answer<Conversion<A>> {
        let left_frame = self.state.region.frame(left.environment, count);
        let right_frame = self.state.region.frame(right.environment, count);
        let (left_outside, right_outside) = (left.environment, right.environment);
        let inside = |frame, visible: usize| {
            let outside = if frame == left_frame {
                left_outside
            } else {
                right_outside
            };
            Environment::of(outside, frame, visible as u32)
        };
        let mut answer = Conversion::Equal;
        for position in 0..count {
            let left_binder = self.state.binder(&self.work, left, position)?;
            let right_binder = self.state.binder(&self.work, right, position)?;
            let left_type = self.state.evaluate(
                &self.work,
                left.instance,
                left_binder.type_,
                inside(left_frame, position),
            )?;
            let right_type = self.state.evaluate(
                &self.work,
                right.instance,
                right_binder.type_,
                inside(right_frame, position),
            )?;
            let next = self.nested_compare(left_type, right_type, mode)?;
            answer = self.and(answer, next);
            if answer.ends() {
                return Ok(answer);
            }
            let marks = self.marks_one(left_binder.mark, right_binder.mark, left_type);
            let next = self.answer_of(marks)?;
            answer = self.and(answer, next);
            if answer.ends() {
                return Ok(answer);
            }
            let local = self.state.region.local(left_type);
            for frame in [left_frame, right_frame] {
                let start = self.state.region.frames[frame.0].start;
                self.state.region.give(start + position as u32, local);
            }
        }
        let (left_result, right_result) = match (left_result, right_result) {
            (Some(left_result), Some(right_result)) => (left_result, right_result),
            (None, None) => return Ok(answer),
            _ => return Ok(self.different()),
        };
        let left_result = self.state.evaluate(
            &self.work,
            left.instance,
            left_result,
            inside(left_frame, count),
        )?;
        let right_result = self.state.evaluate(
            &self.work,
            right.instance,
            right_result,
            inside(right_frame, count),
        )?;
        let next = self.nested_compare_towards(left_result, right_result, mode, fit)?;
        Ok(self.and(answer, next))
    }

    fn nested_compare_functions<A: Difference>(
        &mut self,
        left: Closure,
        right: Closure,
        mode: Mode,
    ) -> Answer<Conversion<A>> {
        let (left, right) = (
            self.state.region.closures[left.0],
            self.state.region.closures[right.0],
        );
        let (_, count, Some(left_body)) = self.state.shape(&self.work, left)? else {
            return Err(Wrong::Malformed);
        };
        let (_, right_count, Some(right_body)) = self.state.shape(&self.work, right)? else {
            return Err(Wrong::Malformed);
        };
        if count != right_count {
            return Ok(self.different());
        }
        let left_frame = self.state.region.frame(left.environment, count);
        let right_frame = self.state.region.frame(right.environment, count);
        for position in 0..count {
            let binder = self.state.binder(&self.work, left, position)?;
            let type_ = self.state.evaluate(
                &self.work,
                left.instance,
                binder.type_,
                Environment::of(left.environment, left_frame, position as u32),
            )?;
            let local = self.state.region.local(type_);
            for frame in [left_frame, right_frame] {
                let start = self.state.region.frames[frame.0].start;
                self.state.region.give(start + position as u32, local);
            }
        }
        let left_body = self.state.evaluate(
            &self.work,
            left.instance,
            left_body,
            Environment::of(left.environment, left_frame, count as u32),
        )?;
        let right_body = self.state.evaluate(
            &self.work,
            right.instance,
            right_body,
            Environment::of(right.environment, right_frame, count as u32),
        )?;
        self.nested_compare(left_body, right_body, mode)
    }

    fn nested_telescopes_one<A: Difference>(
        &mut self,
        mut left: Telescope,
        mut right: Telescope,
        results: bool,
        compare: &mut Compare<'_, 's, A>,
    ) -> Answer<Conversion<A>> {
        if left.count() - left.given() != right.count() - right.given() {
            return Ok(self.different());
        }
        let mut answer = Conversion::Equal;
        if results {
            let (left, right) = (self.telescope_kind(&left), self.telescope_kind(&right));
            answer = self.kinds_one(left, right)?;
            if answer.ends() {
                return Ok(answer);
            }
        }
        while left.given() < left.count() {
            let marks = (
                self.next_binder(&left)?.mark,
                self.next_binder(&right)?.mark,
            );
            let (one, other) = (self.parameter(&left)?, self.parameter(&right)?);
            let next = compare(self, one, other)?;
            answer = self.and(answer, next);
            if answer.ends() {
                return Ok(answer);
            }
            let held = self.marks_one(marks.0, marks.1, one);
            let next = self.answer_of(held)?;
            answer = self.and(answer, next);
            if answer.ends() {
                return Ok(answer);
            }
            let variable = self.state.region.local(one);
            self.give(&mut left, variable)?;
            self.give(&mut right, variable)?;
        }
        if results {
            let (one, other) = (self.result(&left)?, self.result(&right)?);
            let next = compare(self, one, other)?;
            answer = self.and(answer, next);
        }
        Ok(answer)
    }
}
