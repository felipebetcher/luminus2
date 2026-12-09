//! A repeat read by its count (`language/values.md`, Lists and arrays;
//! `language/README.md`, What is trusted).
//!
//! At closed `m` and `n`, `take(m, replicate(n, e))` is
//! `replicate(min(m, n), e)`, `drop(m, replicate(n, e))` is
//! `replicate(n - m, e)`, or `replicate(0, e)` past its end, and
//! `length(replicate(n, e))` is `n`: one step of the machine, as an
//! operation of the `Natural` on closed numbers is (`numbers.rs`). The
//! definitions open a repeat one copy at a time, so a cut of an array of
//! `n` cells would cost `m` steps, its length `n`, and each piece a cut
//! gives as much again wherever it is read. The members are those stated
//! `Known::ListFunction` and `Known::Replicate`, whose equations the
//! rules check (`luminus_rules`, `known.rs`); each step holds of closed
//! numbers by induction on them. A count that is no closed number once
//! opened, and items of any other form, are left to the definition.
//!
//! What the definition would open first is opened first, under
//! `Pending::ByCount`, and the call is read again at it: a count that is
//! no number as it stands, items that are a suspension not forced yet,
//! and items that are themselves a cut, one step. Items that are a
//! suspension are read through what forcing it gave, which is the call
//! where its term is one: forcing evaluates and opens no call.
//!
//! Time: O(the words of the counts). Space: the call it gives.

use luminus_structures::natural;
use luminus_terms::{Known, ListFunction, TermBuilder};

use crate::evaluate::State;
use crate::limits::Wrong;
use crate::value::{Arguments, Elimination, Global, LiteralNode, Neutral, Rigid, Suspended, Value};

/// A call of a definition at its arguments, as it stands: the member
/// called, the neutral of its mention, and the arguments.
struct Called {
    global: Global,
    function: Neutral,
    arguments: Arguments,
}

/// What a call of `take`, `drop` or `length` is to the step that reads a
/// repeat by its count (`State::repeat_by_count`).
pub(crate) enum ByCount {
    /// No such call of a repeat at closed counts: the definition opens it.
    No,
    /// What the call is: the repeat of the count it keeps, or the count.
    Read(Value),
    /// The count is no number as it stands: it is opened, as the
    /// definition opens it first, and the call is read again at it.
    Open(Value),
    /// The items are a suspension not forced yet, which is forced, as
    /// the definition forces it at a count above zero, and the call is
    /// read again at what it gave.
    Force(Suspended),
    /// The items are themselves a cut, which is opened one step, as the
    /// definition opens it first, and the call is read again at it: a
    /// cut of a cut of a repeat is a repeat too.
    Step(Neutral),
}

/// What a call read by its count waits for (`Pending::ByCount`): the
/// count opened, the items forced, or the cut the items are opened one
/// step. Items stepped are not stepped again: where the step kept the cut
/// as it was, they are the same cut.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Awaited {
    Count,
    Forced,
    Stepped,
}

impl<'s> State<'s> {
    /// A call of a member stated `Take`, `Drop` or `Length` of a repeat,
    /// each count a closed number, as the repeat of the count it keeps or
    /// as the count. `count` is the count opened, and `items` the items
    /// forced or `stepped`, where the call was read before; each is read
    /// as it stands otherwise. O(the words of the counts).
    ///
    /// # Errors
    ///
    /// `Bound` where the count kept cannot be held.
    pub(crate) fn repeat_by_count(
        &mut self,
        work: &TermBuilder<'s>,
        neutral: Neutral,
        count: Option<Value>,
        items: Option<Value>,
        stepped: bool,
    ) -> Result<ByCount, Wrong> {
        let Some(call) = self.definition_called(neutral) else {
            return Ok(ByCount::No);
        };
        // Whether the call keeps the front, the back or counts, and
        // where its items stand.
        let (front, at) = match self.known(work, call.global) {
            Some(Known::ListFunction {
                function: ListFunction::Take,
                ..
            }) => (Some(true), 2),
            Some(Known::ListFunction {
                function: ListFunction::Drop,
                ..
            }) => (Some(false), 2),
            Some(Known::ListFunction {
                function: ListFunction::Length,
                ..
            }) => (None, 1),
            _ => return Ok(ByCount::No),
        };
        let (true, Some(mut items)) = (
            call.arguments.count == at + 1,
            items.or_else(|| self.region.argument(call.arguments, at)),
        ) else {
            return Ok(ByCount::No);
        };
        let taken = match (front, count) {
            (Some(_), opened) => {
                let Some(count) = opened.or_else(|| self.region.argument(call.arguments, 1)) else {
                    return Ok(ByCount::No);
                };
                match self.closed_count(count) {
                    Some((_, taken)) if !taken.is_empty() => Some((count, taken)),
                    Some(_) => return Ok(ByCount::No),
                    None if opened.is_none() => return Ok(ByCount::Open(count)),
                    None => return Ok(ByCount::No),
                }
            }
            (None, _) => None,
        };
        while let Some(suspended) = items.as_it_stands().suspended() {
            match self.region[suspended].forced {
                Some(forced) => items = forced,
                None => return Ok(ByCount::Force(suspended)),
            }
        }
        let Some((inner, repeat)) = items
            .as_it_stands()
            .neutral()
            .and_then(|items| Some((items, self.definition_called(items)?)))
        else {
            return Ok(ByCount::No);
        };
        match self.known(work, repeat.global) {
            Some(Known::Replicate) if repeat.arguments.count == 3 => {}
            Some(Known::ListFunction {
                function: ListFunction::Take | ListFunction::Drop,
                ..
            }) if !stepped => {
                return Ok(ByCount::Step(inner));
            }
            _ => return Ok(ByCount::No),
        }
        let (Some(element), Some(copies), Some(item)) = (
            self.region.argument(repeat.arguments, 0),
            self.region.argument(repeat.arguments, 1),
            self.region.argument(repeat.arguments, 2),
        ) else {
            return Ok(ByCount::No);
        };
        let Some((natural, held)) = self.closed_count(copies) else {
            return Ok(ByCount::No);
        };
        let (Some(front), Some((count, taken))) = (front, taken) else {
            // The length of `n` copies is `n`.
            return Ok(ByCount::Read(copies));
        };
        let shorter = natural::compare(&taken, &held) == std::cmp::Ordering::Less;
        let kept = match (front, shorter) {
            // The first `m` of `n` copies, `m` below `n`, are `m` copies.
            (true, true) => count,
            // Every copy.
            (true, false) => return Ok(ByCount::Read(items)),
            (false, true) => {
                let left = natural::difference(&held, &taken).ok_or(Wrong::malformed())?;
                self.number(natural, &left)?
            }
            (false, false) => self.number(natural, &[])?,
        };
        let arguments = self.run_of(&[element, kept, item]);
        let repeat = self.eliminated(
            Value::neutral(repeat.function),
            Elimination::Apply(arguments),
        )?;
        Ok(ByCount::Read(repeat))
    }

    /// A neutral that calls a definition, as it stands.
    fn definition_called(&self, neutral: Neutral) -> Option<Called> {
        let node = self.region[neutral];
        let arguments = node.elimination.and_then(Elimination::arguments)?;
        let function = node.of?;
        let below = self.region[function];
        if below.of.is_some() || below.elimination.is_some() {
            return None;
        }
        Some(Called {
            global: below.head.definition()?.global(),
            function,
            arguments,
        })
    }

    /// A count that is a closed number as it stands: the `Natural` it is
    /// of, and its words.
    fn closed_count(&self, count: Value) -> Option<(Rigid, Vec<u32>)> {
        let literal = count.as_it_stands().literal()?;
        match self.region[literal] {
            LiteralNode::Natural { of, magnitude } => {
                Some((of, self.region.words(magnitude).to_vec()))
            }
            LiteralNode::Offset { .. } | LiteralNode::List { .. } | LiteralNode::Word { .. } => {
                None
            }
        }
    }
}
