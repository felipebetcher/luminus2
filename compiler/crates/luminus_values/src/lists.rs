//! A repeat read by its count (`language/values.md`, Lists and arrays;
//! `language/README.md`, What is trusted).
//!
//! At a closed `n`, `replicate(n, e)` is the repeat literal `[e; n]`, one
//! node of `e` and `n` (`ListItems::Repeated`), and the empty literal at
//! zero: the one form of a repeat of a closed count, which an array that
//! repeats an item is too (`machine.rs`, `array_at`), so two repeats are
//! compared by their counts and their one item wherever they meet
//! (`luminus_rules_conversion`, `literals.rs`). At a closed `m`,
//! `take(m, [e; n])` is `[e; min(m, n)]`, `drop(m, [e; n])` is
//! `[e; n - m]`, or the empty list past its end, and `length([e; n])` is
//! `n`. Each is one step of the machine, as an operation of the `Natural`
//! on closed numbers is (`numbers.rs`). The definitions open a repeat one
//! copy at a time, so a repeat of `n` would cost `n` steps wherever it is
//! read, and a cut or a length as much again. The members are those
//! stated `Known::ListFunction`, whose equations the rules check
//! (`luminus_rules`, `known.rs`); each step holds of closed numbers by
//! induction on them. A count that is no closed number once opened, and
//! items of any other form, are left to the definition: a repeat whose
//! count is no closed number stays the call.
//!
//! What the definition would open first is opened first, under
//! `Pending::ByCount`, and the call is read again at it: a count that is
//! no number as it stands, items that are a suspension not forced yet,
//! and items that are themselves a repeat or a cut, one step. Items that
//! are a suspension are read through what forcing it gave.
//!
//! Time: O(the words of the counts). Space: the literal it gives.

use luminus_structures::natural;
use luminus_terms::{Known, ListFunction, TermBuilder};

use crate::environment::Mention;
use crate::evaluate::State;
use crate::limits::Wrong;
use crate::value::{
    Arguments, Elimination, Global, ListItems, LiteralNode, Neutral, Rigid, RigidNode, Suspended,
    Value,
};

/// A call of a definition at its arguments, as it stands: the member
/// called, its mention, and the arguments.
struct Called {
    global: Global,
    mention: Mention,
    arguments: Arguments,
}

/// What a call of `replicate`, `take`, `drop` or `length` is to the step
/// that reads a repeat by its count (`State::repeat_by_count`).
pub(crate) enum ByCount {
    /// No such call at closed counts: the definition opens it.
    No,
    /// What the call is: the repeat, or the count.
    Read(Value),
    /// The count is no number as it stands: it is opened, as the
    /// definition opens it first, and the call is read again at it.
    Open(Value),
    /// The items are a suspension not forced yet, which is forced, as
    /// the definition forces it at a count above zero, and the call is
    /// read again at what it gave.
    Force(Suspended),
    /// The items are a call of a repeat or a cut, which is opened one
    /// step, as the definition opens it first, and the call is read
    /// again at it.
    Step(Neutral),
}

/// What a call read by its count waits for (`Pending::ByCount`): the
/// count opened, the items forced, or the call the items are opened one
/// step. Items stepped are not stepped again: where the step kept the
/// call as it was, they are the same call.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Awaited {
    Count,
    Forced,
    Stepped,
}

/// Items as the step reads them: a repeat literal or the empty one, the
/// `List(T)` it is of, its item and its count.
struct Repeat {
    of: Rigid,
    item: Option<Value>,
    count: Vec<u32>,
}

impl<'s> State<'s> {
    /// A call of a member stated `Replicate`, `Take`, `Drop` or `Length`
    /// at a closed count, of a repeat for the last three, as the repeat or
    /// as the count. `count` is the count opened, and `items` the items
    /// forced or `stepped`, where the call was read before; each is read
    /// as it stands otherwise. O(the words of the counts).
    ///
    /// # Errors
    ///
    /// `Bound` where a count cannot be held.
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
        let Some(Known::ListFunction {
            function, natural, ..
        }) = self.known(work, call.global)
        else {
            return Ok(ByCount::No);
        };
        // Whether a count stands first, and where the item or the items
        // stand, the last of the arguments.
        let (counted, last) = match function {
            ListFunction::Replicate | ListFunction::Take | ListFunction::Drop => (true, 2),
            ListFunction::Length => (false, 1),
        };
        if call.arguments.count != last + 1 {
            return Ok(ByCount::No);
        }
        let taken = if counted {
            let opened = count.is_some();
            let Some(count) = count.or_else(|| self.region.argument(call.arguments, 1)) else {
                return Ok(ByCount::No);
            };
            match self.closed_count(count) {
                Some(taken) => Some(taken),
                None if !opened => return Ok(ByCount::Open(count)),
                None => return Ok(ByCount::No),
            }
        } else {
            None
        };
        let Some(mut items) = items.or_else(|| self.region.argument(call.arguments, last)) else {
            return Ok(ByCount::No);
        };
        if function == ListFunction::Replicate {
            let (Some(element), Some(copies)) = (self.region.argument(call.arguments, 0), taken)
            else {
                return Ok(ByCount::No);
            };
            let Some(of) = self.list_at(work, &call, element)? else {
                return Ok(ByCount::No);
            };
            return Ok(ByCount::Read(self.repeat(of, items, &copies)?));
        }
        // A cut at zero is the empty list or the list: the definition
        // gives it in one step.
        if taken.as_ref().is_some_and(Vec::is_empty) {
            return Ok(ByCount::No);
        }
        while let Some(suspended) = items.as_it_stands().suspended() {
            match self.region[suspended].forced {
                Some(forced) => items = forced,
                None => return Ok(ByCount::Force(suspended)),
            }
        }
        let Some(repeat) = self.repeat_of(items) else {
            return Ok(match items.as_it_stands().neutral() {
                Some(inner) if !stepped && self.is_list_function(work, inner) => {
                    ByCount::Step(inner)
                }
                _ => ByCount::No,
            });
        };
        let Some(taken) = taken else {
            // The length of `n` copies is `n`.
            let natural = self.companion(work, call.global, natural)?;
            let natural = self.bare(natural)?;
            return Ok(ByCount::Read(self.number(natural, &repeat.count)?));
        };
        let front = function == ListFunction::Take;
        let read = if natural::compare(&taken, &repeat.count).is_ge() {
            // No copy past the count: every copy is taken, and none is
            // left.
            if front {
                items
            } else {
                self.repeat(repeat.of, items, &[])?
            }
        } else {
            // The first `m` of `n` copies, `m` below `n`, are `m` copies,
            // and `n - m` are left after them.
            let item = repeat.item.ok_or(Wrong::malformed())?;
            let kept = if front {
                taken
            } else {
                natural::difference(&repeat.count, &taken).ok_or(Wrong::malformed())?
            };
            self.repeat(repeat.of, item, &kept)?
        };
        Ok(ByCount::Read(read))
    }

    /// The repeat literal of `count` copies of `item`, a list of `of`:
    /// the empty literal at zero. O(the words of the count).
    fn repeat(&mut self, of: Rigid, item: Value, count: &[u32]) -> Result<Value, Wrong> {
        let items = if count.is_empty() {
            ListItems::Each(Arguments::NONE)
        } else {
            ListItems::Repeated {
                item,
                count: self.magnitude(count)?,
            }
        };
        Ok(self.region.nodes.literal(LiteralNode::List { of, items }))
    }

    /// `List(element)`: the `List` the result type of the member called
    /// writes, `List(T)`, read where the call reads that member, at the
    /// site its type writes, so that it stands at the levels of the call.
    /// The rules checked the result type is that `List` at `T`. None
    /// where it is not.
    fn list_at(
        &mut self,
        work: &TermBuilder<'s>,
        call: &Called,
        element: Value,
    ) -> Result<Option<Rigid>, Wrong> {
        let instance = call.mention.reading();
        let Some(declaration) = self.declaration(work, call.global) else {
            return Ok(None);
        };
        let Some((_, _, result)) = self
            .form(work, instance, declaration.type_())
            .function_type()
        else {
            return Ok(None);
        };
        let Some((function, _)) = self.form(work, instance, result).application() else {
            return Ok(None);
        };
        let Some((target, site)) = self.form(work, instance, function.term()).mention() else {
            return Ok(None);
        };
        let global = self.resolve(work, instance, target);
        if self.known(work, global) != Some(Known::List) {
            return Ok(None);
        }
        let mention = self.mention_of(work, instance, target, site)?;
        let arguments = self.run_of(&[element]);
        Ok(Some(
            self.region
                .nodes
                .rigid_node(RigidNode::new(mention, Some(arguments))),
        ))
    }

    /// Items as the step reads them, where they are a repeat literal or
    /// the empty one as they stand.
    fn repeat_of(&self, items: Value) -> Option<Repeat> {
        let literal = items.as_it_stands().literal()?;
        match self.region[literal] {
            LiteralNode::List {
                of,
                items: ListItems::Repeated { item, count },
            } => Some(Repeat {
                of,
                item: Some(item),
                count: self.region.words(count).to_vec(),
            }),
            LiteralNode::List {
                of,
                items: ListItems::Each(each),
            } if each.count == 0 => Some(Repeat {
                of,
                item: None,
                count: Vec::new(),
            }),
            LiteralNode::List { .. }
            | LiteralNode::Natural { .. }
            | LiteralNode::Offset { .. }
            | LiteralNode::Word { .. } => None,
        }
    }

    /// Whether a neutral calls a member stated a list function that
    /// gives a list, which one step may make a repeat.
    fn is_list_function(&self, work: &TermBuilder<'s>, neutral: Neutral) -> bool {
        self.definition_called(neutral).is_some_and(|call| {
            matches!(
                self.known(work, call.global),
                Some(Known::ListFunction {
                    function: ListFunction::Replicate | ListFunction::Take | ListFunction::Drop,
                    ..
                })
            )
        })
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
        let mention = below.head.definition()?;
        Some(Called {
            global: mention.global(),
            mention,
            arguments,
        })
    }

    /// The words of a count that is a closed number as it stands.
    fn closed_count(&self, count: Value) -> Option<Vec<u32>> {
        let literal = count.as_it_stands().literal()?;
        match self.region[literal] {
            LiteralNode::Natural { magnitude, .. } => Some(self.region.words(magnitude).to_vec()),
            LiteralNode::Offset { .. } | LiteralNode::List { .. } | LiteralNode::Word { .. } => {
                None
            }
        }
    }
}
