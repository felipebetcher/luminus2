//! Termination (`language/syntax.md`, Termination): a definition that
//! calls itself, alone or through a cycle of the definitions of its
//! block, ends.
//!
//! **The list.** A block states for each definition a list of measures
//! (`luminus_terms::Termination`): parameters of the definition and
//! ranks, which are numbers. A call from `f` to `g` inside one cycle is
//! smaller where the two lists, read together from the first place, come
//! to a place where `g`'s rank is lower than `f`'s, or where the argument
//! at `g`'s parameter is a piece of `f`'s parameter; at each place before
//! it the two ranks are equal, or the argument is `f`'s parameter itself.
//! The order is the lexicographic product of the order of the numbers
//! and of the order of pieces, both well founded, so no run calls
//! without end. Whoever writes the block finds the lists; the rules
//! compare each call with them and search nothing: the certificate of a
//! lexicographic order that Bulwahn, Krauss and Nipkow's
//! `lexicographic_order` finds for Isabelle ("Finding lexicographic
//! orders for termination proofs in Isabelle/HOL", 2007) and Lean's
//! `GuessLex` after it, with one measure for each function of a cycle.
//!
//! **A piece** is read off the value of the argument, so what computes to
//! a piece is one. It is: a field that a `match` or a statement that
//! takes a value apart bound out of the parameter or out of a piece; a
//! projection of the parameter or of a piece; a piece applied to
//! arguments, as `fuel.below(y, proof)`, which is smaller by the order
//! of a type whose constructors hold functions. The parameter itself
//! applied is no piece. A binding opens to its value. An argument comes
//! from one parameter at most: the walk follows what a field was taken
//! out of before the value a branch gave it.
//!
//! **Which calls.** A mention, in a body, of a definition of the block
//! in work whose cycle is not whole there (`Run::whole`) is logged with
//! the definition in work, and the rule of a call adds what each
//! argument is of the parameters of that definition: the binders of the
//! function its body is. `stated_termination` reads the log of a member
//! against the lists: a mention of a definition whose cycle was whole
//! earlier is free; one of its own cycle is a call that is smaller.
//! The position at which a cycle was whole is the first rank of every
//! list, so what unfolds in an item was whole before the item, and
//! mentions nothing that reaches it.
//!
//! Time: for a mention O(1); for a call O(its arguments, and for each
//! the depth of the piece it is); to check a call O(the shorter list).
//! Space: one entry for each mention logged and one word for each
//! argument of a call, until the member is checked.

use luminus_terms::{Declaration, Measure, Member, Read};

use crate::check::Check;
use crate::run::{Part, Run, Wrong};
use crate::value::{Arguments, Elimination, Global, Head, Local, Neutral, Value};

/// What an argument of a call is of the parameters of the definition
/// whose body holds the call.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Passed {
    /// Nothing the rule sees.
    Other,
    /// The parameter of that position itself.
    Same(u32),
    /// A piece of the parameter of that position.
    Piece(u32),
}

/// A mention, in the body of `caller`, of a definition of the block in
/// work whose cycle was not whole there.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CycleMention<P> {
    pub caller: Member,
    pub callee: Member,
    pub place: P,
    /// Where the mention is the function of a call: what each argument
    /// is.
    pub call: Option<Box<[Passed]>>,
}

/// A definition whose body is in work.
struct Caller<U> {
    member: Member,
    /// The binders of the function its body is.
    parameters: Vec<Local<U>>,
    /// Whether the body is a function whose rule has not started.
    awaits_function: bool,
}

/// The calls of the bodies in work.
pub(crate) struct Recursion<U, P> {
    callers: Vec<Caller<U>>,
    mentions: Vec<CycleMention<P>>,
    /// The mention typed last, which the call typed next may be of.
    callee: Option<usize>,
}

impl<U, P> Recursion<U, P> {
    pub(crate) fn new() -> Self {
        Self {
            callers: Vec::new(),
            mentions: Vec::new(),
            callee: None,
        }
    }

    pub(crate) fn written(&self) -> usize {
        self.mentions.len()
    }

    pub(crate) fn truncate(&mut self, written: usize) {
        self.mentions.truncate(written);
        self.callee = None;
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Says that what is walked until `caller_ends` is the body of a
    /// definition of the block in work. `function` says the body is a
    /// function: the binders of the next function typed are then the
    /// parameters its calls are compared with.
    pub fn caller_begins(&mut self, member: Member, function: bool) {
        self.recursion.callers.push(Caller {
            member,
            parameters: Vec::new(),
            awaits_function: function,
        });
    }

    pub fn caller_ends(&mut self) {
        self.recursion.callers.pop();
    }

    /// Says that the rules stand at another position of the block than
    /// before: a cycle of calls was closed, or a type or a body written
    /// elsewhere is taken up. What was kept is forgotten, since which
    /// definitions unfold is not the same.
    pub fn position_moved(&mut self) {
        self.state.region.forget_answers();
    }

    /// The mentions logged since they were last taken, in the order
    /// typed. No body is in work after.
    pub fn take_mentions(&mut self) -> Vec<CycleMention<R::Place>> {
        self.recursion.callers.clear();
        self.recursion.callee = None;
        std::mem::take(&mut self.recursion.mentions)
    }

    /// Whether the function whose rule starts is the body of the
    /// definition in work.
    pub(crate) fn function_of_caller(&mut self) -> bool {
        match self.recursion.callers.last_mut() {
            Some(caller) => std::mem::take(&mut caller.awaits_function),
            None => false,
        }
    }

    /// A binder of the function that is the body of the definition in
    /// work.
    pub(crate) fn parameter_of_caller(&mut self, local: Value<R::Unknown>) {
        if let (Some(caller), Value::Local(local)) = (self.recursion.callers.last_mut(), local) {
            caller.parameters.push(local);
        }
    }

    /// Says that a field was bound out of a value: it is a piece of
    /// what that value is.
    pub(crate) fn taken_from(&mut self, field: Value<R::Unknown>, from: Value<R::Unknown>) {
        if let Value::Local(local) = field {
            self.state.region.locals[local.0].taken_from = Some(from);
        }
    }

    /// The rule of a mention, for a definition of the block in work
    /// mentioned in a body: where its cycle is not whole, the mention is
    /// logged.
    pub(crate) fn mention_in_cycle(&mut self, global: Global) {
        let Some(caller) = self.recursion.callers.last() else {
            return;
        };
        if self.state.block_of(global).is_some() || self.run.whole(global.member) {
            return;
        }
        if !matches!(
            self.state.declaration(&self.run, global, Part::Kind),
            Some(Declaration::Definition { .. } | Declaration::Declared { .. })
        ) {
            return;
        }
        self.recursion.callee = Some(self.recursion.mentions.len());
        self.recursion.mentions.push(CycleMention {
            caller: caller.member,
            callee: global.member,
            place: self.count.place,
            call: None,
        });
    }

    /// The mention the function of a call is, where it was logged: the
    /// function is the definition alone, mentioned last.
    pub(crate) fn callee_in_cycle(
        &mut self,
        function: Value<R::Unknown>,
    ) -> Result<Option<usize>, Wrong> {
        let Some(mention) = self.recursion.callee.take() else {
            return Ok(None);
        };
        let Value::Neutral(neutral) = self.state.force(&self.run, function)? else {
            return Ok(None);
        };
        let node = self.state.region.neutrals[neutral.0];
        let (Head::Definition { global, .. }, None, None) = (node.head, node.of, node.elimination)
        else {
            return Ok(None);
        };
        let of_mention = self.state.block_of(global).is_none()
            && self.recursion.mentions[mention].callee == global.member;
        Ok(of_mention.then_some(mention))
    }

    /// Writes on a mention that it is the function of a call, with what
    /// each argument is.
    pub(crate) fn called_in_cycle(
        &mut self,
        mention: usize,
        arguments: Arguments,
    ) -> Result<(), Wrong> {
        let mut passed = Vec::with_capacity(arguments.count as usize);
        for position in 0..arguments.count {
            let value = self.state.region.value(arguments.start + position);
            passed.push(self.passed(value.ok_or(Wrong::Malformed)?)?);
        }
        self.recursion.mentions[mention].call = Some(passed.into());
        Ok(())
    }

    /// What a value is of the parameters of the definition in work.
    /// O(the depth of the piece).
    fn passed(&mut self, mut value: Value<R::Unknown>) -> Result<Passed, Wrong> {
        // Whether the value is below what the walk stands at, and
        // whether it is so only if what the walk stands at is a piece:
        // it was reached by applying it.
        let (mut strict, mut applied) = (false, false);
        loop {
            self.state.step()?;
            value = self.state.force(&self.run, value)?;
            match value {
                Value::Local(local) => {
                    let parameters = match self.recursion.callers.last() {
                        Some(caller) => &caller.parameters,
                        None => return Ok(Passed::Other),
                    };
                    if let Some(position) = parameters.iter().position(|own| *own == local) {
                        let position = position as u32;
                        return Ok(match (applied, strict) {
                            (true, _) => Passed::Other,
                            (false, true) => Passed::Piece(position),
                            (false, false) => Passed::Same(position),
                        });
                    }
                    if let Some(from) = self.state.region.locals[local.0].taken_from {
                        (strict, applied) = (true, false);
                        value = from;
                    } else if let Some(bound) = self.state.opened_local(local) {
                        value = bound;
                    } else {
                        return Ok(Passed::Other);
                    }
                }
                Value::Neutral(neutral) => {
                    if let Some(opened) = self.state.unfolded(&self.run, neutral)? {
                        value = opened;
                    } else if let Some((local, projected)) = self.made_of(neutral) {
                        if projected {
                            (strict, applied) = (true, false);
                        } else {
                            applied = true;
                        }
                        value = Value::Local(local);
                    } else {
                        return Ok(Passed::Other);
                    }
                }
                _ => return Ok(Passed::Other),
            }
        }
    }

    /// The variable a value that waits is made of by projections and
    /// applications alone, and whether the first of them is a
    /// projection. O(the eliminations).
    fn made_of(&self, neutral: Neutral<R::Unknown>) -> Option<(Local<R::Unknown>, bool)> {
        let mut at = neutral;
        loop {
            let node = self.state.region.neutrals[at.0];
            let projected = match node.elimination? {
                Elimination::Project(_) => true,
                Elimination::Apply(_) => false,
                Elimination::Match(_) | Elimination::Take(..) => return None,
            };
            match (node.of, node.head) {
                (Some(of), _) => at = of,
                (None, Head::Local(local)) => return Some((local, projected)),
                (None, _) => return None,
            }
        }
    }

    /// Checks the mentions logged for a member of the block in work
    /// against the lists the block states.
    ///
    /// # Errors
    ///
    /// `Recursion` where a mention goes to a definition whose cycle was
    /// whole later, or to one of its own cycle and is no call that is
    /// smaller; `Position` where the member's body was not written
    /// before its cycle was whole.
    pub fn stated_termination(
        &self,
        member: Member,
        mentions: &[CycleMention<R::Place>],
    ) -> Result<(), Wrong> {
        let root = self.run.root();
        let Some(Declaration::Definition { .. }) = root.declaration(member) else {
            return Ok(());
        };
        let own = root.termination(member).ok_or(Wrong::Position)?;
        let written = root.written(member).ok_or(Wrong::Position)?;
        if written.defined >= own.closed {
            return Err(Wrong::Position);
        }
        for mention in mentions.iter().filter(|mention| mention.caller == member) {
            let other = root.termination(mention.callee).ok_or(Wrong::Recursion)?;
            if other.closed < own.closed {
                continue;
            }
            let smaller = other.closed == own.closed
                && mention
                    .call
                    .as_deref()
                    .is_some_and(|passed| goes_down(&own.order, &other.order, passed));
            if !smaller {
                return Err(Wrong::Recursion);
            }
        }
        Ok(())
    }
}

/// Whether a call is smaller: `caller` and `callee` are the lists of the
/// two definitions, and `passed` what each argument of the call is.
/// O(the shorter list).
#[must_use]
pub fn goes_down(caller: &[Measure], callee: &[Measure], passed: &[Passed]) -> bool {
    for pair in caller.iter().zip(callee) {
        match pair {
            (Measure::Rank(from), Measure::Rank(to)) => {
                if to < from {
                    return true;
                }
                if to > from {
                    return false;
                }
            }
            (Measure::Parameter(own), Measure::Parameter(given)) => {
                match passed.get(*given as usize) {
                    Some(Passed::Piece(of)) if of == own => return true,
                    Some(Passed::Same(of)) if of == own => {}
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    false
}
