//! What the checker computes (`language/values.md`, Constants and keys):
//! the argument of a key at a call that is compiled, the value of a
//! constant of a sequence, and the value of a definition of class `free`
//! at the top level.
//!
//! **Two questions, two places.** Such a part is closed: it mentions no
//! variable of the program. That is read off the log of the count, where
//! each use stands (`count.rs`, `At::Checked`): a variable that is no
//! key, no constant and is not held `ghost`, bound outside the part, is
//! `NotClosed`, and a binding is closed where its value is. This is the
//! modal context of Davies and Pfenning ("A modal analysis of staged
//! computation", JACM 2001): the term of `box M` is typed with the
//! ordinary context emptied, so only the variables of the valid context,
//! here the keys and the constants, occur in it. Then the part computes:
//! its normal form is a value form, or is stuck only at a key or a
//! constant of the definition in work, which each copy of the definition
//! is given (`language/values.md`, Keys). That is asked here, at the
//! replay, where the unknowns the part waited on are solved.
//!
//! **The kernel computes again.** The kernel is shown the part as it is
//! written and computes it as the elaborator did, so the two count the
//! same steps. This is what Lean's kernel does with `decide`, replaying
//! the reduction (`src/kernel/type_checker.cpp`, `whnf`); rustc and Zig
//! trust the result of their interpreter instead, with no second
//! checker. A value form written back in place of the part would copy
//! the bodies of the functions an instance holds into every block that
//! uses it, and would lose what a function value is compared by: the
//! function written in the source and what it captured.
//!
//! **The walk.** A stack of pairs of a value and its type, where the
//! type is known: each is read to its weak head (`Check::weak_head`,
//! which reads a stuck call by the rules of computation and by the
//! equation of an external, `computation.rs`), then a constructor gives
//! its parameters and the fields it holds in the program, a tuple its
//! fields, a list its items and a former its arguments, since a type
//! given to a key is compared by them. A float literal is a value form
//! as it stands (`floats.rs`). A field of class `ghost` is
//! dropped (`language/values.md`, Value forms). A function, a sort, a
//! function type and a tuple type are value forms as they stand.
//!
//! Time: the steps of the computation, bounded by `Limits::steps`, and
//! O(the nodes of the normal form) beside them. Space: the stack, at
//! most the nodes of the normal form.

use luminus_terms::Declaration;

use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::count::StuckAt;
use crate::rules::run::{Part, Refusal, Run, Wrong};
use crate::rules::value::{Elimination, Head, LiteralNode, Origin, Value};

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// A value to read, and its type where it is known.
type Walked<U> = (Value<U>, Option<Value<U>>);

impl<'s, R: Run<'s>> Check<'s, R> {
    /// What stops a part the checker computes from coming to a value
    /// form, of a type where it is known; none where it does, or where it
    /// is stuck only at a constant of the definition in work.
    pub(crate) fn stuck_at(
        &mut self,
        value: Value<R::Unknown>,
        type_: Option<Value<R::Unknown>>,
    ) -> Rule<'s, Option<StuckAt<R::Unknown>>, R> {
        let mut work = vec![(value, type_)];
        while let Some((value, type_)) = work.pop() {
            let value = self.weak_head(value)?;
            match value {
                Value::Sort(..)
                | Value::FunctionType(_)
                | Value::TupleType(_)
                | Value::Over(_)
                | Value::Function(_) => {}
                Value::Literal(literal) => {
                    if let LiteralNode::List { items, .. } = self.state.region.literals[literal.0] {
                        for at in 0..items.count {
                            let item = self.state.region.value(items.start + at);
                            work.push((item.ok_or(Wrong::Malformed)?, None));
                        }
                    }
                }
                Value::Tuple(tuple) => {
                    let fields = self.state.region.tuples[tuple.0].fields;
                    let telescope = match type_.map(|type_| self.weak_head(type_)).transpose()? {
                        Some(Value::TupleType(closure)) => Some(self.telescope_of(closure)?),
                        _ => None,
                    };
                    self.held_parts(&mut work, fields, telescope, 0)?;
                }
                Value::Rigid(rigid) => {
                    let node = self.state.region.rigids[rigid.0];
                    let Some(arguments) = node.arguments else {
                        continue;
                    };
                    let (telescope, parameters) =
                        match self.state.declaration(&self.run, node.global(), Part::Kind) {
                            Some(Declaration::Constructor { .. }) => {
                                let type_ = self.state.declared_type(&self.run, node.mention)?;
                                let former = self
                                    .state
                                    .former_of(&self.run, node.global())
                                    .ok_or(Wrong::Malformed)?;
                                let parameters =
                                    match self.state.declaration(&self.run, former, Part::Kind) {
                                        Some(Declaration::Former { parameters, .. }) => parameters,
                                        _ => return Err(Wrong::Malformed.into()),
                                    };
                                (Some(self.telescope(type_)?), parameters)
                            }
                            // A declared function that gives no type has no
                            // equation there: what it gives is not known.
                            Some(Declaration::External { .. }) if !self.gives_a_type(node)? => {
                                return Ok(Some(StuckAt::Member {
                                    own: self.state.block_of(node.global()).is_none(),
                                    member: node.global().member,
                                }));
                            }
                            // A type is compared by its arguments.
                            _ => (None, arguments.count),
                        };
                    self.held_parts(&mut work, arguments, telescope, parameters)?;
                }
                Value::Local(local) => match self.state.opened_local(local) {
                    Some(bound) => work.push((bound, type_)),
                    None => {
                        if !self.is_constant(local) {
                            return Ok(Some(StuckAt::Local(local)));
                        }
                    }
                },
                // A float literal is a value form (`floats.rs`).
                Value::Neutral(_) if self.float_literal(value)?.is_some() => {}
                Value::Neutral(neutral) => {
                    let node = self.state.region.neutrals[neutral.0];
                    match (node.head, node.elimination) {
                        // The name of a function.
                        (Head::Definition { .. } | Head::Join(..), None) => {}
                        // A call of a join point that does not open: it
                        // is `unbounded`, or its list stops it at a
                        // variable, which the arguments name.
                        (Head::Join(..), Some(_)) => return Ok(Some(StuckAt::Unknown)),
                        // A proof, which nothing reads.
                        (Head::Ap(_) | Head::Decided(_), _) => {}
                        (Head::Local(local), _) => {
                            if !self.is_constant(local) {
                                // A branch on a variable of the program,
                                // anywhere on the spine of what waits.
                                return Ok(Some(match self.takes_apart_on_the_way(neutral) {
                                    true => StuckAt::Path(local),
                                    false => StuckAt::Local(local),
                                }));
                            }
                        }
                        (Head::Definition(mention), Some(_)) => {
                            let global = mention.global();
                            return Ok(Some(StuckAt::Member {
                                own: self.state.block_of(global).is_none(),
                                member: global.member,
                            }));
                        }
                        (Head::Member(rigid), _) => {
                            let global = self.state.region.rigids[rigid.0].global();
                            return Ok(Some(StuckAt::Member {
                                own: self.state.block_of(global).is_none(),
                                member: global.member,
                            }));
                        }
                        (Head::Cast(_), _) => {
                            return Ok(Some(StuckAt::Unknown));
                        }
                        (Head::Unknown(_), _) => return Ok(Some(StuckAt::Unknown)),
                    }
                }
                Value::Unknown(_) => return Ok(Some(StuckAt::Unknown)),
                Value::Suspended(_) => {
                    let forced = self.state.force(&self.run, value)?;
                    work.push((forced, type_));
                }
            }
        }
        Ok(None)
    }

    /// Pushes the parts a value holds in the program: each argument
    /// before `parameters`, which are types, and each field after them
    /// that is not held `ghost` by its binder, read off `telescope` where
    /// the type is known.
    fn held_parts(
        &mut self,
        work: &mut Vec<Walked<R::Unknown>>,
        parts: crate::rules::value::Arguments,
        mut telescope: Option<crate::rules::typing::Telescope>,
        parameters: u32,
    ) -> Rule<'s, (), R> {
        for at in 0..parts.count {
            let part = self
                .state
                .region
                .value(parts.start + at)
                .ok_or(Wrong::Malformed)?;
            let Some(telescope) = telescope
                .as_mut()
                .filter(|telescope| telescope.given() < telescope.count())
            else {
                work.push((part, None));
                continue;
            };
            let mark = self.next_binder(telescope)?.mark;
            let type_ = self.parameter(telescope)?;
            self.give(telescope, part)?;
            if at < parameters {
                work.push((part, None));
            } else if self.held(mark, type_, Held::Linear)? != Held::Ghost {
                work.push((part, Some(type_)));
            }
        }
        Ok(())
    }

    /// Whether a declared member gives a type: the result of its type,
    /// under a variable for each binder, is a sort. O(the binders).
    fn gives_a_type(&mut self, node: crate::rules::value::RigidNode) -> Rule<'s, bool, R> {
        let type_ = self.state.declared_type(&self.run, node.mention)?;
        Ok(self.chosen_at_compile_time(type_)?
            && matches!(self.weak_head(type_)?, Value::FunctionType(_)))
    }

    /// Whether a local is a constant of the definition in work: a key, a
    /// binder chosen at compile time, or a constant of a sequence, which
    /// each copy is given.
    /// Whether a value that waits takes its head apart on its way: a
    /// `match` or a statement that takes a value apart is on its spine.
    /// O(the spine).
    fn takes_apart_on_the_way(&self, neutral: crate::rules::value::Neutral<R::Unknown>) -> bool {
        let mut at = Some(neutral);
        while let Some(neutral) = at {
            let node = self.state.region.neutrals[neutral.0];
            if matches!(
                node.elimination,
                Some(Elimination::Match(_) | Elimination::Take(..))
            ) {
                return true;
            }
            at = node.of;
        }
        false
    }

    #[must_use]
    pub fn is_constant(&self, local: crate::rules::value::Local<R::Unknown>) -> bool {
        matches!(self.state.region.locals[local.0].origin, Origin::Constant)
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Whether a binder of a type is chosen where a definition is
    /// compiled with no `constant` written: its type is a sort, or a
    /// family of types, a function type whose result is a sort
    /// (`language/values.md`, Keys). O(the binders of the family).
    pub(crate) fn chosen_at_compile_time(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Result<bool, Wrong> {
        match self.weak_head(type_)? {
            Value::Sort(..) => Ok(true),
            Value::FunctionType(_) => {
                let mut telescope = match self.telescope(type_) {
                    Ok(telescope) => telescope,
                    Err(Refusal::Stuck(_)) => return Ok(false),
                    Err(Refusal::Wrong(wrong)) => return Err(wrong),
                };
                while telescope.given() < telescope.count() {
                    self.bind(&mut telescope)?;
                }
                let result = self.result(&telescope)?;
                Ok(matches!(self.weak_head(result)?, Value::Sort(..)))
            }
            _ => Ok(false),
        }
    }

    /// Whether a value names one of the variables, as written; one that
    /// waits on an unknown is not known to.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn names_any(
        &mut self,
        value: Value<R::Unknown>,
        locals: &[crate::rules::value::Local<R::Unknown>],
    ) -> Result<bool, Wrong> {
        if locals.is_empty() {
            return Ok(false);
        }
        let mut sought = |found: crate::rules::mentions::Met<R::Unknown>| matches!(found, crate::rules::mentions::Met::Local(met) if locals.contains(&met));
        let mut walk = crate::rules::mentions::Walk::new(&mut sought);
        Ok(matches!(
            self.mentions(&mut walk, value, false)?,
            crate::rules::mentions::Mentions::Somewhere
                | crate::rules::mentions::Mentions::UnderConstructors
        ))
    }

    /// The variables a value names, as written, each once, in the order
    /// they are met. O(the value, each part once, and each variable met
    /// against those named before it).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn locals_named(
        &mut self,
        value: Value<R::Unknown>,
    ) -> Result<Vec<crate::rules::value::Local<R::Unknown>>, Wrong> {
        let mut named = Vec::new();
        let mut sought = |found: crate::rules::mentions::Met<R::Unknown>| {
            if let crate::rules::mentions::Met::Local(local) = found
                && !named.contains(&local)
            {
                named.push(local);
            }
            false
        };
        let mut walk = crate::rules::mentions::Walk::new(&mut sought);
        self.mentions(&mut walk, value, false)?;
        Ok(named)
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The positions of the keys among the binders of a telescope not
    /// given yet, counted from the first of them. O(the binders).
    pub(crate) fn keys(
        &self,
        telescope: &crate::rules::typing::Telescope,
    ) -> Result<Vec<u32>, Wrong> {
        let node = self.state.region.closures[telescope.closure().0];
        let mut keys = Vec::new();
        for position in telescope.given()..telescope.count() {
            if self
                .state
                .binder(&self.run, node, position as usize)?
                .constant
            {
                keys.push(position - telescope.given());
            }
        }
        Ok(keys)
    }
}
