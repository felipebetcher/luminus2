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
//! **A path the checker cannot decide** is a `match` on the spine of a
//! value whose subject stops, at a variable or at a call that does not
//! reduce (`StuckAt::Path`). A constant written on one is judged where
//! the paths meet, as any constant is computed: the core keeps no write,
//! a write in a branch being a constant bound there, so the meeting is
//! where the core shows it. Zig draws the same line at the store ("store
//! to comptime variable depends on runtime condition", `Sema.zig`,
//! `runtime_index`), relative to where the variable was declared, as a
//! constant bound inside a branch is here. Zig, C++ (`consteval`), Rust
//! (`const` blocks) and D (CTFE) all evaluate a compile-time call in a
//! runtime branch, and so does this: nothing such a call does outlives
//! it. A `match` whose arms agree stops all the same, since it would be
//! their value only by eta for sums, which conversion lacks.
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
//! as it stands (`floats.rs`). A field of class `ghost` is dropped
//! (`language/values.md`, Value forms). A function, a sort, a function
//! type and a tuple type are value forms as they stand, and so is a call
//! of a static address (`Known::StaticAddress`, a string and `.pointer`
//! of a constant) whose keys are. An address the linker resolves is one
//! too: a call stated `AddressAtOffset` (`at_offset`, `retype`) gives
//! its arguments in the program, and the address of a field inside a
//! value form is one, a symbol and a constant offset.
//!
//! **The budget.** The computation counts steps (`step`, `evaluate.rs`):
//! one for each term the machine enters, each head it opens, each
//! operation on numbers it computes and each statement of a sequence it
//! reaches. A part that passes `Limits::steps` is cut short, LUS9005
//! naming the budget, and no answer depends on it. The checker and the
//! kernel run the same machine, so they count the same steps.
//!
//! Time: the steps of the computation, bounded by `Limits::steps`, and
//! O(the nodes of the normal form) beside them. Space: the stack, at
//! most the nodes of the normal form.

use luminus_terms::{Declaration, Known};

use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::count::StuckAt;
use crate::rules::evaluate::Way;
use crate::rules::run::{Part, Refusal, Run, Wrong};
use crate::rules::spine::{DefinitionCalled, Spine, Stepped};
use crate::rules::value::{Elimination, Head, LiteralNode, Origin, Value};

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// A value to read, and its type where it is known.
type Walked<U> = (Value<U>, Option<Value<U>>);

/// What a `match` takes apart: a neutral, or the head of a spine alone.
#[derive(Clone, Copy)]
enum Subject<U> {
    Node(crate::rules::value::Neutral<U>),
    Head(Head<U>),
}

/// What stops a subject, read off its head.
enum Stops<U> {
    /// Nothing: it is a value form, or each copy computes it.
    Not,
    /// It is the address of a field inside the rigid, which is read on.
    Reads(crate::rules::value::Rigid),
    At(StuckAt<U>),
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// What stops a part the checker computes from coming to a value
    /// form, of a type where it is known; none where it does, or where it
    /// is stuck only at a constant of the definition in work.
    pub(crate) fn stuck_at(
        &mut self,
        value: Value<R::Unknown>,
        type_: Option<Value<R::Unknown>>,
    ) -> Rule<'s, Option<StuckAt<R::Unknown>>, R> {
        // What the checker computes runs with its memory.
        self.during(Way::Checker, |check| check.stuck_in_checker(value, type_))
    }

    fn stuck_in_checker(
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
                            // A static address is the symbol of the value
                            // its keys give: a value form where they are.
                            Some(Declaration::External { .. })
                                if self.known_name(node.global())
                                    == Some(luminus_terms::Known::StaticAddress) =>
                            {
                                (None, arguments.count)
                            }
                            // An address at a constant offset from one that is a
                            // value form is one: its arguments in the program are.
                            Some(Declaration::External { .. })
                                if self.known_name(node.global())
                                    == Some(Known::AddressAtOffset) =>
                            {
                                let type_ = self.state.declared_type(&self.run, node.mention)?;
                                (Some(self.telescope(type_)?), 0)
                            }
                            // A declared function that gives no type has no
                            // equation there: what it gives is not known.
                            Some(Declaration::External { .. }) if !self.gives_a_type(node)? => {
                                return Ok(Some(StuckAt::Call(value)));
                            }
                            // A type is compared by its arguments.
                            _ => (None, arguments.count),
                        };
                    self.held_parts(&mut work, arguments, telescope, parameters)?;
                }
                Value::Local(local) => match self.state.opened_local(local) {
                    Some(bound) => work.push((bound, type_)),
                    None => {
                        // An address of the checker's memory is no value
                        // form: it never reaches the program.
                        if matches!(
                            self.state.region.locals[local.0].origin,
                            crate::rules::value::Origin::Allocated
                        ) {
                            return Ok(Some(StuckAt::Allocated));
                        }
                        if !self.is_constant(local) {
                            return Ok(Some(StuckAt::Local(local)));
                        }
                    }
                },
                // A float literal is a value form (`floats.rs`).
                Value::Neutral(_) if self.float_literal(value)?.is_some() => {}
                Value::Neutral(neutral) => {
                    // A `match` on its spine whose subject the checker
                    // does not compute is a branch it cannot decide,
                    // whatever stops the subject (`language/values.md`,
                    // Constants that change).
                    let (subject, branches) = self.lowest_branch(neutral);
                    match self.neutral_stops(subject)? {
                        Stops::Not => {}
                        Stops::Reads(rigid) => work.push((Value::Rigid(rigid), None)),
                        Stops::At(StuckAt::Local(_) | StuckAt::Call(_)) if branches => {
                            return Ok(Some(StuckAt::Path(self.subject_value(subject))));
                        }
                        Stops::At(stuck) => return Ok(Some(stuck)),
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

    /// A call of a function the checker runs, at every argument, opened
    /// with the checker's memory (`language/values.md`, Functions the
    /// checker runs): its body, applied to the arguments, read to a value
    /// form part by part while the checker runs, so that what its body
    /// runs (an allocation, a read) is computed there and nowhere else.
    /// What waits on the call is eliminated again. None where the neutral
    /// is no such call. The value is one neutral's cell, so a check
    /// computes it once. O(the steps of the run, and the nodes of the
    /// value).
    pub(crate) fn checked_call(
        &mut self,
        spine: &Spine<R::Unknown>,
    ) -> Result<Option<Stepped<R::Unknown>>, Wrong> {
        let Some(DefinitionCalled {
            at,
            mention,
            arguments,
            ..
        }) = self.definition_called(spine)
        else {
            return Ok(None);
        };
        if !self.state.runs_in_checker(&self.run, mention) {
            return Ok(None);
        }
        let Some(Declaration::Definition { body, .. }) =
            self.state
                .declaration(&self.run, mention.global(), crate::rules::run::Part::Body)
        else {
            return Ok(None);
        };
        let ran = self.during(Way::Checker, |check| {
            let function = check.state.evaluate(
                &check.run,
                mention.reading(),
                body,
                crate::rules::value::Environment::EMPTY,
            )?;
            let value =
                check
                    .state
                    .eliminate_value(&check.run, function, Elimination::Apply(arguments))?;
            check.value_form(value)
        });
        Ok(Some(Stepped::given(at + 1, ran?)))
    }

    /// A value read to its weak head and each part it holds again, while
    /// the checker runs: a constructor, a tuple and a list of value
    /// forms. What stops stays as it is, for whoever reads it to say
    /// where. O(the nodes of the value), nesting with it.
    fn value_form(&mut self, value: Value<R::Unknown>) -> Result<Value<R::Unknown>, Wrong> {
        self.nested(|check| check.value_form_here(value))
    }

    fn value_form_here(&mut self, value: Value<R::Unknown>) -> Result<Value<R::Unknown>, Wrong> {
        self.state.step()?;
        let value = self.weak_head(value)?;
        let parts = |check: &mut Self, given: crate::rules::value::Arguments| {
            let mut parts = Vec::with_capacity(given.count as usize);
            for position in 0..given.count {
                let part = check
                    .state
                    .region
                    .value(given.start + position)
                    .ok_or(Wrong::Malformed)?;
                parts.push(check.value_form(part)?);
            }
            Ok::<_, Wrong>(check.state.run_of(&parts))
        };
        Ok(match value {
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                match node.arguments {
                    Some(given) => {
                        let arguments = parts(self, given)?;
                        self.state.region.rigid(crate::rules::value::RigidNode {
                            mention: node.mention,
                            arguments: Some(arguments),
                        })
                    }
                    None => value,
                }
            }
            Value::Tuple(tuple) => {
                let fields = self.state.region.tuples[tuple.0].fields;
                let fields = parts(self, fields)?;
                self.state.region.tuple(fields)
            }
            _ => value,
        })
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

    /// Whether every elimination on the spine of a neutral is the address
    /// of a field (`Elimination::Address`). O(the spine).
    fn fields_of_address(&self, neutral: crate::rules::value::Neutral<R::Unknown>) -> bool {
        let mut at = neutral;
        loop {
            let node = self.state.region.neutrals[at.0];
            if !matches!(node.elimination, Some(Elimination::Address(..))) {
                return false;
            }
            match node.of {
                Some(of) => at = of,
                None => return true,
            }
        }
    }

    /// Whether a declared member gives a type: the result of its type,
    /// under a variable for each binder, is a sort. O(the binders).
    fn gives_a_type(&mut self, node: crate::rules::value::RigidNode) -> Rule<'s, bool, R> {
        let type_ = self.state.declared_type(&self.run, node.mention)?;
        Ok(self.chosen_at_compile_time(type_)?
            && matches!(self.weak_head(type_)?, Value::FunctionType(_)))
    }

    /// What stops a subject the checker computes, read off its head: a
    /// variable that is no constant, a call that does not unfold and
    /// names more than constants, or nothing, where each copy computes
    /// it (`copies.rs`). O(the value, for a call).
    fn neutral_stops(&mut self, subject: Subject<R::Unknown>) -> Rule<'s, Stops<R::Unknown>, R> {
        let (head, elimination) = match subject {
            Subject::Node(neutral) => {
                let node = self.state.region.neutrals[neutral.0];
                (node.head, node.elimination)
            }
            Subject::Head(head) => (head, None),
        };
        Ok(match (head, elimination) {
            // The name of a function.
            (Head::Definition { .. } | Head::Join(..), None) => Stops::Not,
            // A call of a join point that does not open: it is
            // `unbounded`, or its list stops it at a variable, which the
            // arguments name.
            (Head::Join(..), Some(_)) => Stops::At(StuckAt::Unknown),
            // A proof, which nothing reads.
            (Head::Ap(_) | Head::Decided(_), _) => Stops::Not,
            // The address of a field inside an address that is a value
            // form: a symbol and a constant offset.
            (Head::Member(rigid), Some(_)) if matches!(subject, Subject::Node(neutral) if self.fields_of_address(neutral)) => {
                Stops::Reads(rigid)
            }
            // A move of tokens, which no constant holds; an array whose
            // count is no closed number, which each copy computes where
            // what it reads is constants of the definition alone.
            (Head::Unopened(_), _) => {
                let value = self.subject_value(subject);
                match self.stuck_only_at_constants(value)? {
                    true => Stops::Not,
                    false => Stops::At(StuckAt::Unknown),
                }
            }
            (Head::Local(local), _) if self.is_constant(local) => Stops::Not,
            (Head::Local(local), _) => Stops::At(StuckAt::Local(local)),
            // A call that does not unfold here, but names constants of
            // the definition and nothing else that varies, is computed
            // in each copy, which gives them values (`copies.rs`).
            (Head::Definition(_) | Head::Member(_), _) => {
                let value = self.subject_value(subject);
                match self.stuck_only_at_constants(value)? {
                    true => Stops::Not,
                    false => Stops::At(StuckAt::Call(value)),
                }
            }
            (Head::Cast(_) | Head::Unknown(_), _) => Stops::At(StuckAt::Unknown),
        })
    }

    /// A subject as a value: its neutral, or its head alone.
    fn subject_value(&mut self, subject: Subject<R::Unknown>) -> Value<R::Unknown> {
        match subject {
            Subject::Node(neutral) => Value::Neutral(neutral),
            Subject::Head(Head::Local(local)) => Value::Local(local),
            Subject::Head(Head::Member(rigid)) => Value::Rigid(rigid),
            Subject::Head(head) => self.state.region.neutral(head, None, None),
        }
    }

    /// The subject of the lowest `match`, or statement that takes a
    /// value apart, on the spine of a neutral, and whether there is one;
    /// the neutral itself where there is none. The lowest node of a spine
    /// holds its head and the first elimination, so a `match` there is on
    /// the head alone. O(the spine).
    fn lowest_branch(
        &self,
        neutral: crate::rules::value::Neutral<R::Unknown>,
    ) -> (Subject<R::Unknown>, bool) {
        let mut lowest = (Subject::Node(neutral), false);
        let mut at = neutral;
        loop {
            let node = self.state.region.neutrals[at.0];
            if matches!(
                node.elimination,
                Some(Elimination::Match(_) | Elimination::Take(..))
            ) {
                lowest = match node.of {
                    Some(of) => (Subject::Node(of), true),
                    None => (Subject::Head(node.head), true),
                };
            }
            match node.of {
                Some(of) => at = of,
                None => return lowest,
            }
        }
    }

    /// Whether a call that does not unfold waits only on constants of the
    /// definition in work: it names at least one, and every local it
    /// names is one (`is_constant`). Each copy gives them values and
    /// computes it again (`language/values.md`, Keys). O(the value).
    fn stuck_only_at_constants(&mut self, value: Value<R::Unknown>) -> Rule<'s, bool, R> {
        let named = self.locals_named(value)?;
        Ok(!named.is_empty() && named.into_iter().all(|local| self.is_constant(local)))
    }

    /// Whether a local is a constant of the definition in work, which each
    /// copy is given: a key, a binder chosen at compile time, a constant
    /// of a sequence, a field a pattern took out of one, or a name bound
    /// to one (`language/values.md`, What is closed). O(the fields and
    /// names it is inside).
    #[must_use]
    pub fn is_constant(&self, local: crate::rules::value::Local<R::Unknown>) -> bool {
        let mut at = local;
        loop {
            let node = self.state.region.locals[at.0];
            match (node.origin, node.value) {
                (Origin::Constant, _) => return true,
                (
                    Origin::Field {
                        from: Value::Local(whole),
                        ..
                    },
                    _,
                ) => at = whole,
                // A name bound to a constant, as the name a default
                // branch gives what it takes apart, is that constant.
                (_, Some(Value::Local(bound))) => at = bound,
                _ => return false,
            }
        }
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

    /// Whether a function type of the closure has what is chosen at
    /// compile time: a key, or a binder whose type is a sort or a family
    /// of types. O(the binders, and those of each family).
    pub(crate) fn chooses_at_compile_time(
        &mut self,
        closure: crate::rules::value::Closure,
    ) -> Rule<'s, bool, R> {
        let mut telescope = self.telescope_of(closure)?;
        while telescope.given() < telescope.count() {
            if self.next_binder(&telescope)?.constant {
                return Ok(true);
            }
            let type_ = self.parameter(&telescope)?;
            if self.chosen_at_compile_time(type_)? {
                return Ok(true);
            }
            self.bind(&mut telescope)?;
        }
        Ok(false)
    }

    /// Whether a type is a function type with what is chosen at compile
    /// time (`chooses_at_compile_time`), for a driver that decides where
    /// a function is compiled. O(the binders, and those of each family).
    ///
    /// # Errors
    ///
    /// At the bound of the check, or where the type cannot be read.
    pub fn type_chooses_at_compile_time(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Result<bool, Wrong> {
        match self.weak_head(type_)? {
            Value::FunctionType(closure) => match self.chooses_at_compile_time(closure) {
                Ok(chooses) => Ok(chooses),
                Err(Refusal::Stuck(_)) => Ok(false),
                Err(Refusal::Wrong(wrong)) => Err(wrong),
            },
            _ => Ok(false),
        }
    }

    /// Whether a value of a type holds a function type with what is
    /// chosen at compile time: the property of the walk of a type
    /// (`walk.rs`, `HoldsChosen`).
    pub(crate) fn holds_chosen(&mut self, type_: Value<R::Unknown>) -> Rule<'s, bool, R> {
        self.walk(&mut crate::rules::walk::HoldsChosen, type_)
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

/// What is chosen at compile time, as an extension: what it does at
/// each moment of a call.
pub(crate) struct Constants;

impl<'s, R: Run<'s>> crate::rules::extension::Extension<'s, R> for Constants {
    const RULES: crate::rules::extension::Table<'s, R> =
        crate::rules::extension::Table::of("constants").listens(
            crate::rules::told::Told::CallTyped,
            "a call that may demand a copy",
            |door, calling, moment| door.engine().copy_of_call(calling, moment),
        );
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// A call compiled here of a function with instance binders may
    /// demand a copy, which the replay reads once its arguments are
    /// known.
    fn copy_of_call(
        &mut self,
        calling: &mut crate::rules::told::Calling<R::Unknown, R::Place>,
        moment: &crate::rules::told::Moment<'_, R::Unknown>,
    ) -> Rule<'s, (), R> {
        let crate::rules::told::Moment::CallTyped { telescope } = *moment else {
            return Ok(());
        };
        if calling.kind() == luminus_terms::Kind::Runs
            && self.compiled_here()
            && self.chooses_at_compile_time(telescope.closure())?
        {
            let arguments = self.given(telescope);
            self.copy_called(calling.function(), arguments);
        }
        Ok(())
    }
}
