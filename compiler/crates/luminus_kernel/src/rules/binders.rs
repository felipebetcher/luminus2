//! The rules that bind binders: a function type, a tuple type and a
//! function, each a value its driver advances (`call.rs`, the pattern).
//!
//! **A telescope of binders.** Each binder's type is a type under
//! variables for those before it, its mark is one the type can have, and
//! its default, where it gives one, has its type. `Check::function_type`
//! and `Check::tuple_type` give the first step (`BindersStep`):
//!
//! - `Binder`: the type of a binder, walked in the environment of those
//!   before it (`AskingBinder::answer`), whose answer asks the default of
//!   the same binder at the type it was found (`AskingDefault::answer`):
//!   a second part of the binder, so the default is walked only once its
//!   binder is typed, and always then.
//! - `Waits`: the comparison of a default given with its binder's type
//!   is blocked (`Waiting`); the default is held, not taken.
//! - `Closed`: every binder is bound. For a function type it asks the
//!   result under them all (`AskingResult`); a tuple type is then typed.
//!
//! A binder the writer opens stays open across the driver's walk of the
//! binders after it and of the result, which the rule holds in its state
//! and closes in its last step. The step that asks a part carries the
//! binder bound since the step before (`AskingBinder::bound`,
//! `AskingResult::bound`), so the driver brings it into its scope before
//! it walks the part. A tuple type asks nothing after its last binder, so
//! no step carries that one.
//!
//! A function type that states no kind takes the least kind its binders
//! and result allow: erased where every part is, tracked where one is
//! used once, and one that runs otherwise (`language/theory.md`, Three
//! kinds of function). It stands at the `max` of the levels of its parts,
//! and a tuple type at the `max` of those of its fields.
//!
//! **A function** is checked against a function type of its kind and of
//! as many binders, and never inferred, since the type of its body is a
//! value and no term. `Check::function` gives the first step
//! (`FunctionStep`):
//!
//! - `Binder`: a binder, at the mark and the type of the binder of the
//!   type, under one variable for both. The driver answers the binder
//!   the source writes (`AskingFunctionBinder::answer_written`, whose
//!   default is asked next, at the type written, which must fit the type
//!   of the binder of the type), or that it states none and takes the
//!   type's (`AskingFunctionBinder::answer_stated`). A function against
//!   the type its signature writes (`Check::function_of`) takes each
//!   binder from that type, and its driver is asked none.
//! - `Body`: the body, under every binder, at the result type.
//! - `Waits`: a comparison is blocked: a default given with its binder's
//!   type, a type written with the type's, or the body with the result.
//! - `Typed`: the function, typed.
//!
//! Each step that asks a part carries the binders entered since the step
//! before (`AskingFunctionBinder::entered`, `AskingBody::entered`), each
//! with its variable and its mark, which the driver brings into scope.
//! Each binder holds its value as its mark and the class of its type say,
//! and one used once is used exactly once on every path of the body,
//! whose value is the result. An erased function counts nothing. The
//! kind of a function that states none is logged as it stands where it
//! is not found yet, and the body is walked as one that runs: the replay
//! reads it, and nothing waits on it.
//!
//! Time: O(1) for each binder beside the sort of its type, the class of
//! its mark and the comparison of a default with its type, or of a binder
//! with the type's. Space: the binders written, one slot each, in one box
//! that each step moves.

use luminus_terms::Unknown;
use luminus_terms::{Binder, Class, Default, Form, Kind, Kinded, Name, Read, Variable};

use crate::rules::action::FunctionMark;
use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::count::{Framed, Obligation, Spot};
use crate::rules::level::Found;
use crate::rules::run::{Refusal, Wrong};
use crate::rules::termination::{AwaitedBody, AwaitedSignature};
use crate::rules::typed::{Expected, Fresh, Typed};
use crate::rules::typing::{BinderPart, DefaultPart, Telescope};
use crate::rules::undecided::{Compared, GoesOn, Waiting};
use crate::rules::value::{Environment, Frame, Local, Value};

type Rule<T> = Result<T, Refusal>;

/// The mark and the type of a binder that writes a default, and whether
/// it gives one.
type Defaulted = (usize, Option<Class>, Value, bool);

/// A function type typed, its kind, and the level of the sort of each of
/// its binders.
pub type FunctionTyped = (Typed, Kinded<Unknown>, Vec<Found>);

/// The binders written, each with the variable the writer opened for it,
/// for the node of a writer: a run that reads opens none.
pub(crate) fn written_binders(written: &[(Option<Variable>, Binder)]) -> Vec<(Variable, Binder)> {
    written
        .iter()
        .filter_map(|(variable, binder)| variable.map(|variable| (variable, *binder)))
        .collect()
}

/// What a telescope of binders ends with, once every binder is bound: a
/// function type asks its result, a tuple type is typed. Sealed.
pub trait Closing: crate::rules::undecided::sealed::Sealed + Sized {
    /// The step after the last binder.
    type Closed;

    /// The step after the last binder, every binder bound.
    ///
    /// # Errors
    ///
    /// What the rule refuses of the whole.
    fn closed<'s>(binders: Box<Binders<Self>>, check: &mut Check<'s>) -> Rule<Self::Closed>;

    /// A binder bound, for what the rule records of it beyond the
    /// telescope.
    fn bound<'s>(&self, check: &mut Check<'s>, local: Value);
}

/// The binders of a function type: what the function type states.
pub struct OfFunctionType {
    stated: Option<Kind>,
    /// For the type of a constructor, how many binders of its former it
    /// starts with.
    builds: Option<usize>,
    /// Whether they are the parameters of the declared type of a member
    /// in work, which the calls in it are read against.
    of_signature: bool,
}

/// The binders of a tuple type.
pub struct OfTupleType;

/// A telescope of binders in work, between two steps. Only its rule makes
/// one and advances it; each step holds it in one box.
pub struct Binders<E> {
    node: Fresh,
    environment: Environment,
    frame: Frame,
    start: u32,
    count: usize,
    /// The binder asked next.
    position: usize,
    /// Whether one that writes no mark is told where the function is
    /// erased and its type is known to be used once: the binders of a
    /// function type, and of a constructor stated erased.
    unmarked_owed: bool,
    /// Each binder that writes no mark, its type and where it stands,
    /// where `unmarked_owed`: what it owes is asked once the kind of the
    /// function type is stated or found.
    unmarked: Vec<(Value, Spot)>,
    /// Whether one may be a key whose type names no binder before it that
    /// runs: those of a function type.
    keys: bool,
    /// The binders before that run, which the type of a key may not name.
    running: Vec<Local>,
    /// The mark and the type of each.
    typed: Vec<(Option<Class>, Value)>,
    defaults: Vec<Defaulted>,
    levels: Vec<Found>,
    /// Each binder as its node writes it, with the variable the writer
    /// opened for it.
    written: Vec<(Option<Variable>, Binder)>,
    /// The binder bound since the step the driver was given before.
    bound: Option<(usize, Value)>,
    of: E,
}

/// What the rule of a function type or of a tuple type answers to a step.
#[must_use]
pub enum BindersStep<E: Closing> {
    /// A binder, whose answer asks its default (`AskingDefault`).
    Binder(AskingBinder<E>),
    /// Boxed, since it is rare and the other steps are moved at each step.
    Waits(Box<Waiting<BindersWaits<E>>>),
    Closed(E::Closed),
}

/// The rule of a function type, between two steps.
pub type FunctionTypeStep<'s> = BindersStep<OfFunctionType>;

/// The rule of a tuple type, between two steps.
pub type TupleTypeStep<'s> = BindersStep<OfTupleType>;

/// The rule asks the type of a binder, in the environment of those before
/// it.
#[must_use]
pub struct AskingBinder<E> {
    binders: Box<Binders<E>>,
}

/// The rule asks the default of the binder it typed, at its type.
#[must_use]
pub struct AskingDefault<E> {
    binders: Box<Binders<E>>,
    part: BinderPart,
    type_: Value,
}

/// The rule of a function type asks its result, under every binder.
#[must_use]
pub struct AskingResult {
    binders: Box<Binders<OfFunctionType>>,
}

/// Where the rule stopped at the comparison of a default given with the
/// type of its binder.
pub struct BindersWaits<E> {
    asking: AskingDefault<E>,
    given: Typed,
}

impl<E> Binders<E> {
    /// The environment of the binders before `visible`.
    fn inside(&self, visible: usize) -> Environment {
        Environment::of(self.environment, self.frame, visible as u32)
    }
}

impl<'s, E: Closing> Binders<E> {
    /// The next binder, or the step after the last.
    fn next(self: Box<Self>, check: &mut Check<'s>) -> Rule<BindersStep<E>> {
        if self.position < self.count {
            check.work.stand_in(self.node, self.inside(self.position));
            return Ok(BindersStep::Binder(AskingBinder { binders: self }));
        }
        check.work.stand_in(self.node, self.inside(self.count));
        E::closed(self, check).map(BindersStep::Closed)
    }
}

impl<'s, E: Closing> AskingBinder<E> {
    /// The number of the binder asked.
    #[must_use]
    pub fn position(&self) -> usize {
        self.binders.position
    }

    /// The environment its type is walked in.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.binders.inside(self.binders.position)
    }

    /// The binder bound since the step before, with its number: in scope
    /// for this one.
    #[must_use]
    pub fn bound(&self) -> Option<(usize, Value)> {
        self.binders.bound
    }

    /// The binder, its type walked: a type, of a mark it can have. The
    /// rule asks its default next.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`, `KeyOutOfPlace`, and what the class of
    /// the type refuses of the mark.
    pub fn answer(self, check: &mut Check<'s>, part: BinderPart) -> Rule<AskingDefault<E>> {
        let mut binders = self.binders;
        binders.bound = None;
        check.take(&part.type_)?;
        binders.levels.push(check.is_sort(part.type_.type_())?);
        let type_ = check.value(&part.type_)?;
        let mark = part.mark;
        if part.constant && (!binders.keys || check.names_any(type_, &binders.running)?) {
            return Err(Wrong::KeyOutOfPlace.into());
        }
        match mark {
            Some(mark) => check.oblige(Obligation::Fits { mark, type_ })?,
            None if binders.unmarked_owed => binders.unmarked.push((type_, check.count.place)),
            None => {}
        }
        binders.typed.push((mark, type_));
        Ok(AskingDefault {
            binders,
            part,
            type_,
        })
    }
}

impl<'s, E: Closing> AskingDefault<E> {
    /// The number of the binder.
    #[must_use]
    pub fn position(&self) -> usize {
        self.binders.position
    }

    /// The environment the default is walked in: that of the binder.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.binders.inside(self.binders.position)
    }

    /// The type a default given is asked at: the binder's.
    #[must_use]
    pub fn expected(&self) -> Expected {
        Expected(self.type_)
    }

    /// What the binder writes for a call that leaves it out. A default
    /// given is compared with the type of the binder before it is taken.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`, and the unknown the comparison waits on.
    pub fn answer(self, check: &mut Check<'s>, default: DefaultPart) -> Rule<BindersStep<E>> {
        match default {
            DefaultPart::Written => self.finished(check, Default::Written),
            DefaultPart::Found => {
                let mut asking = self;
                // A key is erased at the call, so it may write a default
                // (`language/values.md`, Keys).
                if !asking.part.constant {
                    let position = asking.binders.position;
                    asking
                        .binders
                        .defaults
                        .push((position, asking.part.mark, asking.type_, false));
                }
                asking.finished(check, Default::Found)
            }
            DefaultPart::Given(given) => {
                if given.type_() != self.type_ {
                    let compared = check.has_type_or_waits(given.type_(), self.type_, |check| {
                        check.value(&given).map_err(Refusal::from)
                    })?;
                    if let Compared::Waits(blocked, comparison) = compared {
                        let waits = BindersWaits {
                            asking: self,
                            given,
                        };
                        return Ok(BindersStep::Waits(Box::new(Waiting::new(
                            waits, blocked, comparison,
                        ))));
                    }
                }
                self.given(check, given)
            }
        }
    }

    /// A default given, at the type of its binder: taken.
    fn given(mut self, check: &mut Check<'s>, given: Typed) -> Rule<BindersStep<E>> {
        check.take(&given)?;
        if !self.part.constant {
            let position = self.binders.position;
            self.binders
                .defaults
                .push((position, self.part.mark, self.type_, true));
        }
        let default = Default::Given(check.here(&given));
        self.finished(check, default)
    }

    /// The binder, its default answered: bound, and its binder opened in
    /// the writer, which stays open until the rule closes.
    fn finished(self, check: &mut Check<'s>, default: Default) -> Rule<BindersStep<E>> {
        let Self {
            mut binders,
            part,
            type_,
        } = self;
        let position = binders.position;
        let mark = part.mark;
        let type_term = check.here(&part.type_);
        let local = check.state.region.local(type_);
        check
            .state
            .region
            .give(binders.start + position as u32, local);
        if let Value::Local(local) = local
            && !part.constant
            && !check.chosen_at_compile_time(type_)?
            && matches!(
                check.held(mark, type_, Held::Linear),
                Ok(Held::Free | Held::Linear | Held::Tracked)
            )
        {
            binders.running.push(local);
        }
        let variable = check.bind_local(binders.node, Some(local));
        binders.written.push((
            variable,
            Binder {
                type_: type_term,
                name: part.name,
                mark,
                constant: part.constant,
                default,
            },
        ));
        binders.of.bound(check, local);
        binders.bound = Some((position, local));
        binders.position += 1;
        binders.next(check)
    }
}

impl<E: Closing> GoesOn for BindersWaits<E> {
    type Step = BindersStep<E>;

    fn go_on<'s>(self, check: &mut Check<'s>) -> Rule<BindersStep<E>> {
        self.asking.given(check, self.given)
    }
}

impl<E> crate::rules::undecided::sealed::Sealed for BindersWaits<E> {}
impl crate::rules::undecided::sealed::Sealed for OfFunctionType {}
impl crate::rules::undecided::sealed::Sealed for OfTupleType {}

impl Closing for OfFunctionType {
    type Closed = AskingResult;

    fn closed<'s>(binders: Box<Binders<Self>>, _: &mut Check<'s>) -> Rule<AskingResult> {
        Ok(AskingResult { binders })
    }

    fn bound<'s>(&self, check: &mut Check<'s>, local: Value) {
        if self.of_signature {
            check.parameter_of_caller(local);
        }
    }
}

impl Closing for OfTupleType {
    type Closed = Typed;

    fn closed<'s>(binders: Box<Binders<Self>>, check: &mut Check<'s>) -> Rule<Typed> {
        let Binders {
            node,
            environment,
            levels,
            written,
            ..
        } = *binders;
        check.leave();
        check.work.stand_in(node, environment);
        // A tuple type stands at the `max` of the levels of its fields,
        // the lowest level for none.
        let level = check.state.region.highest(&levels);
        Ok(
            check.typed(node, Value::Sort(None, level), None, |builder| {
                builder.tuple_type(&written_binders(&written))
            }),
        )
    }

    fn bound<'s>(&self, _: &mut Check<'s>, _: Value) {}
}

impl<'s> AskingResult {
    /// The environment the result is walked in: under every binder.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.binders.inside(self.binders.count)
    }

    /// The last binder bound, with its number: in scope for the result.
    #[must_use]
    pub fn bound(&self) -> Option<(usize, Value)> {
        self.binders.bound
    }

    /// The result, walked under every binder: a type. The answer is the
    /// function type typed, its kind, and the level of the sort of each
    /// binder.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`, and the unknown a class waits on.
    pub fn answer(self, check: &mut Check<'s>, result: Typed) -> Rule<FunctionTyped> {
        let Binders {
            node,
            environment,
            typed,
            defaults,
            levels,
            written,
            unmarked,
            of,
            ..
        } = *self.binders;
        let taken = check.take(&result);
        check.leave();
        check.work.stand_in(node, environment);
        taken?;
        let result_level = check.is_sort(result.type_())?;
        let result_value = check.value(&result)?;
        let kind = match of.stated {
            Some(kind) => Kinded::Is(kind),
            None => check.kind_of(typed.clone(), result_value)?,
        };
        // A function type with what is chosen at compile time has no
        // value in the program: a binder in the program that is no key,
        // and the result, hold none of it, at any depth
        // (`language/values.md`, What is chosen at compile time). A field
        // of a `type` may: a value of the `type` is then a key or held
        // `ghost`.
        if of.builds.is_none() && kind == Kinded::Is(Kind::Runs) {
            let parts = typed
                .into_iter()
                .enumerate()
                .filter(|(position, _)| !written[*position].1.constant)
                .map(|(_, part)| part)
                .chain([(None, result_value)]);
            for (mark, type_) in parts {
                check.oblige(Obligation::Unchosen { mark, type_ })?;
            }
        }
        // A binder of an erased function that writes no mark is of no type
        // known to be used once, whether the kind is stated or found
        // (`language/theory.md`, Three kinds of function): asked where
        // the binder stands, once the kind is known.
        let place = check.count.place;
        for (type_, at) in unmarked {
            check.count.place = at;
            check.oblige(Obligation::NotCounted { type_, kind })?;
        }
        check.count.place = place;
        // Only a default asks whether the function runs.
        let runs = !defaults.is_empty() && check.kind_value(kind)? != Kind::Erased;
        for (position, mark, type_, given) in defaults {
            let owed = match of.builds {
                // A binder of the former, an erased callee.
                Some(former) if position < former => continue,
                Some(_) => Obligation::DefaultedField {
                    result: result_value,
                    mark,
                    type_,
                    given,
                },
                None if runs => Obligation::Defaulted { mark, type_, given },
                None => continue,
            };
            check.oblige(owed)?;
        }
        // A function type stands at the `max` of the levels of its parts.
        let mut parts = levels.clone();
        parts.push(result_level);
        let level = check.state.region.highest(&parts);
        let result = check.here(&result);
        let written_kind = kind;
        let typed = check.typed(node, Value::Sort(None, level), None, |builder| {
            builder.function_type(written_kind, &written_binders(&written), result)
        });
        Ok((typed, kind, levels))
    }
}

impl<'s> Check<'s> {
    /// The telescope of `count` binders, its first step: the position of
    /// a type is entered, and the writer stands in each binder's
    /// environment as the binder is asked.
    fn binders<E: Closing>(
        &mut self,
        node: Fresh,
        count: usize,
        (unmarked_owed, keys): (bool, bool),
        of: E,
    ) -> Rule<BindersStep<E>> {
        let environment = self.work.environment(node);
        let frame = self.state.region.frame(environment, count);
        let start = self.state.region.frames[frame.0].start;
        let binders = Box::new(Binders {
            node,
            environment,
            frame,
            start,
            count,
            position: 0,
            unmarked_owed,
            keys,
            unmarked: Vec::new(),
            running: Vec::new(),
            typed: Vec::with_capacity(count),
            defaults: Vec::new(),
            levels: Vec::with_capacity(count),
            written: Vec::with_capacity(count),
            bound: None,
            of,
        });
        binders.next(self)
    }

    /// The rule of a function type (the top of this module): its first
    /// step. `stated` is the kind the type states.
    ///
    /// A default stands on a binder that does not run, or on any binder
    /// of an erased function, and a token takes `= _` alone
    /// (`language/syntax.md`, Defaults). `builds` says the binders are
    /// those of a constructor, the given number of them the binders of
    /// its former and the rest its fields: its type says nothing of a
    /// call, a default on a binder of the former is the former's, an
    /// erased callee, and a default on a field is judged by the class of
    /// the type it builds, an erased callee where that is `ghost`.
    /// `signature` is given where the type is the declared type of the
    /// member in work (`termination.rs`, `AwaitedSignature`): its binders
    /// are then the parameters the calls in it are read against.
    ///
    /// # Errors
    ///
    /// What the class of the first binder refuses, and `Malformed` where
    /// `signature` is not that of the body in work.
    pub fn function_type(
        &mut self,
        node: Fresh,
        count: usize,
        stated: Option<Kind>,
        builds: Option<usize>,
        signature: Option<AwaitedSignature>,
    ) -> Rule<FunctionTypeStep<'s>> {
        let of_signature = match signature {
            Some(signature) => {
                self.signature_of_caller(signature)?;
                true
            }
            None => false,
        };
        self.enter_type();
        let of = OfFunctionType {
            stated,
            builds,
            of_signature,
        };
        // The binders of a constructor are read as the type it builds
        // holds its fields; those of any other function type owe a mark
        // where its kind, stated or found, is erased.
        let unmarked_owed = builds.is_none() || stated == Some(Kind::Erased);
        self.binders(node, count, (unmarked_owed, builds.is_none()), of)
    }

    /// The rule of a tuple type: each field's type is a type, under
    /// variables for the fields before it. Its first step.
    ///
    /// # Errors
    ///
    /// What the class of the first field refuses.
    pub fn tuple_type(&mut self, node: Fresh, count: usize) -> Rule<TupleTypeStep<'s>> {
        self.enter_type();
        self.binders(node, count, (false, false), OfTupleType)
    }
}

/// A function in work, between two steps. Only its rule makes one and
/// advances it; each step holds it in one box.
pub struct Function {
    node: Fresh,
    expected: Expected,
    environment: Environment,
    telescope: Telescope,
    kind: Kinded<Unknown>,
    count: usize,
    frame: Frame,
    start: u32,
    /// Whether it is the whole value of a definition, which is compiled
    /// once for each value of its keys.
    whole_value: bool,
    /// The binders its type calls through.
    called: Vec<u32>,
    /// Whether it is the function of a join point (`Some(true)`) or of a
    /// member that calls itself.
    of_caller: Option<bool>,
    begun: FunctionMark,
    /// The binders its type writes, for a function against the type its
    /// signature writes; none where its driver is asked each.
    of_type: Option<Vec<Binder>>,
    position: usize,
    written: Vec<(Option<Variable>, Binder)>,
    /// The binders entered since the step the driver was given before.
    entered: Vec<Entered>,
}

/// A binder of a function entered: its number, its variable and its mark.
pub type Entered = (usize, Value, Option<Class>);

/// A binder of a function as its type has it, and the variable for it.
#[derive(Clone, Copy)]
struct OfType {
    mark: Option<Class>,
    constant: bool,
    asked: Value,
    local: Value,
}

/// What the rule of a function answers to a step.
#[must_use]
pub enum FunctionStep {
    Binder(AskingFunctionBinder),
    Body(AskingBody),
    /// Boxed, since it is rare and the other steps are moved at each step.
    Waits(Box<Waiting<FunctionWaits>>),
    Typed(Typed),
}

/// The rule asks a binder of a function: the position of its type is
/// entered.
#[must_use]
pub struct AskingFunctionBinder {
    function: Box<Function>,
    binder: OfType,
}

/// The rule asks the default of a binder of a function the source
/// writes, at the type written.
#[must_use]
pub struct AskingFunctionDefault {
    function: Box<Function>,
    binder: OfType,
    part: BinderPart,
    found: Value,
}

/// The rule asks the body of a function, under every binder.
#[must_use]
pub struct AskingBody {
    function: Box<Function>,
    result: Value,
}

/// Where the rule of a function stopped at a comparison that is blocked.
pub enum FunctionWaits {
    /// A default given, at the type written of its binder.
    Default(AskingFunctionDefault, Typed),
    /// The type written of a binder, with the type's.
    Written(AskingFunctionDefault, Default),
    /// The body, at the result type.
    Body(AskingBody, Typed),
}

impl<'s> Function {
    /// The environment of the binders before `visible`.
    fn inside(&self, visible: usize) -> Environment {
        Environment::of(self.environment, self.frame, visible as u32)
    }

    /// The next binder, or the body once every binder is entered. A
    /// binder the type writes is entered here, with no step.
    fn next(mut self: Box<Self>, check: &mut Check<'s>) -> Rule<FunctionStep> {
        while self.position < self.count {
            let of = check.next_binder(&self.telescope)?;
            let asked = check.parameter(&self.telescope)?;
            let local = check.state.region.local(asked);
            check.give(&mut self.telescope, local)?;
            check.work.stand_in(self.node, self.inside(self.position));
            check.enter_type();
            let binder = OfType {
                mark: of.mark,
                constant: of.constant,
                asked,
                local,
            };
            let Some(written) = &self.of_type else {
                return Ok(FunctionStep::Binder(AskingFunctionBinder {
                    function: self,
                    binder,
                }));
            };
            let written = *written.get(self.position).ok_or(Wrong::BinderCount)?;
            if written.mark != binder.mark {
                return Err(Wrong::Mark.into());
            }
            self.entered_with(check, binder, written)?;
        }
        check.work.stand_in(self.node, self.inside(self.count));
        let result = check.result(&self.telescope)?;
        check.lambda_result(result);
        let mark = check.positions_entered();
        check.enter_result(result);
        // The result of the function that is the value of a definition
        // holds what its value holds.
        if self.whole_value {
            check.hold_here(mark);
        }
        Ok(FunctionStep::Body(AskingBody {
            function: self,
            result,
        }))
    }

    /// A binder, as written or stated: its position is left, it is
    /// checked against the binder of the type, and its variable is
    /// bound, held as its mark and the class of its type say.
    fn entered_with(&mut self, check: &mut Check<'s>, binder: OfType, written: Binder) -> Rule<()> {
        check.leave();
        let OfType {
            mark,
            constant,
            asked,
            local,
        } = binder;
        // A constant a loop writes is a binder of its join point: a write
        // on a path the checker does not decide.
        if constant && self.of_caller == Some(true) {
            return Err(Wrong::Fault(crate::rules::count::FaultKind::UndecidedPath).into());
        }
        // What is chosen at compile time belongs to a definition: a key,
        // or a binder whose type is a sort or a family of types, of a
        // function value that runs is LUS2018.
        let chosen = !self.whole_value
            && self.of_caller.is_none()
            && self.kind == Kinded::Is(Kind::Runs)
            && check.chosen_at_compile_time(asked)?;
        if written.constant != constant || (constant && !self.whole_value) || chosen {
            return Err(Wrong::KeyOutOfPlace.into());
        }
        let position = self.position;
        self.written
            .push((check.bind_local(self.node, Some(local)), written));
        check.state.region.give(self.start + position as u32, local);
        // A binder of a function the checker runs is a constant.
        let constant = constant
            || self.kind == Kinded::Is(Kind::Checked)
            || (self.kind != Kinded::Is(Kind::Erased) && check.chosen_at_compile_time(asked)?);
        if constant {
            check.bound_constant(local);
        } else {
            check.bound(local, mark, None, 0);
        }
        if self.of_caller.is_some() {
            check.parameter_of_caller(local);
        }
        if let (true, Value::Local(local)) = (self.called.contains(&(position as u32)), local) {
            check.state.region.locals[local.0].called_through = true;
        }
        self.entered.push((position, local, mark));
        self.position += 1;
        Ok(())
    }
}

impl<'s> AskingFunctionBinder {
    /// The number of the binder asked.
    #[must_use]
    pub fn position(&self) -> usize {
        self.function.position
    }

    /// The environment of the binders before it.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.function.inside(self.function.position)
    }

    /// The type of the binder of the type, which a binder written must
    /// fit.
    #[must_use]
    pub fn expected(&self) -> Expected {
        Expected(self.binder.asked)
    }

    /// The binders entered since the step before, each with its number,
    /// its variable and its mark: in scope for this one.
    #[must_use]
    pub fn entered(&self) -> &[Entered] {
        &self.function.entered
    }

    /// The binder writes no type, and takes the type's, named `name`.
    ///
    /// # Errors
    ///
    /// `KeyOutOfPlace`, and what writing the type back refuses.
    pub fn answer_stated(self, check: &mut Check<'s>, name: Option<Name>) -> Rule<FunctionStep> {
        let Self {
            mut function,
            binder,
        } = self;
        function.entered.clear();
        let type_ = check.stated(function.node, binder.asked, Value::sort(None), |_| None)?;
        let written = Binder {
            type_,
            name,
            mark: binder.mark,
            constant: binder.constant,
            default: Default::Written,
        };
        function.entered_with(check, binder, written)?;
        function.next(check)
    }

    /// The binder the source writes, its type walked in the position
    /// entered: a type. Its default is asked next, at that type.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`.
    pub fn answer_written(
        self,
        check: &mut Check<'s>,
        part: BinderPart,
    ) -> Rule<AskingFunctionDefault> {
        let Self {
            mut function,
            binder,
        } = self;
        function.entered.clear();
        check.take(&part.type_)?;
        check.is_sort(part.type_.type_())?;
        let found = check.value(&part.type_)?;
        Ok(AskingFunctionDefault {
            function,
            binder,
            part,
            found,
        })
    }
}

impl<'s> AskingFunctionDefault {
    /// The number of the binder.
    #[must_use]
    pub fn position(&self) -> usize {
        self.function.position
    }

    /// The environment the default is walked in: that of the binder.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.function.inside(self.function.position)
    }

    /// The type a default given is asked at: the type written.
    #[must_use]
    pub fn expected(&self) -> Expected {
        Expected(self.found)
    }

    /// What the binder writes for a call that leaves it out. A default
    /// given is compared with the type written before it is taken, and
    /// the type written with the type of the binder of the type.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`, `Mark`, and the unknown a comparison
    /// waits on.
    pub fn answer(self, check: &mut Check<'s>, default: DefaultPart) -> Rule<FunctionStep> {
        match default {
            DefaultPart::Written => self.defaulted(check, Default::Written),
            DefaultPart::Found => self.defaulted(check, Default::Found),
            DefaultPart::Given(given) => {
                if given.type_() != self.found {
                    let compared = check.has_type_or_waits(given.type_(), self.found, |check| {
                        check.value(&given).map_err(Refusal::from)
                    })?;
                    if let Compared::Waits(blocked, comparison) = compared {
                        let waits = FunctionWaits::Default(self, given);
                        return Ok(FunctionStep::Waits(Box::new(Waiting::new(
                            waits, blocked, comparison,
                        ))));
                    }
                }
                self.given(check, given)
            }
        }
    }

    /// A default given, at the type written: taken.
    fn given(self, check: &mut Check<'s>, given: Typed) -> Rule<FunctionStep> {
        check.take(&given)?;
        let default = Default::Given(check.here(&given));
        self.defaulted(check, default)
    }

    /// The default answered: the type written is compared with the type
    /// of the binder of the type.
    fn defaulted(self, check: &mut Check<'s>, default: Default) -> Rule<FunctionStep> {
        match check.fit_or_waits(self.found, self.binder.asked)? {
            Compared::Holds => self.fitted(check, default),
            Compared::Waits(blocked, comparison) => {
                let waits = FunctionWaits::Written(self, default);
                Ok(FunctionStep::Waits(Box::new(Waiting::new(
                    waits, blocked, comparison,
                ))))
            }
        }
    }

    /// The type written fits the type's: the binder is entered, of a mark
    /// that is the type's.
    fn fitted(self, check: &mut Check<'s>, default: Default) -> Rule<FunctionStep> {
        let Self {
            mut function,
            binder,
            part,
            found,
        } = self;
        if !check.marks_one(part.mark, binder.mark, found)? {
            return Err(Wrong::Mark.into());
        }
        let written = Binder {
            type_: check.here(&part.type_),
            name: part.name,
            mark: binder.mark,
            constant: part.constant,
            default,
        };
        function.entered_with(check, binder, written)?;
        function.next(check)
    }
}

impl<'s> AskingBody {
    /// The environment the body is walked in: under every binder.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.function.inside(self.function.count)
    }

    /// The type the body is asked at: the result type.
    #[must_use]
    pub fn expected(&self) -> Expected {
        Expected(self.result)
    }

    /// The binders entered since the step before, as
    /// `AskingFunctionBinder::entered`: in scope for the body.
    #[must_use]
    pub fn entered(&self) -> &[Entered] {
        &self.function.entered
    }

    /// The body, walked under every binder: compared with the result
    /// type before it is taken.
    ///
    /// # Errors
    ///
    /// `Mismatch`, and the unknown the comparison waits on.
    pub fn answer(self, check: &mut Check<'s>, body: Typed) -> Rule<FunctionStep> {
        if body.type_() != self.result {
            let compared = check.has_type_or_waits(body.type_(), self.result, |check| {
                check.value(&body).map_err(Refusal::from)
            })?;
            if let Compared::Waits(blocked, comparison) = compared {
                let waits = FunctionWaits::Body(self, body);
                return Ok(FunctionStep::Waits(Box::new(Waiting::new(
                    waits, blocked, comparison,
                ))));
            }
        }
        self.ended(check, body)
    }

    /// The body, at the result type: taken, and the function ends and
    /// writes its node, stating what it ran.
    fn ended(self, check: &mut Check<'s>, body: Typed) -> Rule<FunctionStep> {
        let Self { function, result } = self;
        let Function {
            node,
            expected,
            environment,
            kind,
            begun,
            written,
            ..
        } = *function;
        check.take(&body)?;
        check.value_ends_path(result);
        check.leave();
        if kind == Kinded::Is(Kind::Erased) {
            check.leave();
        }
        check.work.stand_in(node, environment);
        let ran = check.function_ends(kind, begun);
        let body = check.here(&body);
        let written_kind = kind;
        let typed = check.typed(node, expected.type_(), None, |builder| {
            builder.function(written_kind, &written_binders(&written), body)
        });
        check.function_ran(typed.term(), ran);
        Ok(FunctionStep::Typed(typed))
    }
}

impl GoesOn for FunctionWaits {
    type Step = FunctionStep;

    fn go_on<'s>(self, check: &mut Check<'s>) -> Rule<FunctionStep> {
        match self {
            Self::Default(asking, given) => asking.given(check, given),
            Self::Written(asking, default) => asking.fitted(check, default),
            Self::Body(asking, body) => asking.ended(check, body),
        }
    }
}

impl crate::rules::undecided::sealed::Sealed for FunctionWaits {}

impl<'s> Check<'s> {
    /// The rule of a function (the top of this module): its first step.
    /// The type expected is a function type of its kind, `stated` where
    /// it states one, and of `count` binders. `body` is given where the
    /// function is the body in work (`termination.rs`, `AwaitedBody`):
    /// its binders are then the parameters its calls are read against.
    ///
    /// # Errors
    ///
    /// `FunctionUnexpected`, `Kind`, `BinderCount`, the unknown the type
    /// waits on, and `Malformed` where `body` is not the body in work.
    pub fn function(
        &mut self,
        node: Fresh,
        expected: Expected,
        (stated, count): (Option<Kind>, usize),
        body: Option<AwaitedBody>,
    ) -> Rule<FunctionStep> {
        self.function_over(node, expected, (stated, count), None, body)
    }

    /// The rule of a function against the function type its signature
    /// writes, which a rule typed: its binders are those of the type,
    /// read off the term the rule wrote, and the driver is asked none. A
    /// function is of the kind of the type its signature writes. The
    /// signature is a part the rule takes, so its walk stands where the
    /// function does, wherever the driver read it.
    ///
    /// # Errors
    ///
    /// `Misplaced` where a name was bound in front since the type was
    /// written, or where it was walked in place at another position, and
    /// what the rule of a function refuses.
    pub fn function_of(
        &mut self,
        node: Fresh,
        type_: &Typed,
        count: usize,
        body: Option<AwaitedBody>,
    ) -> Rule<FunctionStep> {
        if type_.depth() != self.work.depth() {
            return Err(Wrong::Misplaced.into());
        }
        self.take_place(type_)?;
        let Form::FunctionType { binders, .. } = self.work.form(type_.term()) else {
            return Err(Wrong::Malformed.into());
        };
        let written: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        let expected = self.value(type_)?;
        let expected = self.expected(expected);
        self.function_over(node, expected, (None, count), Some(written), body)
    }

    /// The rule of a function, from the binders of its type where it
    /// takes them from there.
    fn function_over(
        &mut self,
        node: Fresh,
        expected: Expected,
        (stated, count): (Option<Kind>, usize),
        of_type: Option<Vec<Binder>>,
        body: Option<AwaitedBody>,
    ) -> Rule<FunctionStep> {
        let environment = self.work.environment(node);
        let telescope = self.telescope_or(expected.type_(), Wrong::FunctionUnexpected)?;
        // A function that states a kind is of the kind of its type. One
        // that states none takes it, and where it is not found yet the
        // body is walked as one that runs, the kind is logged as it
        // stands, and the replay reads it: the result the kind waits on
        // may be what the body gives.
        let kind = match (stated, telescope.kind()) {
            (Some(stated), _) => {
                if self.telescope_kind(&telescope)? != stated {
                    return Err(Wrong::Kind.into());
                }
                Kinded::Is(stated)
            }
            (None, Some(kind)) => Kinded::Is(kind),
            (None, None) => {
                let closure = self.state.region.closures[telescope.closure().0];
                // The rule logs the kind as it stands: the replay reads
                // one that waits.
                match self.kind_read(closure) {
                    Ok(kind) => Kinded::Is(kind),
                    Err(Refusal::Stuck(unknown)) => Kinded::Waits(unknown),
                    Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => {
                        return Err(wrong.into());
                    }
                }
            }
        };
        if (telescope.count() - telescope.given()) as usize != count {
            return Err(Wrong::BinderCount.into());
        }
        let frame = self.state.region.frame(environment, count);
        let start = self.state.region.frames[frame.0].start;
        // A function with a key is the whole value of a definition, which
        // is compiled once for each value of its keys.
        let whole_value = self.at_value_of_definition();
        let called = self.called_through(telescope.closure())?;
        let of_caller = match body {
            Some(body) => Some(self.function_of_caller(body)?),
            None => None,
        };
        let framed = match of_caller {
            Some(true) => Framed::Loop,
            _ => Framed::Function,
        };
        let begun = self.function_begins(kind, framed);
        if kind == Kinded::Is(Kind::Erased) {
            self.enter_erased();
        }
        let function = Box::new(Function {
            node,
            expected,
            environment,
            telescope,
            kind,
            count,
            frame,
            start,
            whole_value,
            called,
            of_caller,
            begun,
            of_type,
            position: 0,
            written: Vec::with_capacity(count),
            entered: Vec::new(),
        });
        function.next(self)
    }
}
