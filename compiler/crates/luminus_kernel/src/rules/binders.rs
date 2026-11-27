//! The rules that bind binders: a function type and a tuple type, each a
//! value its driver advances (`call.rs`, the pattern).
//!
//! **A telescope of binders.** Each binder's type is a type under
//! variables for those before it, its mark is one the type can have, and
//! its default, where it gives one, has its type. `Check::function_type`
//! and `Check::tuple_type` give the first step (`BindersStep`):
//!
//! - `Binder`: the type of a binder, walked in the environment of those
//!   before it (`AskingBinder::answer`).
//! - `Default`: the default of the same binder, at the type its binder
//!   was found (`AskingDefault::answer`): a second part of the binder, so
//!   the default is walked only once its binder is typed.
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
//! Time: O(1) for each binder beside the sort of its type, the class of
//! its mark and the comparison of a default with its type. Space: the
//! binders written, one slot each, in one box that each step moves.

use luminus_terms::{Binder, Class, Default, Kind, Kinded, Variable};

use crate::rules::check::Check;
use crate::rules::class::Held;
use crate::rules::count::Obligation;
use crate::rules::level::Found;
use crate::rules::run::{Refusal, Run, Wrong};
use crate::rules::typed::{Expected, Over, Typed, Writing};
use crate::rules::typing::{BinderPart, DefaultPart};
use crate::rules::undecided::{Compared, GoesOn, Waiting};
use crate::rules::value::{Environment, Frame, Local, Value};

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// The mark and the type of a binder that writes a default, and whether
/// it gives one.
type Defaulted<U> = (usize, Option<Class>, Value<U>, bool);

/// A function type typed, its kind, and the level of the sort of each of
/// its binders.
pub type FunctionTyped<U> = (Typed<U>, Kinded<U>, Vec<Found>);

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
pub trait Closing<'s, R: Run<'s>>: crate::rules::undecided::sealed::Sealed + Sized {
    /// The step after the last binder.
    type Closed;

    /// The step after the last binder, every binder bound.
    ///
    /// # Errors
    ///
    /// What the rule refuses of the whole.
    fn closed(
        binders: Box<Binders<'s, R, Self>>,
        check: &mut Check<'s, R>,
    ) -> Rule<'s, Self::Closed, R>;

    /// A binder bound, for what the rule records of it beyond the
    /// telescope.
    fn bound(&self, check: &mut Check<'s, R>, local: Value<R::Unknown>);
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
    /// Whether the body of the member was held while the type is walked.
    held: bool,
}

/// The binders of a tuple type.
pub struct OfTupleType;

/// A telescope of binders in work, between two steps. Only its rule makes
/// one and advances it; each step holds it in one box.
pub struct Binders<'s, R: Run<'s>, E> {
    node: Over<'s, R>,
    environment: Environment,
    frame: Frame,
    start: u32,
    count: usize,
    /// The binder asked next.
    position: usize,
    /// Whether they are the binders of a function stated erased: one that
    /// writes no mark is told where its type is known to be used once.
    ghost: bool,
    /// Whether one may be a key whose type names no binder before it that
    /// runs: those of a function type.
    keys: bool,
    /// The binders before that run, which the type of a key may not name.
    running: Vec<Local<R::Unknown>>,
    /// The mark and the type of each.
    typed: Vec<(Option<Class>, Value<R::Unknown>)>,
    defaults: Vec<Defaulted<R::Unknown>>,
    levels: Vec<Found>,
    /// Each binder as its node writes it, with the variable the writer
    /// opened for it.
    written: Vec<(Option<Variable>, Binder)>,
    /// The binder bound since the step the driver was given before.
    bound: Option<(usize, Value<R::Unknown>)>,
    of: E,
}

/// What the rule of a function type or of a tuple type answers to a step.
#[must_use]
pub enum BindersStep<'s, R: Run<'s>, E: Closing<'s, R>> {
    Binder(AskingBinder<'s, R, E>),
    Default(AskingDefault<'s, R, E>),
    /// Boxed, since it is rare and the other steps are moved at each step.
    Waits(Box<Waiting<R::Unknown, BindersWaits<'s, R, E>>>),
    Closed(E::Closed),
}

/// The rule of a function type, between two steps.
pub type FunctionTypeStep<'s, R> = BindersStep<'s, R, OfFunctionType>;

/// The rule of a tuple type, between two steps.
pub type TupleTypeStep<'s, R> = BindersStep<'s, R, OfTupleType>;

/// The rule asks the type of a binder, in the environment of those before
/// it.
#[must_use]
pub struct AskingBinder<'s, R: Run<'s>, E> {
    binders: Box<Binders<'s, R, E>>,
}

/// The rule asks the default of the binder it typed, at its type.
#[must_use]
pub struct AskingDefault<'s, R: Run<'s>, E> {
    binders: Box<Binders<'s, R, E>>,
    part: BinderPart<R::Unknown>,
    type_: Value<R::Unknown>,
}

/// The rule of a function type asks its result, under every binder.
#[must_use]
pub struct AskingResult<'s, R: Run<'s>> {
    binders: Box<Binders<'s, R, OfFunctionType>>,
}

/// Where the rule stopped at the comparison of a default given with the
/// type of its binder.
pub struct BindersWaits<'s, R: Run<'s>, E> {
    asking: AskingDefault<'s, R, E>,
    given: Typed<R::Unknown>,
}

impl<'s, R: Run<'s>, E> Binders<'s, R, E> {
    /// The environment of the binders before `visible`.
    fn inside(&self, visible: usize) -> Environment {
        Environment::of(self.environment, self.frame, visible as u32)
    }
}

impl<'s, R: Run<'s>, E: Closing<'s, R>> Binders<'s, R, E> {
    /// The next binder, or the step after the last.
    fn next(self: Box<Self>, check: &mut Check<'s, R>) -> Rule<'s, BindersStep<'s, R, E>, R> {
        if self.position < self.count {
            check
                .run
                .writing()
                .stand_in(self.node, self.inside(self.position));
            return Ok(BindersStep::Binder(AskingBinder { binders: self }));
        }
        check
            .run
            .writing()
            .stand_in(self.node, self.inside(self.count));
        E::closed(self, check).map(BindersStep::Closed)
    }
}

impl<'s, R: Run<'s>, E: Closing<'s, R>> AskingBinder<'s, R, E> {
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
    pub fn bound(&self) -> Option<(usize, Value<R::Unknown>)> {
        self.binders.bound
    }

    /// The binder, its type walked: a type, of a mark it can have. The
    /// rule asks its default next.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`, `KeyOutOfPlace`, and what the class of
    /// the type refuses of the mark.
    pub fn answer(
        self,
        check: &mut Check<'s, R>,
        part: BinderPart<R::Unknown>,
    ) -> Rule<'s, BindersStep<'s, R, E>, R> {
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
            Some(mark) => check.oblige(Obligation::Fits { mark, type_ }),
            None if binders.ghost => check.oblige(Obligation::NotCounted { type_ }),
            None => Ok(()),
        }?;
        binders.typed.push((mark, type_));
        Ok(BindersStep::Default(AskingDefault {
            binders,
            part,
            type_,
        }))
    }
}

impl<'s, R: Run<'s>, E: Closing<'s, R>> AskingDefault<'s, R, E> {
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
    pub fn expected(&self) -> Expected<R::Unknown> {
        Expected(self.type_)
    }

    /// What the binder writes for a call that leaves it out. A default
    /// given is compared with the type of the binder before it is taken.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `Mismatch`, and the unknown the comparison waits on.
    pub fn answer(
        self,
        check: &mut Check<'s, R>,
        default: DefaultPart<R::Unknown>,
    ) -> Rule<'s, BindersStep<'s, R, E>, R> {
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
    fn given(
        mut self,
        check: &mut Check<'s, R>,
        given: Typed<R::Unknown>,
    ) -> Rule<'s, BindersStep<'s, R, E>, R> {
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
    fn finished(
        self,
        check: &mut Check<'s, R>,
        default: Default,
    ) -> Rule<'s, BindersStep<'s, R, E>, R> {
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
        let variable = check.run.writing().bind(binders.node);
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

impl<'s, R: Run<'s>, E: Closing<'s, R>> GoesOn<'s, R> for BindersWaits<'s, R, E> {
    type Step = BindersStep<'s, R, E>;

    fn go_on(self, check: &mut Check<'s, R>) -> Rule<'s, BindersStep<'s, R, E>, R> {
        self.asking.given(check, self.given)
    }
}

impl<'s, R: Run<'s>, E> crate::rules::undecided::sealed::Sealed for BindersWaits<'s, R, E> {}
impl crate::rules::undecided::sealed::Sealed for OfFunctionType {}
impl crate::rules::undecided::sealed::Sealed for OfTupleType {}

impl<'s, R: Run<'s>> Closing<'s, R> for OfFunctionType {
    type Closed = AskingResult<'s, R>;

    fn closed(
        binders: Box<Binders<'s, R, Self>>,
        _: &mut Check<'s, R>,
    ) -> Rule<'s, AskingResult<'s, R>, R> {
        Ok(AskingResult { binders })
    }

    fn bound(&self, check: &mut Check<'s, R>, local: Value<R::Unknown>) {
        if self.of_signature {
            check.parameter_of_caller(local);
        }
    }
}

impl<'s, R: Run<'s>> Closing<'s, R> for OfTupleType {
    type Closed = Typed<R::Unknown>;

    fn closed(
        binders: Box<Binders<'s, R, Self>>,
        check: &mut Check<'s, R>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Binders {
            node,
            environment,
            levels,
            written,
            ..
        } = *binders;
        check.leave();
        check.run.writing().stand_in(node, environment);
        // A tuple type stands at the `max` of the levels of its fields,
        // the lowest level for none.
        let level = check.state.region.highest(&levels);
        Ok(
            check.typed(node, Value::Sort(None, level), None, |builder| {
                builder.tuple_type(&written_binders(&written))
            }),
        )
    }

    fn bound(&self, _: &mut Check<'s, R>, _: Value<R::Unknown>) {}
}

impl<'s, R: Run<'s>> AskingResult<'s, R> {
    /// The environment the result is walked in: under every binder.
    #[must_use]
    pub fn inside(&self) -> Environment {
        self.binders.inside(self.binders.count)
    }

    /// The last binder bound, with its number: in scope for the result.
    #[must_use]
    pub fn bound(&self) -> Option<(usize, Value<R::Unknown>)> {
        self.binders.bound
    }

    /// The result, walked under every binder: a type. The answer is the
    /// function type typed, its kind, and the level of the sort of each
    /// binder.
    ///
    /// # Errors
    ///
    /// `Misplaced`, `NotAType`, and the unknown a class waits on.
    pub fn answer(
        self,
        check: &mut Check<'s, R>,
        result: Typed<R::Unknown>,
    ) -> Rule<'s, FunctionTyped<R::Unknown>, R> {
        let Binders {
            node,
            environment,
            typed,
            defaults,
            levels,
            written,
            of,
            ..
        } = *self.binders;
        let taken = check.take(&result);
        check.leave();
        check.body_awaited_again(of.held);
        check.run.writing().stand_in(node, environment);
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
        let written_kind = <R::Writing as Writing>::kind(kind);
        let typed = check.typed(node, Value::Sort(None, level), None, |builder| {
            builder.function_type(written_kind, &written_binders(&written), result)
        });
        Ok((typed, kind, levels))
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The telescope of `count` binders, its first step: the position of
    /// a type is entered, and the writer stands in each binder's
    /// environment as the binder is asked.
    fn binders<E: Closing<'s, R>>(
        &mut self,
        node: Over<'s, R>,
        count: usize,
        (ghost, keys): (bool, bool),
        of: E,
    ) -> Rule<'s, BindersStep<'s, R, E>, R> {
        let environment = self.run.writing().environment(node);
        let frame = self.state.region.frame(environment, count);
        let start = self.state.region.frames[frame.0].start;
        let binders = Box::new(Binders {
            node,
            environment,
            frame,
            start,
            count,
            position: 0,
            ghost,
            keys,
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
    ///
    /// # Errors
    ///
    /// What the class of the first binder refuses.
    pub fn function_type(
        &mut self,
        node: Over<'s, R>,
        count: usize,
        stated: Option<Kind>,
        builds: Option<usize>,
    ) -> Rule<'s, FunctionTypeStep<'s, R>, R> {
        self.enter_type();
        let ghost = stated == Some(Kind::Erased);
        let of_signature = self.signature_of_caller();
        // A function written inside the declared type is not the body.
        let held = of_signature && self.hold_body();
        let of = OfFunctionType {
            stated,
            builds,
            of_signature,
            held,
        };
        self.binders(node, count, (ghost, builds.is_none()), of)
    }

    /// The rule of a tuple type: each field's type is a type, under
    /// variables for the fields before it. Its first step.
    ///
    /// # Errors
    ///
    /// What the class of the first field refuses.
    pub fn tuple_type(
        &mut self,
        node: Over<'s, R>,
        count: usize,
    ) -> Rule<'s, TupleTypeStep<'s, R>, R> {
        self.enter_type();
        self.binders(node, count, (false, false), OfTupleType)
    }
}
