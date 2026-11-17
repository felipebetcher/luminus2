//! The door of a rule: what a rule of a construct is handed in place of
//! the engine. A rule reaches the engine through these operations and no
//! other, since the engine inside is private to this module: it cannot
//! read or write a field of the check, nor call a rule of another
//! construct that is not asked here. So the operations a construct needs
//! are counted by what its file calls, and a meeting written outside the
//! table does not compile.
//!
//! A driver, which walks the parts a rule asks for, is handed the check
//! itself: it is whoever runs the rules, not a rule.

#![allow(clippy::too_many_arguments, clippy::type_complexity)]

use luminus_terms::*;

use crate::rules::check::Check;
use crate::rules::convert::*;
use crate::rules::count::*;
use crate::rules::equality::*;
use crate::rules::level::*;
use crate::rules::run::*;
use crate::rules::typed::*;
use crate::rules::typing::*;
use crate::rules::value::*;
// One name of two modules, as the signatures here mean it.
use crate::rules::holds::Holding;
use crate::rules::typed::Over;

type Answer<T> = Result<T, Wrong>;
type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// The engine as a rule of a construct sees it.
pub struct Door<'a, 's, R: Run<'s>> {
    check: &'a mut Check<'s, R>,
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// The door of a rule of a construct.
    pub fn door(&mut self) -> Door<'_, 's, R> {
        Door { check: self }
    }
}

impl<'s, R: Run<'s>> Door<'_, 's, R> {
    /// The environment a node stands in.
    pub(crate) fn environment_of(&mut self, node: Over<'s, R>) -> Environment {
        self.check.run.writing().environment(node)
    }

    /// Says the node stands in an environment again.
    pub(crate) fn stands_in(&mut self, node: Over<'s, R>, environment: Environment) {
        self.check.run.writing().stand_in(node, environment);
    }

    /// The form of a finished term.
    pub(crate) fn form(&self, term: Term) -> Form<'_, R::Unknown> {
        self.check.run.root().form(term)
    }

    /// The `max` of found levels.
    pub(crate) fn highest(&mut self, levels: &[Found]) -> Found {
        self.check.state.region.highest(levels)
    }

    /// A field of a value.
    pub(crate) fn project(
        &mut self,
        whole: Value<R::Unknown>,
        field: u32,
    ) -> Result<Value<R::Unknown>, Wrong> {
        self.check.state.project(&self.check.run, whole, field)
    }

    /// The fields of a tuple value.
    pub(crate) fn tuple_fields(&self, tuple: Tuple) -> Arguments {
        self.check.state.region.tuples[tuple.0].fields
    }

    /// `Check::enter_type` (`rules/count.rs`).
    pub(crate) fn enter_type(&mut self) {
        self.check.enter_type()
    }

    /// `Check::binders` (`rules/typing.rs`).
    pub(crate) fn binders<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        environment: Environment,
        count: usize,
        (ghost, keys): (bool, bool),
        binder: &mut impl FnMut(
            &mut Check<'s, R>,
            usize,
            Environment,
        ) -> Result<BinderPart<R::Unknown>, E>,
        default: &mut impl FnMut(
            &mut Check<'s, R>,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<DefaultPart<R::Unknown>, E>,
        bound: &mut impl FnMut(&mut Check<'s, R>, usize, Value<R::Unknown>),
        typed: &mut Vec<(Option<Class>, Value<R::Unknown>)>,
        defaults: &mut Vec<Defaulted<R::Unknown>>,
        levels: &mut Vec<Found>,
        written: &mut Vec<(Option<Variable>, Binder)>,
    ) -> Result<Environment, E> {
        self.check.binders(
            node,
            environment,
            count,
            (ghost, keys),
            binder,
            default,
            bound,
            typed,
            defaults,
            levels,
            written,
        )
    }

    /// `Check::leave` (`rules/count.rs`).
    pub(crate) fn leave(&mut self) {
        self.check.leave()
    }

    /// `Check::typed` (`rules/typed.rs`).
    pub(crate) fn typed(
        &mut self,
        node: Over<'s, R>,
        type_: Value<R::Unknown>,
        holding: Option<Box<Holding>>,
        make: impl FnOnce(&mut TermBuilder) -> Term,
    ) -> Typed<R::Unknown> {
        self.check.typed(node, type_, holding, make)
    }

    /// `Check::weak_head` (`rules/typing.rs`).
    pub(crate) fn weak_head(
        &mut self,
        value: Value<R::Unknown>,
    ) -> Result<Value<R::Unknown>, Wrong> {
        self.check.weak_head(value)
    }

    /// `Check::telescope_of` (`rules/typing.rs`).
    pub(crate) fn telescope_of(&mut self, closure: Closure) -> Result<Telescope, Wrong> {
        self.check.telescope_of(closure)
    }

    /// `Check::equality` (`rules/equality.rs`).
    pub(crate) fn equality(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Answer<Option<Equality<R::Unknown>>> {
        self.check.equality(type_)
    }

    /// `Check::record` (`rules/typing.rs`).
    pub(crate) fn record(&mut self, type_: Value<R::Unknown>) -> Result<Option<Record>, Wrong> {
        self.check.record(type_)
    }

    /// `Check::refuse` (`rules/typing.rs`).
    pub(crate) fn refuse(&self, value: Value<R::Unknown>, wrong: Wrong) -> Refusal<R::Unknown> {
        self.check.refuse(value, wrong)
    }

    /// `Check::fill` (`rules/typing.rs`).
    pub(crate) fn fill<E: From<Refusal<R::Unknown>>, A: Into<Argument<R::Unknown>>>(
        &mut self,
        telescope: &mut Telescope,
        (erased, builds): (bool, Option<Builds>),
        to: Given,
        argument: &mut (impl FnMut(&mut Check<'s, R>, Parameter<R::Unknown>) -> Result<A, E> + Send),
        given: &mut impl FnMut(
            &mut Check<'s, R>,
            usize,
            Option<Class>,
            Value<R::Unknown>,
            Value<R::Unknown>,
        ) -> Rule<'s, (), R>,
    ) -> Result<Filled<R::Unknown>, E> {
        self.check
            .fill(telescope, (erased, builds), to, argument, given)
    }

    /// `Check::built_holds` (`rules/holds.rs`).
    pub(crate) fn built_holds(
        fields: impl IntoIterator<Item = (u32, Option<Box<Holding>>)>,
    ) -> Option<Box<Holding>> {
        Check::<'s, R>::built_holds(fields)
    }

    /// `Check::here` (`rules/typed.rs`).
    pub(crate) fn here(&mut self, typed: &Typed<R::Unknown>) -> Term {
        self.check.here(typed)
    }

    /// `Check::take_passing` (`rules/typed.rs`).
    pub(crate) fn take_passing(
        &mut self,
        part: &Typed<R::Unknown>,
    ) -> Result<Option<Box<Holding>>, Wrong> {
        self.check.take_passing(part)
    }

    /// `Check::value` (`rules/typed.rs`).
    pub(crate) fn value(&mut self, typed: &Typed<R::Unknown>) -> Result<Value<R::Unknown>, Wrong> {
        self.check.value(typed)
    }

    /// `Check::is_proposition` (`rules/equality.rs`).
    pub(crate) fn is_proposition(&mut self, type_: Value<R::Unknown>) -> Answer<bool> {
        self.check.is_proposition(type_)
    }

    /// `Check::names_its_value` (`rules/count.rs`).
    pub(crate) fn names_its_value(&self, subject: &Subject) -> Result<(), Wrong> {
        self.check.names_its_value(subject)
    }

    /// `Check::take_subject` (`rules/count.rs`).
    pub(crate) fn take_subject(
        &mut self,
        subject: &Subject,
        kind: SubjectKind<R::Unknown>,
    ) -> Option<u32> {
        self.check.take_subject(subject, kind)
    }

    /// `Check::field_holds` (`rules/holds.rs`).
    pub(crate) fn field_holds(
        &mut self,
        holding: Option<Box<Holding>>,
        field: u32,
    ) -> Result<Option<Box<Holding>>, Wrong> {
        self.check.field_holds(holding, field)
    }

    /// `Check::record_by_constructor` (`rules/typing.rs`).
    pub(crate) fn record_by_constructor(
        &mut self,
        type_: Value<R::Unknown>,
        value: Option<Value<R::Unknown>>,
    ) -> Rule<'s, Option<(Record, u32)>, R> {
        self.check.record_by_constructor(type_, value)
    }

    /// `Check::give` (`rules/typing.rs`).
    pub(crate) fn give(
        &mut self,
        telescope: &mut Telescope,
        value: Value<R::Unknown>,
    ) -> Result<(), Wrong> {
        self.check.give(telescope, value)
    }

    /// `Check::next_binder` (`rules/typing.rs`).
    pub(crate) fn next_binder(&self, telescope: &Telescope) -> Result<Binder, Wrong> {
        self.check.next_binder(telescope)
    }

    /// `Check::parameter` (`rules/typing.rs`).
    pub(crate) fn parameter(&mut self, telescope: &Telescope) -> Result<Value<R::Unknown>, Wrong> {
        self.check.parameter(telescope)
    }

    /// `Check::read_node` (`rules/typed.rs`).
    pub(crate) fn read_node(term: Term, environment: Environment) -> Over<'s, R> {
        Check::<'s, R>::read_node(term, environment)
    }

    /// `Check::subject` (`rules/count.rs`).
    pub(crate) fn subject(&mut self) -> Subject {
        self.check.subject()
    }

    /// `Check::infer` (`rules/typing.rs`).
    pub(crate) fn infer(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        self.check.infer(term, environment)
    }

    /// `Check::expected` (`rules/typed.rs`).
    pub(crate) fn expected(&self, type_: Value<R::Unknown>) -> Expected<R::Unknown> {
        self.check.expected(type_)
    }

    /// `Check::compare_binders` (`rules/convert.rs`).
    pub(crate) fn compare_binders(
        &mut self,
        left: Closure,
        right: Closure,
        mode: Mode,
        fit: bool,
    ) -> Answer<Conversion<R::Unknown>> {
        self.check.compare_binders(left, right, mode, fit)
    }

    /// `Check::compare_calls` (`rules/convert.rs`).
    pub(crate) fn compare_calls(
        &mut self,
        left: Arguments,
        right: Arguments,
        mode: Mode,
        skipped: Option<u32>,
    ) -> Answer<Next<R::Unknown>> {
        self.check.compare_calls(left, right, mode, skipped)
    }

    /// `Check::cast_fields` (`rules/cast.rs`).
    pub(crate) fn cast_fields(
        &mut self,
        from: Closure,
        to: Closure,
        value: Value<R::Unknown>,
    ) -> Answer<Option<Value<R::Unknown>>> {
        self.check.cast_fields(from, to, value)
    }
}
