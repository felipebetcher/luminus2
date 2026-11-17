//! The door of a rule: what a rule of a construct is handed in place of
//! the engine. A rule reaches the engine through these operations and no
//! other, since the engine inside is private to this module: it cannot
//! read or write a field of the check, nor call a rule of another
//! construct that is not asked here. So the operations a construct needs
//! are counted by what its file calls, and a meeting written outside the
//! table does not compile.
//!
//! A driver, which walks the parts a rule asks for, holds the engine
//! and gives each part as a function of the engine. The entries at the
//! end of this module hand the rule each part as a function of the
//! door, so a rule is never given the engine. `engine` is the one way
//! from a door to the engine, for the rules of a construct not written
//! against the door: `tests/structure.rs` lists who takes it.

#![allow(clippy::too_many_arguments, clippy::type_complexity)]

use luminus_terms::*;

use crate::rules::action::*;
use crate::rules::check::Check;
use crate::rules::convert::*;
use crate::rules::count::*;
use crate::rules::equality::*;
use crate::rules::level::*;
use crate::rules::run::*;
use crate::rules::termination::Instances;
use crate::rules::typed::*;
use crate::rules::typing::*;
use crate::rules::value::*;
// One name of two modules, as the signatures here mean it.
use crate::rules::class::Held;
use crate::rules::holds::Holding;
use crate::rules::typed::Over;
use crate::rules::typing::Binds;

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

    /// The engine behind the door, for a rule of a construct that is not
    /// written against the door. It is the one way from a door to the
    /// engine, and `tests/structure.rs` counts who takes it.
    pub(crate) fn engine(&mut self) -> &mut Check<'s, R> {
        self.check
    }

    /// Whether a value, as far as it is known, is an unknown that waits
    /// to be found.
    pub(crate) fn is_unknown(&mut self, value: Value<R::Unknown>) -> Result<bool, Wrong> {
        let forced = self.check.state.force(&self.check.run, value)?;
        Ok(self.check.state.flexible(forced).is_some())
    }

    /// The type of a call of a declared function by the rule of the
    /// name the library states of it, where the table has one: a rule
    /// asks the table, and names no other construct.
    pub(crate) fn call_type_by_name(
        &mut self,
        function: Value<R::Unknown>,
        telescope: &Telescope,
    ) -> Rule<'s, Option<Value<R::Unknown>>, R> {
        let rule = match self.check.state.force(&self.check.run, function)? {
            Value::Rigid(rigid) => self
                .check
                .known_name(self.check.state.region.rigids[rigid.0].global())
                .and_then(|known| crate::rules::extension::law::<R>().call_typing(known.kind())),
            _ => None,
        };
        match rule {
            Some(rule) => rule(self, function, telescope).map(Some),
            None => Ok(None),
        }
    }

    /// Where the walk stands.
    pub(crate) fn place(&self) -> R::Place {
        self.check.count.place
    }

    /// Says which binder of the call filled next takes a frame mark.
    pub(crate) fn frame_binder_is(&mut self, binder: Option<usize>) {
        self.check.frame_binder = binder;
    }

    /// A value at its head, with what is suspended there computed.
    pub(crate) fn force(&mut self, value: Value<R::Unknown>) -> Result<Value<R::Unknown>, Wrong> {
        self.check.state.force(&self.check.run, value)
    }

    /// How a local is held.
    pub(crate) fn origin_of(&self, local: Local<R::Unknown>) -> Origin<R::Unknown> {
        self.check.state.region.locals[local.0].origin
    }

    /// How many binders are open where the run writes.
    pub(crate) fn depth_written(&mut self) -> u32 {
        self.check.run.writing().depth()
    }

    /// The term and the environment of the type a telescope is the
    /// binders of.
    pub(crate) fn closure_of(&self, telescope: &Telescope) -> ClosureNode {
        self.check.state.region.closures[telescope.closure().0]
    }

    /// A frame of `count` values to give, inside an environment.
    pub(crate) fn frame(&mut self, parent: Environment, count: usize) -> Frame {
        self.check.state.region.frame(parent, count)
    }

    /// Where the values of a frame start.
    pub(crate) fn frame_start(&self, frame: Frame) -> u32 {
        self.check.state.region.frames[frame.0].start
    }

    /// A new variable of a type.
    pub(crate) fn local(&mut self, type_: Value<R::Unknown>) -> Value<R::Unknown> {
        self.check.state.region.local(type_)
    }

    /// Binds a name where the run writes.
    pub(crate) fn bind_written(&mut self, node: Over<'s, R>) -> Option<Variable> {
        self.check.run.writing().bind(node)
    }

    /// Gives the value of a slot of a frame.
    pub(crate) fn give_slot(&mut self, index: u32, value: Value<R::Unknown>) {
        self.check.state.region.give(index, value);
    }

    /// Says a binder is one the type of its function calls through.
    pub(crate) fn calls_through(&mut self, local: Local<R::Unknown>) {
        self.check.state.region.called_through(local);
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
            &mut Door<'_, 's, R>,
            usize,
            Environment,
        ) -> Result<BinderPart<R::Unknown>, E>,
        default: &mut impl FnMut(
            &mut Door<'_, 's, R>,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<DefaultPart<R::Unknown>, E>,
        bound: &mut impl FnMut(&mut Door<'_, 's, R>, usize, Value<R::Unknown>),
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
            &mut |check: &mut Check<'s, R>, position, inside| {
                binder(&mut check.door(), position, inside)
            },
            &mut |check: &mut Check<'s, R>, position, inside, asked| {
                default(&mut check.door(), position, inside, asked)
            },
            &mut |check: &mut Check<'s, R>, position, local| {
                bound(&mut check.door(), position, local);
            },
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
        argument: &mut (impl FnMut(&mut Door<'_, 's, R>, Parameter<R::Unknown>) -> Result<A, E> + Send),
        given: &mut impl FnMut(
            &mut Door<'_, 's, R>,
            usize,
            Option<Class>,
            Value<R::Unknown>,
            Value<R::Unknown>,
        ) -> Rule<'s, (), R>,
    ) -> Result<Filled<R::Unknown>, E> {
        self.check.fill(
            telescope,
            (erased, builds),
            to,
            &mut |check: &mut Check<'s, R>, parameter| argument(&mut check.door(), parameter),
            &mut |check: &mut Check<'s, R>, position, class, type_, value| {
                given(&mut check.door(), position, class, type_, value)
            },
        )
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

    /// `Check::at_value_of_definition` (`rules/count.rs`).
    pub(crate) fn at_value_of_definition(&self) -> bool {
        self.check.at_value_of_definition()
    }

    /// `Check::body_awaited_again` (`rules/termination.rs`).
    pub(crate) fn body_awaited_again(&mut self, held: bool) {
        self.check.body_awaited_again(held)
    }

    /// `Check::bound` (`rules/count.rs`).
    pub(crate) fn bound(
        &mut self,
        local: Value<R::Unknown>,
        mark: Option<Class>,
        inside: Option<u32>,
        field: u32,
    ) {
        self.check.bound(local, mark, inside, field)
    }

    /// `Check::bound_constant` (`rules/count.rs`).
    pub(crate) fn bound_constant(&mut self, local: Value<R::Unknown>) {
        self.check.bound_constant(local)
    }

    /// `Check::call_holds` (`rules/holds.rs`).
    pub(crate) fn call_holds(
        &mut self,
        holding: Option<Box<Holding>>,
    ) -> Result<Option<Box<Holding>>, Wrong> {
        self.check.call_holds(holding)
    }

    /// `Check::call_that_builds` (`rules/typing.rs`).
    pub(crate) fn call_that_builds<E: From<Refusal<R::Unknown>>, A: Into<Argument<R::Unknown>>>(
        &mut self,
        telescope: Telescope,
        builds: Builds,
        mut argument: impl FnMut(&mut Door<'_, 's, R>, Parameter<R::Unknown>) -> Result<A, E> + Send,
    ) -> Result<Called<R::Unknown>, E> {
        self.check
            .call_that_builds(telescope, builds, |check: &mut Check<'s, R>, parameter| {
                argument(&mut check.door(), parameter)
            })
    }

    /// `Check::called` (`rules/count.rs`).
    pub(crate) fn called(
        &mut self,
        place: R::Place,
        kind: Kind,
        verdict: Verdict,
        members: &[Leaned<R::Unknown>],
        (runs_action, runs): (bool, bool),
        instruction: Option<Instructed<R::Unknown>>,
    ) {
        self.check.called(
            place,
            kind,
            verdict,
            members,
            (runs_action, runs),
            instruction,
        )
    }

    /// `Check::called_in_cycle` (`rules/termination.rs`).
    pub(crate) fn called_in_cycle(
        &mut self,
        mention: usize,
        arguments: Arguments,
        instances: Instances<R::Unknown>,
    ) -> Result<(), Wrong> {
        self.check.called_in_cycle(mention, arguments, instances)
    }

    /// `Check::called_through` (`rules/action.rs`).
    pub(crate) fn called_through(&mut self, closure: Closure) -> Result<Vec<u32>, Wrong> {
        self.check.called_through(closure)
    }

    /// `Check::called_through_may_not_end` (`rules/count.rs`).
    pub(crate) fn called_through_may_not_end(&mut self) {
        self.check.called_through_may_not_end()
    }

    /// `Check::callee` (`rules/typing.rs`).
    pub(crate) fn callee(
        &mut self,
        function: Value<R::Unknown>,
        function_type: Value<R::Unknown>,
        subject: &Subject,
        count: usize,
    ) -> Rule<'s, (Telescope, Option<usize>, Option<Builds>), R> {
        self.check.callee(function, function_type, subject, count)
    }

    /// `Check::callee_verdict` (`rules/action.rs`).
    pub(crate) fn callee_verdict(
        &mut self,
        function: Value<R::Unknown>,
        function_type: Value<R::Unknown>,
        kind: Kind,
        members: &mut Vec<Leaned<R::Unknown>>,
    ) -> Rule<'s, (Verdict, bool), R> {
        self.check
            .callee_verdict(function, function_type, kind, members)
    }

    /// `Check::chooses_at_compile_time` (`rules/constant.rs`).
    pub(crate) fn chooses_at_compile_time(
        &mut self,
        closure: crate::rules::value::Closure,
    ) -> Rule<'s, bool, R> {
        self.check.chooses_at_compile_time(closure)
    }

    /// `Check::chosen_at_compile_time` (`rules/constant.rs`).
    pub(crate) fn chosen_at_compile_time(
        &mut self,
        type_: Value<R::Unknown>,
    ) -> Result<bool, Wrong> {
        self.check.chosen_at_compile_time(type_)
    }

    /// `Check::compiled_here` (`rules/count.rs`).
    pub(crate) fn compiled_here(&self) -> bool {
        self.check.compiled_here()
    }

    /// `Check::copy_called` (`rules/count.rs`).
    pub(crate) fn copy_called(
        &mut self,
        function: Value<R::Unknown>,
        arguments: crate::rules::value::Arguments,
    ) {
        self.check.copy_called(function, arguments)
    }

    /// `Check::enter_erased` (`rules/count.rs`).
    pub(crate) fn enter_erased(&mut self) {
        self.check.enter_erased()
    }

    /// `Check::enter_result` (`rules/count.rs`).
    pub(crate) fn enter_result(&mut self, type_: Value<R::Unknown>) {
        self.check.enter_result(type_)
    }

    /// `Check::function_begins` (`rules/count.rs`).
    pub(crate) fn function_begins(
        &mut self,
        kind: Kinded<R::Unknown>,
        framed: Framed,
    ) -> FunctionMark {
        self.check.function_begins(kind, framed)
    }

    /// `Check::function_ends` (`rules/count.rs`).
    pub(crate) fn function_ends(&mut self, kind: Kinded<R::Unknown>, begun: FunctionMark) -> Ran {
        self.check.function_ends(kind, begun)
    }

    /// `Check::function_of_caller` (`rules/termination.rs`).
    pub(crate) fn function_of_caller(&mut self) -> Option<bool> {
        self.check.function_of_caller()
    }

    /// `Check::function_ran` (`rules/action.rs`).
    pub(crate) fn function_ran(&mut self, function: Term, ran: Ran) {
        self.check.function_ran(function, ran)
    }

    /// `Check::given` (`rules/typing.rs`).
    pub(crate) fn given(&self, telescope: &Telescope) -> Arguments {
        self.check.given(telescope)
    }

    /// `Check::held_in_hand` (`rules/typing.rs`).
    pub(crate) fn held_in_hand(
        &mut self,
        function: Value<R::Unknown>,
        telescope: &Telescope,
    ) -> Result<(), Wrong> {
        self.check.held_in_hand(function, telescope)
    }

    /// `Check::hold_body` (`rules/termination.rs`).
    pub(crate) fn hold_body(&mut self) -> bool {
        self.check.hold_body()
    }

    /// `Check::hold_here` (`rules/count.rs`).
    pub(crate) fn hold_here(&mut self, mark: u32) {
        self.check.hold_here(mark)
    }

    /// `Check::instance_arguments` (`rules/typing.rs`).
    pub(crate) fn instance_arguments(
        &mut self,
        function_type: Value<R::Unknown>,
        arguments: crate::rules::value::Arguments,
    ) -> Result<crate::rules::termination::Instances<R::Unknown>, Wrong> {
        self.check.instance_arguments(function_type, arguments)
    }

    /// `Check::instruction` (`rules/known.rs`).
    pub(crate) fn instruction(
        &mut self,
        function: Value<R::Unknown>,
        telescope: &crate::rules::typing::Telescope,
    ) -> Result<Option<crate::rules::count::Instructed<R::Unknown>>, Wrong> {
        self.check.instruction(function, telescope)
    }

    /// `Check::is_sort` (`rules/typing.rs`).
    pub(crate) fn is_sort(&mut self, type_: Value<R::Unknown>) -> Rule<'s, Found, R> {
        self.check.is_sort(type_)
    }

    /// `Check::join_called` (`rules/termination.rs`).
    pub(crate) fn join_called(
        &mut self,
        function: Value<R::Unknown>,
        arguments: Arguments,
    ) -> Result<(), Wrong> {
        self.check.join_called(function, arguments)
    }

    /// `Check::join_point_called` (`rules/count.rs`).
    pub(crate) fn join_point_called(&mut self, local: Local<R::Unknown>) {
        self.check.join_point_called(local)
    }

    /// `Check::jumps_to` (`rules/termination.rs`).
    pub(crate) fn jumps_to(&self, function: Value<R::Unknown>) -> bool {
        self.check.jumps_to(function)
    }

    /// `Check::keys` (`rules/constant.rs`).
    pub(crate) fn keys(
        &self,
        telescope: &crate::rules::typing::Telescope,
    ) -> Result<Vec<u32>, Wrong> {
        self.check.keys(telescope)
    }

    /// `Check::kind_of` (`rules/count.rs`).
    pub(crate) fn kind_of(
        &mut self,
        binders: Vec<(Option<Class>, Value<R::Unknown>)>,
        result: Value<R::Unknown>,
    ) -> Rule<'s, Kinded<R::Unknown>, R> {
        self.check.kind_of(binders, result)
    }

    /// `Check::kind_read` (`rules/count.rs`).
    pub(crate) fn kind_read(&mut self, closure: ClosureNode) -> Rule<'s, Kind, R> {
        self.check.kind_read(closure)
    }

    /// `Check::kind_value` (`rules/count.rs`).
    pub(crate) fn kind_value(&mut self, kind: Kinded<R::Unknown>) -> Rule<'s, Kind, R> {
        self.check.kind_value(kind)
    }

    /// `Check::lambda_result` (`rules/count.rs`).
    pub(crate) fn lambda_result(&mut self, result: Value<R::Unknown>) {
        self.check.lambda_result(result)
    }

    /// `Check::mark_binder` (`rules/typing.rs`).
    pub(crate) fn mark_binder(
        &mut self,
        function: Value<R::Unknown>,
        telescope: &Telescope,
    ) -> Result<Option<usize>, Wrong> {
        self.check.mark_binder(function, telescope)
    }

    /// `Check::oblige` (`rules/count.rs`).
    pub(crate) fn oblige(&mut self, obligation: Obligation<R::Unknown>) -> Result<(), Wrong> {
        self.check.oblige(obligation)
    }

    /// `Check::parameter_of_caller` (`rules/termination.rs`).
    pub(crate) fn parameter_of_caller(&mut self, local: Value<R::Unknown>) {
        self.check.parameter_of_caller(local)
    }

    /// `Check::part_at` (`rules/typing.rs`).
    pub(crate) fn part_at<E: From<Refusal<R::Unknown>>>(
        &mut self,
        part: &Typed<R::Unknown>,
        expected: Expected<R::Unknown>,
    ) -> Result<(), E> {
        self.check.part_at(part, expected)
    }

    /// `Check::positions_entered` (`rules/count.rs`).
    pub(crate) fn positions_entered(&self) -> u32 {
        self.check.positions_entered()
    }

    /// `Check::result` (`rules/typing.rs`).
    pub(crate) fn result(&mut self, telescope: &Telescope) -> Result<Value<R::Unknown>, Wrong> {
        self.check.result(telescope)
    }

    /// `Check::signature_of_caller` (`rules/termination.rs`).
    pub(crate) fn signature_of_caller(&mut self) -> bool {
        self.check.signature_of_caller()
    }

    /// `Check::telescope_kind` (`rules/count.rs`).
    pub(crate) fn telescope_kind(&mut self, telescope: &Telescope) -> Rule<'s, Kind, R> {
        self.check.telescope_kind(telescope)
    }

    /// `Check::telescope_or` (`rules/typing.rs`).
    pub(crate) fn telescope_or(
        &mut self,
        type_: Value<R::Unknown>,
        wrong: Wrong,
    ) -> Rule<'s, Telescope, R> {
        self.check.telescope_or(type_, wrong)
    }

    /// `Check::value_ends_path` (`rules/count.rs`).
    pub(crate) fn value_ends_path(&mut self, type_: Value<R::Unknown>) {
        self.check.value_ends_path(type_)
    }

    /// `Check::take` (`rules/typed.rs`).
    pub(crate) fn take(&mut self, part: &Typed<R::Unknown>) -> Result<(), Wrong> {
        self.check.take(part)
    }

    /// `Check::binder` (`rules/typing.rs`).
    pub(crate) fn binder(
        &mut self,
        binder: Binder,
        inside: Environment,
    ) -> Rule<'s, BinderPart<R::Unknown>, R> {
        self.check.binder(binder, inside)
    }

    /// `Check::default` (`rules/typing.rs`).
    pub(crate) fn default(
        &mut self,
        binder: Binder,
        inside: Environment,
        asked: Expected<R::Unknown>,
    ) -> Rule<'s, DefaultPart<R::Unknown>, R> {
        self.check.default(binder, inside, asked)
    }

    /// `Check::check` (`rules/typing.rs`).
    pub(crate) fn check(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        self.check.check(term, environment, expected)
    }

    /// `Check::fits` (`rules/typing.rs`).
    pub(crate) fn fits(
        &mut self,
        found: Value<R::Unknown>,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, (), R> {
        self.check.fits(found, expected)
    }

    /// `Check::marks_one` (`rules/class.rs`).
    pub(crate) fn marks_one(
        &mut self,
        left: Option<Class>,
        right: Option<Class>,
        type_: Value<R::Unknown>,
    ) -> Result<Conversion<R::Unknown>, Wrong> {
        self.check.marks_one(left, right, type_)
    }

    /// `Check::held` (`rules/class.rs`).
    pub(crate) fn held(
        &mut self,
        mark: Option<Class>,
        type_: Value<R::Unknown>,
        inside: Held,
    ) -> Rule<'s, Held, R> {
        self.check.held(mark, type_, inside)
    }

    /// `Check::holds_code` (`rules/action.rs`).
    pub(crate) fn holds_code(&mut self, type_: Value<R::Unknown>) -> Rule<'s, bool, R> {
        self.check.holds_code(type_)
    }

    /// `Check::known` (`rules/action.rs`).
    pub(crate) fn known(
        &mut self,
        value: Value<R::Unknown>,
        members: &mut Vec<Leaned<R::Unknown>>,
    ) -> Rule<'s, Verdict, R> {
        self.check.known(value, members)
    }

    /// `Check::lean_here` (`rules/count.rs`).
    pub(crate) fn lean_here(&mut self, leaned: Leaned<R::Unknown>) {
        self.check.lean_here(leaned)
    }

    /// `Check::called_through_not_known` (`rules/count.rs`).
    pub(crate) fn called_through_not_known(&mut self) {
        self.check.called_through_not_known()
    }

    /// `Check::stated` (`rules/typed.rs`).
    pub(crate) fn stated(
        &mut self,
        node: Over<'s, R>,
        value: Value<R::Unknown>,
        type_: Value<R::Unknown>,
        slot: impl FnOnce(Form<'_, R::Unknown>) -> Option<Term>,
    ) -> Result<Term, Refusal<R::Unknown>> {
        self.check.stated(node, value, type_, slot)
    }

    /// `Check::same_projected` (`rules/convert.rs`).
    pub(crate) fn same_projected(
        &mut self,
        left: NeutralNode<R::Unknown>,
        right: NeutralNode<R::Unknown>,
        _mode: Mode,
    ) -> Answer<Conversion<R::Unknown>> {
        self.check.same_projected(left, right, _mode)
    }

    /// `Check::same_applied` (`rules/convert.rs`).
    pub(crate) fn same_applied(
        &mut self,
        left: NeutralNode<R::Unknown>,
        right: NeutralNode<R::Unknown>,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown>> {
        self.check.same_applied(left, right, mode)
    }

    /// `Check::decide_rows` (`rules/convert.rs`).
    pub(crate) fn decide_rows(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
        mode: Mode,
    ) -> Answer<Next<R::Unknown>> {
        self.check.decide_rows(left, right, mode)
    }

    /// `Check::compare_functions` (`rules/convert.rs`).
    pub(crate) fn compare_functions(
        &mut self,
        left: Closure,
        right: Closure,
        mode: Mode,
    ) -> Answer<Conversion<R::Unknown>> {
        self.check.compare_functions(left, right, mode)
    }
}

/// What whoever drives the rules calls. A driver holds the engine and
/// gives the parts of a construct as functions of the engine; the rule
/// of the construct is handed each as a function of the door, so no
/// rule is ever given the engine.
impl<'s, R: Run<'s>> Check<'s, R> {
    /// The rule of a tuple type (`Door::tuple_type`).
    ///
    /// # Errors
    ///
    /// `NotAType`, the unknown a type waits on, and what `binder` refuses.
    pub fn tuple_type<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        count: usize,
        mut binder: impl FnMut(&mut Self, usize, Environment) -> Result<BinderPart<R::Unknown>, E>
        + Send,
        mut default: impl FnMut(
            &mut Self,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<DefaultPart<R::Unknown>, E>,
        mut bound: impl FnMut(&mut Self, usize, Value<R::Unknown>),
    ) -> Result<Typed<R::Unknown>, E> {
        self.door().tuple_type(
            node,
            count,
            |door, position, inside| binder(door.check, position, inside),
            |door, position, inside, asked| default(door.check, position, inside, asked),
            |door, position, local| bound(door.check, position, local),
        )
    }

    /// The rule of a tuple (`Door::tuple`).
    ///
    /// # Errors
    ///
    /// `TupleUnexpected`, `FieldCount`, the unknown the type waits on, and
    /// what `field` refuses.
    pub fn tuple<E: From<Refusal<R::Unknown>>, A: Into<Argument<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        count: usize,
        mut field: impl FnMut(&mut Self, Parameter<R::Unknown>) -> Result<A, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.door().tuple(node, expected, count, |door, parameter| {
            field(door.check, parameter)
        })
    }

    /// The rule of a projection (`Door::projection`).
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, and the unknown the type waits on.
    pub fn projection(
        &mut self,
        node: Over<'s, R>,
        value: Typed<R::Unknown>,
        subject: &Subject,
        field: u32,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        self.door().projection(node, value, subject, field)
    }

    /// The mark and the type of a field of a value (`Door::field_type`).
    ///
    /// # Errors
    ///
    /// `NotARecord`, `FieldCount`, and the unknown the type waits on.
    pub fn field_type(
        &mut self,
        value_type: Value<R::Unknown>,
        whole: Value<R::Unknown>,
        field: u32,
    ) -> Rule<'s, (Option<Class>, Value<R::Unknown>), R> {
        self.door().field_type(value_type, whole, field)
    }
}

/// What whoever drives the rules calls. A driver holds the engine and
/// gives the parts of a construct as functions of the engine; the rule
/// of the construct is handed each as a function of the door, so no
/// rule is ever given the engine.
impl<'s, R: Run<'s>> Check<'s, R> {
    /// `Door::call`.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        clippy::missing_errors_doc
    )]
    pub fn call<E: From<Refusal<R::Unknown>>, A: Into<Argument<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        function: Typed<R::Unknown>,
        subject: &Subject,
        count: usize,
        mut argument: impl FnMut(&mut Check<'s, R>, Parameter<R::Unknown>) -> Result<A, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.door()
            .call(node, function, subject, count, |door, parameter| {
                argument(door.check, parameter)
            })
    }

    /// `Door::call_result`.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        clippy::missing_errors_doc
    )]
    pub(crate) fn call_result(
        &mut self,
        function: Value<R::Unknown>,
        telescope: &Telescope,
    ) -> Rule<'s, Value<R::Unknown>, R> {
        self.door().call_result(function, telescope)
    }

    /// `Door::function_type`.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        clippy::missing_errors_doc
    )]
    pub fn function_type<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        count: usize,
        stated: Option<Kind>,
        builds: Option<usize>,
        mut binder: impl FnMut(
            &mut Check<'s, R>,
            usize,
            Environment,
        ) -> Result<BinderPart<R::Unknown>, E>
        + Send,
        mut default: impl FnMut(
            &mut Check<'s, R>,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<DefaultPart<R::Unknown>, E>,
        mut bound: impl FnMut(&mut Check<'s, R>, usize, Value<R::Unknown>),
        result: impl FnOnce(&mut Check<'s, R>, Environment) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<(Typed<R::Unknown>, Kinded<R::Unknown>), E> {
        self.door().function_type(
            node,
            count,
            stated,
            builds,
            |door, position, inside| binder(door.check, position, inside),
            |door, position, inside, asked| default(door.check, position, inside, asked),
            |door, position, local| bound(door.check, position, local),
            |door, inside| result(door.check, inside),
        )
    }

    /// `Door::function`.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        clippy::missing_errors_doc
    )]
    pub fn function<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        stated: Option<Kind>,
        count: usize,
        mut binder: impl FnMut(
            &mut Check<'s, R>,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<Binds<R::Unknown>, E>,
        mut entered: impl FnMut(&mut Check<'s, R>, usize, Value<R::Unknown>, Option<Class>),
        body: impl FnOnce(
            &mut Check<'s, R>,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<Typed<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.door().function(
            node,
            expected,
            stated,
            count,
            |door, position, inside, asked| binder(door.check, position, inside, asked),
            |door, position, local, class| entered(door.check, position, local, class),
            |door, inside, asked| body(door.check, inside, asked),
        )
    }

    /// `Door::function_of`.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        clippy::missing_errors_doc
    )]
    pub fn function_of<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        type_: &Typed<R::Unknown>,
        count: usize,
        mut entered: impl FnMut(&mut Check<'s, R>, usize, Value<R::Unknown>, Option<Class>),
        body: impl FnOnce(
            &mut Check<'s, R>,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<Typed<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.door().function_of(
            node,
            type_,
            count,
            |door, position, local, class| entered(door.check, position, local, class),
            |door, inside, asked| body(door.check, inside, asked),
        )
    }

    /// `Door::infer_function_type_levels`.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        clippy::missing_errors_doc
    )]
    pub(crate) fn infer_function_type_levels(
        &mut self,
        term: Term,
        environment: Environment,
        builds: Option<usize>,
    ) -> Rule<'s, (Typed<R::Unknown>, Vec<Found>), R> {
        self.door()
            .infer_function_type_levels(term, environment, builds)
    }
}
