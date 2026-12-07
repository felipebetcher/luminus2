//! What the layer of the count offers the layers of the rules above it and
//! no one else: each method is the method of the same name of
//! `Counting`, which is private to this crate. `luminus_rules` does not
//! re-export this trait, so whoever drives the rules, which depends on
//! `luminus_rules` alone, cannot name it, and calls of the layer only
//! what is public on it: the rules a driver runs and the reads that
//! make nothing.
//!
//! Time and space: those of each method.

#![allow(clippy::too_many_arguments)]

use crate::action::{FunctionMark, Ran, Reason};
use crate::layer::Counting;
use crate::log::Apart;
use crate::log::Began;
use crate::log::CountResumed;
use crate::log::CountStood;
use crate::log::DefinitionBegun;
use crate::log::Entry;
use crate::log::Holds;
use crate::log::Instructed;
use crate::log::Logged;
use crate::log::LoggedSoFar;
use crate::log::Obligation;
use crate::log::Opened;
use crate::log::Owing;
use crate::log::Position;
use crate::log::Raised;
use crate::log::StuckAt;
use crate::log::Subject;
use crate::log::{Computes, Faults, Framed, Given, SubjectKind};
use crate::value::Mention;
use crate::value::RigidNode;
use crate::value::{Global, Local, Value};
use luminus_conversion::layer::ConversionLayer;
use luminus_conversion::telescope::Telescope;
use luminus_terms::Kind;
use luminus_terms::Unknown;
use luminus_terms::{Class, Kinded};
use luminus_terms::{Member, Term};
use luminus_work::entries::Leaned;
use luminus_work::entries::MadeAs;
use luminus_work::entries::Verdict;
use luminus_work::run::FaultKind;
use luminus_work::run::Rule;
use luminus_work::run::Spot;
use luminus_work::run::Wrong;

/// What a `WalkGave` offers the layers above the count and no one else:
/// the rule that settles a statement reserved for the walk spends it.
pub trait WalkGaveForRules {
    /// What the sequence of the statement holds of it (`WalkGave::held`).
    fn held(self) -> crate::log::WalkHeld;
}

impl WalkGaveForRules for crate::log::WalkGave {
    fn held(self) -> crate::log::WalkHeld {
        crate::log::WalkGave::held(self)
    }
}

/// What a `Began` offers the layers above the count and no one else.
pub trait BeganForRules {
    /// The calls that are no term typed before the part was walked
    /// (`Began::raised`).
    fn raised(&self) -> Raised;
}

impl BeganForRules for Began {
    fn raised(&self) -> Raised {
        Began::raised(self)
    }
}

/// What a subject offers the layers above the count and no one else: a
/// driver hands it to a rule whole.
pub trait SubjectForRules {
    /// Its event in the log, where something was counted where it was
    /// asked.
    fn event(&self) -> Option<u32>;
    /// The calls raised before it was asked.
    fn raised(&self) -> Raised;
    /// The attempt it was asked in (`Attempts`).
    fn attempt(&self) -> u32;
}

impl SubjectForRules for Subject {
    fn event(&self) -> Option<u32> {
        self.0
    }
    fn raised(&self) -> Raised {
        self.1
    }
    fn attempt(&self) -> u32 {
        self.2
    }
}

/// What the layer of the count offers the layers above it.
pub trait CountingForRules<'s> {
    /// The layer itself, read.
    fn counting_for_rules(&self) -> &Counting<'s>;
    /// The layer itself.
    fn counting_for_rules_mut(&mut self) -> &mut Counting<'s>;

    // action.rs
    fn acts_of(&mut self, global: Global) -> Rule<Option<bool>> {
        CountingForRules::counting_for_rules_mut(self).acts_of(global)
    }
    fn known(&mut self, value: Value, members: &mut Vec<Leaned>) -> Rule<Verdict> {
        CountingForRules::counting_for_rules_mut(self).known(value, members)
    }
    fn holds_code(&mut self, type_: Value) -> Rule<bool> {
        CountingForRules::counting_for_rules_mut(self).holds_code(type_)
    }

    // constant.rs
    fn stuck_at(&mut self, value: Value, type_: Option<Value>) -> Rule<Option<StuckAt>> {
        CountingForRules::counting_for_rules_mut(self).stuck_at(value, type_)
    }
    fn stuck_up_to_variables(
        &mut self,
        value: Value,
        type_: Option<Value>,
    ) -> Rule<Option<StuckAt>> {
        CountingForRules::counting_for_rules_mut(self).stuck_up_to_variables(value, type_)
    }

    // entries.rs
    fn made_as(&mut self, unknown: Unknown, as_: MadeAs) {
        CountingForRules::counting_for_rules_mut(self).made_as(unknown, as_)
    }
    fn leaned_decided(
        &self,
        leaned: Leaned,
        acts: impl Fn(luminus_terms::Member) -> Option<bool>,
    ) -> Option<bool> {
        CountingForRules::counting_for_rules(self).leaned_decided(leaned, acts)
    }

    // frames.rs
    fn holds_frame(&mut self, type_: Value) -> Rule<bool> {
        CountingForRules::counting_for_rules_mut(self).holds_frame(type_)
    }

    // layer.rs
    fn new(below: ConversionLayer<'s>) -> Self
    where
        Self: Sized;
    fn lean(&mut self, leaned: Leaned, spot: Spot) {
        CountingForRules::counting_for_rules_mut(self).lean(leaned, spot)
    }
    fn take_leans(&mut self) -> Vec<(Leaned, Spot)> {
        CountingForRules::counting_for_rules_mut(self).take_leans()
    }
    fn count_place(&self) -> Spot {
        CountingForRules::counting_for_rules(self).count_place()
    }
    fn logged_at<T>(&mut self, place: Spot, log: impl FnOnce(&mut Counting<'s>) -> T) -> T {
        CountingForRules::counting_for_rules_mut(self).logged_at(place, log)
    }
    fn declares(&mut self, declaring: bool) {
        CountingForRules::counting_for_rules_mut(self).declares(declaring)
    }
    fn holding_and_new(&self) -> (bool, bool) {
        CountingForRules::counting_for_rules(self).holding_and_new()
    }
    fn sequence_holds(&mut self, begins: bool) {
        CountingForRules::counting_for_rules_mut(self).sequence_holds(begins)
    }
    fn reading_back(&mut self, begins: bool) {
        CountingForRules::counting_for_rules_mut(self).reading_back(begins)
    }
    fn take_demanded(&mut self) -> Vec<crate::replay::compiled::Demanded> {
        CountingForRules::counting_for_rules_mut(self).take_demanded()
    }
    fn forget_begun(&mut self) {
        CountingForRules::counting_for_rules_mut(self).forget_begun()
    }
    fn mark_replaced(&mut self) {
        CountingForRules::counting_for_rules_mut(self).mark_replaced()
    }
    fn definition_value_begins(&mut self) -> Option<(usize, u32)> {
        CountingForRules::counting_for_rules_mut(self).definition_value_begins()
    }
    fn definition_value_ends(&mut self, around: Option<(usize, u32)>) {
        CountingForRules::counting_for_rules_mut(self).definition_value_ends(around)
    }
    fn found_definition_begins(&mut self, type_: Option<Value>) -> bool {
        CountingForRules::counting_for_rules_mut(self).found_definition_begins(type_)
    }
    fn found_definition_ends(&mut self, counted: bool) {
        CountingForRules::counting_for_rules_mut(self).found_definition_ends(counted)
    }
    fn front_begins(&mut self, depth: crate::log::StatementDepth) -> Option<u32> {
        CountingForRules::counting_for_rules_mut(self).front_begins(depth)
    }
    fn front_ends(&mut self) {
        CountingForRules::counting_for_rules_mut(self).front_ends()
    }
    fn member_inside_begins(&mut self, member: luminus_terms::Member, whole: bool) {
        CountingForRules::counting_for_rules_mut(self).member_inside_begins(member, whole)
    }
    fn member_inside_ends(&mut self) {
        CountingForRules::counting_for_rules_mut(self).member_inside_ends()
    }
    fn holding_slot(&mut self) -> Option<u32> {
        CountingForRules::counting_for_rules_mut(self).holding_slot()
    }
    fn fill_holding_slot(&mut self, slot: u32, place: Option<Spot>) {
        CountingForRules::counting_for_rules_mut(self).fill_holding_slot(slot, place)
    }
    fn keep_ran(&mut self, function: luminus_terms::Term, ran: crate::action::Ran) {
        CountingForRules::counting_for_rules_mut(self).keep_ran(function, ran)
    }
    fn call_through(&mut self, local: crate::value::Local) {
        CountingForRules::counting_for_rules_mut(self).call_through(local)
    }
    fn leans_on(&mut self, leaned: Leaned) {
        CountingForRules::counting_for_rules_mut(self).leans_on(leaned)
    }

    // log.rs
    fn count_stood(&mut self) -> CountStood {
        CountingForRules::counting_for_rules_mut(self).count_stood()
    }
    fn count_resumes(&mut self, stood: &CountStood) -> CountResumed {
        CountingForRules::counting_for_rules_mut(self).count_resumes(stood)
    }
    fn count_resumed(&mut self, resumed: CountResumed) {
        CountingForRules::counting_for_rules_mut(self).count_resumed(resumed)
    }
    fn entry_made_here(&mut self, unknown: Unknown) {
        CountingForRules::counting_for_rules_mut(self).entry_made_here(unknown)
    }
    fn entry_stood(&self, unknown: Unknown) -> Option<CountStood> {
        CountingForRules::counting_for_rules(self).entry_stood(unknown)
    }
    fn captures_noted(&self) -> usize {
        CountingForRules::counting_for_rules(self).captures_noted()
    }
    fn captures_since(&self, noted: usize) -> Vec<crate::log::Capture> {
        CountingForRules::counting_for_rules(self).captures_since(noted)
    }
    fn captures_kept(
        &mut self,
        captures: Vec<crate::log::Capture>,
        stood: &CountStood,
        scope: (crate::value::Environment, Option<crate::value::Refinement>),
    ) {
        CountingForRules::counting_for_rules_mut(self).captures_kept(captures, stood, scope)
    }
    #[must_use]
    fn raised(&self) -> Raised {
        CountingForRules::counting_for_rules(self).raised()
    }
    #[must_use]
    fn verdict_since(&self, mark: Raised) -> Verdict {
        CountingForRules::counting_for_rules(self).verdict_since(mark)
    }
    #[must_use]
    fn undecided_since<'a>(&'a self, mark: Raised) -> &'a [Leaned]
    where
        's: 'a,
    {
        CountingForRules::counting_for_rules(self).undecided_since(mark)
    }
    fn bound_since(&mut self, mark: Raised) {
        CountingForRules::counting_for_rules_mut(self).bound_since(mark)
    }
    fn names_its_value(&self, subject: &Subject) -> Result<(), Wrong> {
        CountingForRules::counting_for_rules(self).names_its_value(subject)
    }
    fn fault(&mut self, kind: FaultKind, local: Option<Local>, other: Option<Spot>) {
        CountingForRules::counting_for_rules_mut(self).fault(kind, local, other)
    }
    fn owing_now(&self) -> Owing {
        CountingForRules::counting_for_rules(self).owing_now()
    }
    fn owed_since(&mut self, mark: Owing) -> Rule<Option<Unknown>> {
        CountingForRules::counting_for_rules_mut(self).owed_since(mark)
    }
    fn take_subject(&mut self, subject: &Subject, kind: SubjectKind) -> Option<u32> {
        CountingForRules::counting_for_rules_mut(self).take_subject(subject, kind)
    }
    fn definition_begins(&mut self, type_: Value) -> DefinitionBegun {
        CountingForRules::counting_for_rules_mut(self).definition_begins(type_)
    }
    fn bracket_opens(&mut self) -> Opened {
        CountingForRules::counting_for_rules_mut(self).bracket_opens()
    }
    fn bracket_closes(&mut self, opened: Opened) -> bool {
        CountingForRules::counting_for_rules_mut(self).bracket_closes(opened)
    }
    fn bracket_open(&self) -> bool {
        CountingForRules::counting_for_rules(self).bracket_open()
    }
    fn all_found(&self) -> bool {
        CountingForRules::counting_for_rules(self).all_found()
    }
    fn at_value_of_definition(&self) -> bool {
        CountingForRules::counting_for_rules(self).at_value_of_definition()
    }
    fn held_here(&self) -> bool {
        CountingForRules::counting_for_rules(self).held_here()
    }
    fn positions_entered(&self) -> u32 {
        CountingForRules::counting_for_rules(self).positions_entered()
    }
    fn hold_here(&mut self, mark: u32) {
        CountingForRules::counting_for_rules_mut(self).hold_here(mark)
    }
    fn nothing_runs_since(&mut self, mark: Raised) {
        CountingForRules::counting_for_rules_mut(self).nothing_runs_since(mark)
    }
    fn enter_erased(&mut self) {
        CountingForRules::counting_for_rules_mut(self).enter_erased()
    }
    fn enter_type(&mut self) {
        CountingForRules::counting_for_rules_mut(self).enter_type()
    }
    fn captured(&mut self, local: Local, environment: crate::value::Environment) {
        CountingForRules::counting_for_rules_mut(self).captured(local, environment)
    }
    fn lambda_result(&mut self, result: Value) {
        CountingForRules::counting_for_rules_mut(self).lambda_result(result)
    }
    fn may_capture_here(&self) -> bool {
        CountingForRules::counting_for_rules(self).may_capture_here()
    }
    fn logged_so_far(&self) -> LoggedSoFar {
        CountingForRules::counting_for_rules(self).logged_so_far()
    }
    fn enter_held(&mut self, type_: Value, mark: Option<Class>, to: Given) -> Result<(), Wrong> {
        CountingForRules::counting_for_rules_mut(self).enter_held(type_, mark, to)
    }
    fn enter_result(&mut self, type_: Value) {
        CountingForRules::counting_for_rules_mut(self).enter_result(type_)
    }
    fn position(&self) -> Position {
        CountingForRules::counting_for_rules(self).position()
    }
    fn enter_untyped(&mut self) -> bool {
        CountingForRules::counting_for_rules_mut(self).enter_untyped()
    }
    fn leave_untyped(&mut self, counted: bool) {
        CountingForRules::counting_for_rules_mut(self).leave_untyped(counted)
    }
    fn apart_begins(&mut self, where_asked: bool) -> Apart {
        CountingForRules::counting_for_rules_mut(self).apart_begins(where_asked)
    }
    fn apart_ends(&mut self, apart: Apart) -> Option<Logged> {
        CountingForRules::counting_for_rules_mut(self).apart_ends(apart)
    }
    fn stands(&mut self, logged: Logged) {
        CountingForRules::counting_for_rules_mut(self).stands(logged)
    }
    fn placed_nowhere(&mut self, logged: Logged) {
        CountingForRules::counting_for_rules_mut(self).placed_nowhere(logged)
    }
    fn gives(&mut self, holds: &Holds) {
        CountingForRules::counting_for_rules_mut(self).gives(holds)
    }
    fn leave(&mut self) {
        CountingForRules::counting_for_rules_mut(self).leave()
    }
    fn bound_to(&mut self, local: Local, mark: Option<Class>, entered: Entry) {
        CountingForRules::counting_for_rules_mut(self).bound_to(local, mark, entered)
    }
    fn bound_constant(&mut self, local: Local) {
        CountingForRules::counting_for_rules_mut(self).bound_constant(local)
    }
    fn entry(&self) -> Entry {
        CountingForRules::counting_for_rules(self).entry()
    }
    fn began_taken(&mut self, began: &Began) -> Result<(), Wrong> {
        CountingForRules::counting_for_rules_mut(self).began_taken(began)
    }
    fn enter_constant(&mut self, type_: Value, computes: Computes) -> Entry {
        CountingForRules::counting_for_rules_mut(self).enter_constant(type_, computes)
    }
    fn constant_ends(&mut self, entry: Entry, value: Value, type_: Value) {
        CountingForRules::counting_for_rules_mut(self).constant_ends(entry, value, type_)
    }
    fn content_ends(&mut self, entry: Entry, content: Value, held: Value) {
        CountingForRules::counting_for_rules_mut(self).content_ends(entry, content, held)
    }
    fn branch_fields_begin(&mut self, count: usize) {
        CountingForRules::counting_for_rules_mut(self).branch_fields_begin(count)
    }
    fn bound_out_of(
        &mut self,
        local: Local,
        mark: Option<Class>,
        (inside, field): (Option<u32>, u32),
        from: Value,
    ) {
        CountingForRules::counting_for_rules_mut(self).bound_out_of(
            local,
            mark,
            (inside, field),
            from,
        )
    }
    fn may_not_end_here(&mut self) {
        CountingForRules::counting_for_rules_mut(self).may_not_end_here()
    }
    fn capture_narrowed(&mut self, since: crate::log::Raised, field: u32) {
        CountingForRules::counting_for_rules_mut(self).capture_narrowed(since, field)
    }
    fn static_mentioned(&mut self) {
        CountingForRules::counting_for_rules_mut(self).static_mentioned()
    }
    fn definition_computed(&mut self, value: Value, stood: bool) {
        CountingForRules::counting_for_rules_mut(self).definition_computed(value, stood)
    }
    fn static_at_value_since(&self, start: Option<u32>) -> bool {
        CountingForRules::counting_for_rules(self).static_at_value_since(start)
    }
    fn static_at_value(&self) -> bool {
        CountingForRules::counting_for_rules(self).static_at_value()
    }
    fn unbounded_owes(&mut self) {
        CountingForRules::counting_for_rules_mut(self).unbounded_owes()
    }
    fn mention_local(&mut self, local: Local) -> Value {
        CountingForRules::counting_for_rules_mut(self).mention_local(local)
    }
    fn copy_called(
        &mut self,
        function: Value,
        arguments: crate::value::Arguments,
        member: Option<luminus_terms::Member>,
    ) {
        CountingForRules::counting_for_rules_mut(self).copy_called(function, arguments, member)
    }
    fn erased_mention(&mut self) {
        CountingForRules::counting_for_rules_mut(self).erased_mention()
    }
    fn look(&mut self, tokens: Vec<Value>, runs: bool) {
        CountingForRules::counting_for_rules_mut(self).look(tokens, runs)
    }
    fn called(
        &mut self,
        place: Spot,
        kind: Kind,
        verdict: Verdict,
        members: &[Leaned],
        (runs_action, runs): (bool, bool),
        instruction: Option<Instructed>,
    ) {
        CountingForRules::counting_for_rules_mut(self).called(
            place,
            kind,
            verdict,
            members,
            (runs_action, runs),
            instruction,
        )
    }
    fn reason(&mut self, reason: Reason, decided: Option<bool>) {
        CountingForRules::counting_for_rules_mut(self).reason(reason, decided)
    }
    fn given_starts(&mut self, built: bool) {
        CountingForRules::counting_for_rules_mut(self).given_starts(built)
    }
    fn lean_here(&mut self, leaned: Leaned) {
        CountingForRules::counting_for_rules_mut(self).lean_here(leaned)
    }
    fn called_through_not_known(&mut self) {
        CountingForRules::counting_for_rules_mut(self).called_through_not_known()
    }
    fn called_through_may_not_end(&mut self) {
        CountingForRules::counting_for_rules_mut(self).called_through_may_not_end()
    }
    fn compiled_here(&self) -> bool {
        CountingForRules::counting_for_rules(self).compiled_here()
    }
    fn leaves_the_checker(&self) -> bool {
        CountingForRules::counting_for_rules(self).leaves_the_checker()
    }
    fn function_begins(
        &mut self,
        kind: Kinded<Unknown>,
        framed: Framed,
        main: Option<Option<crate::value::Global>>,
    ) -> FunctionMark {
        CountingForRules::counting_for_rules_mut(self).function_begins(kind, framed, main)
    }
    fn main_in_work(&self) -> Option<Option<crate::value::Global>> {
        CountingForRules::counting_for_rules(self).main_in_work()
    }

    fn function_ends(&mut self, begun: FunctionMark) -> Ran {
        CountingForRules::counting_for_rules_mut(self).function_ends(begun)
    }
    fn rest_ends(&mut self) {
        CountingForRules::counting_for_rules_mut(self).rest_ends()
    }
    fn branches_begin(&mut self) {
        CountingForRules::counting_for_rules_mut(self).branches_begin()
    }
    fn branch_begins(&mut self) {
        CountingForRules::counting_for_rules_mut(self).branch_begins()
    }
    fn join_function_ends(&mut self, local: Local) {
        CountingForRules::counting_for_rules_mut(self).join_function_ends(local)
    }
    fn join_point_called(&mut self, local: Local) {
        CountingForRules::counting_for_rules_mut(self).join_point_called(local)
    }
    fn value_ends_path(&mut self, type_: Value) {
        CountingForRules::counting_for_rules_mut(self).value_ends_path(type_)
    }
    fn unreached_branch_begins(&mut self) {
        CountingForRules::counting_for_rules_mut(self).unreached_branch_begins()
    }
    fn refined(&mut self, local: Local, value: Value) {
        CountingForRules::counting_for_rules_mut(self).refined(local, value)
    }
    fn subject_fits(&mut self, subject: Option<u32>, fitting: u32) {
        CountingForRules::counting_for_rules_mut(self).subject_fits(subject, fitting)
    }
    fn default_begins(&mut self, subject: Option<u32>) {
        CountingForRules::counting_for_rules_mut(self).default_begins(subject)
    }
    fn branch_ends(&mut self) {
        CountingForRules::counting_for_rules_mut(self).branch_ends()
    }
    fn branches_end(&mut self) {
        CountingForRules::counting_for_rules_mut(self).branches_end()
    }
    fn oblige(&mut self, obligation: Obligation) -> Result<(), Wrong> {
        CountingForRules::counting_for_rules_mut(self).oblige(obligation)
    }
    fn found_here(
        &mut self,
        unknown: Unknown,
        type_: Value,
        found: crate::log::FoundFor,
    ) -> Result<(), Wrong> {
        CountingForRules::counting_for_rules_mut(self).found_here(unknown, type_, found)
    }
    fn kind_of(
        &mut self,
        binders: Vec<(Option<Class>, Value)>,
        result: Value,
    ) -> Rule<Kinded<Unknown>> {
        CountingForRules::counting_for_rules_mut(self).kind_of(binders, result)
    }
    fn kind_value(&mut self, kind: Kinded<Unknown>) -> Rule<Kind> {
        CountingForRules::counting_for_rules_mut(self).kind_value(kind)
    }
    fn kind_written(&self, telescope: &Telescope) -> Result<Kinded<Unknown>, Wrong> {
        CountingForRules::counting_for_rules(self).kind_written(telescope)
    }
    fn kinds_owed(&mut self) -> Rule<()> {
        CountingForRules::counting_for_rules_mut(self).kinds_owed()
    }
    fn settle_owed(&mut self) -> Result<Faults<'s>, Wrong> {
        CountingForRules::counting_for_rules_mut(self).settle_owed()
    }
    fn walk_gave(
        &mut self,
        verdict: Verdict,
        members: Vec<Leaned>,
        new_value_stands: bool,
    ) -> crate::log::WalkGave {
        CountingForRules::counting_for_rules_mut(self).walk_gave(verdict, members, new_value_stands)
    }
    fn walk_spent(&mut self) {
        CountingForRules::counting_for_rules_mut(self).walk_spent()
    }
    fn statement_leans(&mut self, spot: Spot) {
        CountingForRules::counting_for_rules_mut(self).statement_leans(spot)
    }
    fn discard_count(&mut self) {
        CountingForRules::counting_for_rules_mut(self).discard_count()
    }
    fn take_logged(&mut self) -> Vec<crate::log::Fault> {
        CountingForRules::counting_for_rules_mut(self).take_logged()
    }
    fn take_reasons(&mut self) -> Vec<(Option<Member>, Reason)> {
        CountingForRules::counting_for_rules_mut(self).take_reasons()
    }

    // looks.rs
    fn looks(&mut self, function_type: Value, arguments: &[Value]) -> Rule<Option<Vec<usize>>> {
        CountingForRules::counting_for_rules_mut(self).looks(function_type, arguments)
    }

    // replay.rs
    fn settle(&mut self) -> Result<Faults<'s>, Wrong> {
        CountingForRules::counting_for_rules_mut(self).settle()
    }

    // replay::compiled.rs
    fn demanded(
        &mut self,
        function: Value,
        arguments: &[Value],
    ) -> Result<Option<crate::replay::compiled::Copy>, Wrong> {
        CountingForRules::counting_for_rules_mut(self).demanded(function, arguments)
    }
    fn definition_named(&mut self, function: Value) -> Result<Option<Mention>, Wrong> {
        CountingForRules::counting_for_rules_mut(self).definition_named(function)
    }
    fn runs(&mut self, mention: Mention) -> Result<Option<Term>, Wrong> {
        CountingForRules::counting_for_rules_mut(self).runs(mention)
    }
    fn has_layout(&mut self, layout: RigidNode, type_: Value) -> Result<bool, Wrong> {
        CountingForRules::counting_for_rules_mut(self).has_layout(layout, type_)
    }
    fn bound(&mut self, local: Local, mark: Option<Class>, inside: Option<u32>, field: u32) {
        CountingForRules::counting_for_rules_mut(self).bound(local, mark, inside, field)
    }
}

impl<'s> CountingForRules<'s> for Counting<'s> {
    fn counting_for_rules(&self) -> &Counting<'s> {
        self
    }
    fn counting_for_rules_mut(&mut self) -> &mut Counting<'s> {
        self
    }
    fn new(below: ConversionLayer<'s>) -> Self {
        Counting::new(below)
    }
}
