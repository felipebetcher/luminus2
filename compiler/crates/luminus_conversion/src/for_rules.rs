//! What the layer of conversion offers the layers of the rules above it and
//! no one else: each method is the method of the same name of
//! `Converting`, which is private to this crate. `luminus_rules` does not
//! re-export this trait, so whoever drives the rules, which depends on
//! `luminus_rules` alone, cannot name it, and calls of the layer only
//! what is public on it: the rules a driver runs and the reads that
//! make nothing.
//!
//! Time and space: those of each method.

#![allow(clippy::too_many_arguments)]

use crate::comparison::questions::AsItStands;
use crate::comparison::undecided::Blocked;
use crate::comparison::undecided::Comparison;
use crate::comparison::undecided::Conversion;
use crate::comparison::unify::Equation;
use crate::evaluate::Kinding;
use crate::layer::Converting;
use crate::layout::Laid;
use crate::layout::Laying;
use crate::layout::Words;
use crate::memos::ConversionMemos;
use crate::reduction::addresses::FieldOf;
use crate::types::built::Built;
use crate::types::constructors::Constructed;
use crate::types::constructors::Fitted;
use crate::types::equality::Equality;
use crate::types::equality::Row;
use crate::types::mentions::Mentions;
use crate::types::mentions::Walk;
use crate::types::telescope::Record;
use crate::types::telescope::Telescope;
use crate::types::telescope::Told;
use crate::types::walk::Property;
use crate::value::ClosureNode;
use crate::value::Flexible;
use crate::value::Mention;
use crate::value::RigidNode;
use crate::value::Value;
use crate::value::{Arguments, Closure, Neutral};
use crate::value::{Environment, Instance};
use crate::value::{Global, Local};
use luminus_levels::{Keeping, LevelsKept};
use luminus_terms::Binder;
use luminus_terms::FractionLaw;
use luminus_terms::Judgment;
use luminus_terms::Kinded;
use luminus_terms::Known;
use luminus_terms::Operation;
use luminus_terms::Site;
use luminus_terms::Unknown;
use luminus_terms::{Class, Kind};
use luminus_terms::{Member, Target};
use luminus_values::levels::{Found, Level};
use luminus_values::numbers::Layer;
use luminus_work::layer::Work;
use luminus_work::run::Refusal;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;
use std::sync::Arc;

/// What the layer of conversion offers the layers above it.
pub trait ConvertingForRules<'s> {
    /// The layer itself, read.
    fn converting_for_rules(&self) -> &Converting<'s>;
    /// The layer itself.
    fn converting_for_rules_mut(&mut self) -> &mut Converting<'s>;

    // addresses.rs
    fn packing(
        &mut self,
        former: RigidNode,
        packs: bool,
        type_: Value,
        item: Value,
    ) -> Result<Option<Value>, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).packing(former, packs, type_, item)
    }
    fn address_of_field(&mut self, address: Value) -> Result<Option<FieldOf>, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).address_of_field(address)
    }

    // number_layers.rs
    fn natural_as_met(&mut self, value: Value) -> Result<Layer, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).natural_as_met(value)
    }
    fn natural_form(&mut self, value: Value) -> Result<Layer, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).natural_form(value)
    }

    // built.rs
    fn constructors_built(&mut self, node: RigidNode) -> Rule<Vec<Built>> {
        ConvertingForRules::converting_for_rules_mut(self).constructors_built(node)
    }
    fn constructor_built(
        &mut self,
        node: RigidNode,
        number: luminus_terms::ConstructorNumber,
        constructor: Mention,
    ) -> Rule<Built> {
        ConvertingForRules::converting_for_rules_mut(self).constructor_built(
            node,
            number,
            constructor,
        )
    }

    // calls.rs
    fn call_result(&mut self, function: Value, telescope: &Telescope) -> Rule<Value> {
        ConvertingForRules::converting_for_rules_mut(self).call_result(function, telescope)
    }

    // cast.rs
    fn cast_value(&mut self, from: Value, to: Value, value: Value) -> Value {
        ConvertingForRules::converting_for_rules_mut(self).cast_value(from, to, value)
    }

    // checked.rs
    fn chosen_at_compile_time(&mut self, type_: Value) -> Result<bool, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).chosen_at_compile_time(type_)
    }
    fn computed_argument(
        &mut self,
        kind: Option<luminus_terms::Kind>,
        binder: &luminus_terms::Binder,
        type_: Value,
    ) -> Result<crate::reduction::checked::ComputedArgument, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).computed_argument(kind, binder, type_)
    }
    fn constructor_parameters(
        &mut self,
        member: crate::value::Global,
    ) -> Result<Option<u32>, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).constructor_parameters(member)
    }
    fn chooses_at_compile_time(&mut self, closure: crate::value::Closure) -> Rule<bool> {
        ConvertingForRules::converting_for_rules_mut(self).chooses_at_compile_time(closure)
    }

    // class.rs
    fn marks_one(
        &mut self,
        left: Option<Class>,
        right: Option<Class>,
        type_: Value,
    ) -> Result<bool, Refusal> {
        ConvertingForRules::converting_for_rules_mut(self).marks_one(left, right, type_)
    }
    fn fields_used_once(
        &mut self,
        former: Global,
        parameters: Option<&crate::types::telescope::Telescope>,
    ) -> Rule<bool> {
        ConvertingForRules::converting_for_rules_mut(self).fields_used_once(former, parameters)
    }
    fn kind_found(
        &mut self,
        binders: &[(Option<Class>, Value)],
        result: Value,
        least: bool,
    ) -> Rule<Kind> {
        ConvertingForRules::converting_for_rules_mut(self).kind_found(binders, result, least)
    }

    // rules_of_computation.rs
    fn rule_lemma(
        &mut self,
        rule: &'s Arc<luminus_work::rules_in_force::Rule>,
    ) -> Result<Option<Mention>, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).rule_lemma(rule)
    }
    fn frame_of<V: Copy + Into<Value>>(&mut self, values: &[V]) -> Environment {
        ConvertingForRules::converting_for_rules_mut(self).frame_of(values)
    }

    // constructors.rs
    fn fit<E: From<Refusal>>(
        &mut self,
        former: RigidNode,
        constructor: Mention,
        scrutinee_type: Value,
        scrutinee: Value,
        environment: Environment,
    ) -> Result<Option<Fitted>, E> {
        ConvertingForRules::converting_for_rules_mut(self).fit(
            former,
            constructor,
            scrutinee_type,
            scrutinee,
            environment,
        )
    }
    fn index_equations(
        &mut self,
        former: RigidNode,
        constructed_type: Value,
    ) -> Rule<Vec<Equation>> {
        ConvertingForRules::converting_for_rules_mut(self).index_equations(former, constructed_type)
    }
    fn needs_tag(&mut self, former: Global) -> Result<bool, Refusal> {
        ConvertingForRules::converting_for_rules_mut(self).needs_tag(former)
    }
    fn fields_of(
        &mut self,
        former: RigidNode,
        constructor: Mention,
    ) -> Result<(Option<Telescope>, Value), Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).fields_of(former, constructor)
    }
    fn constructed(
        &mut self,
        former: RigidNode,
        constructor: Mention,
        environment: Environment,
    ) -> Result<Constructed, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).constructed(
            former,
            constructor,
            environment,
        )
    }

    // convert.rs
    fn conversion(&mut self, left: Value, right: Value) -> Result<Conversion, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).conversion(left, right)
    }
    fn converts_as_it_stands(&mut self, left: Value, right: Value) -> Result<bool, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).converts_as_it_stands(left, right)
    }
    fn compared_as_it_stands(&mut self, left: Value, right: Value) -> Result<AsItStands, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).compared_as_it_stands(left, right)
    }
    fn converts_levels_aside(&mut self, left: Value, right: Value) -> Result<bool, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).converts_levels_aside(left, right)
    }
    fn occurs_as(&mut self, value: Value, of: Value) -> Result<bool, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).occurs_as(value, of)
    }
    fn conversion_fit(&mut self, found: Value, expected: Value) -> Result<Conversion, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).conversion_fit(found, expected)
    }
    fn reads_since(&self, start: crate::value::ReadingStart) -> Option<crate::answers::Reads> {
        ConvertingForRules::converting_for_rules(self).reads_since(start)
    }
    fn held_step(&mut self, neutral: Neutral, anyway: bool) -> Result<Option<Value>, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).held_step(neutral, anyway)
    }
    fn record_of(
        &mut self,
        waiting: Value,
    ) -> Result<Option<crate::types::telescope::Record>, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).record_of(waiting)
    }
    fn applied_to(&mut self, function: Value, values: &[Value]) -> Result<Value, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).applied_to(function, values)
    }
    fn opened_function(&mut self, value: Value) -> Rule<Option<(Vec<Local>, Value)>> {
        ConvertingForRules::converting_for_rules_mut(self).opened_function(value)
    }

    // equality.rs
    fn row(&mut self, equality: Equality) -> Result<Option<Row>, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).row(equality)
    }
    fn equality(&mut self, type_: Value) -> Rule<Option<Equality>> {
        ConvertingForRules::converting_for_rules_mut(self).equality(type_)
    }
    fn equal_at(
        &mut self,
        former: RigidNode,
        of: Value,
        left: Value,
        right: Value,
    ) -> Result<Value, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).equal_at(former, of, left, right)
    }
    fn values(&mut self, values: &[Value]) -> Arguments {
        ConvertingForRules::converting_for_rules_mut(self).values(values)
    }
    fn proves_equal(&mut self, proved: Value, left: Value, right: Value) -> Rule<()> {
        ConvertingForRules::converting_for_rules_mut(self).proves_equal(proved, left, right)
    }

    // floats.rs
    fn float_literal(&mut self, value: Value) -> Result<Option<Vec<u32>>, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).float_literal(value)
    }

    // goals.rs
    fn flexible_shape(&self, flexible: Flexible) -> (Unknown, Environment) {
        ConvertingForRules::converting_for_rules(self).flexible_shape(flexible)
    }
    fn closure_of(&self, telescope: &Telescope) -> ClosureNode {
        ConvertingForRules::converting_for_rules(self).closure_of(telescope)
    }

    // judgment.rs
    fn stored_of_its_thread(&mut self, formers: &[Member]) -> Rule<Option<(Member, u32)>> {
        ConvertingForRules::converting_for_rules_mut(self).stored_of_its_thread(formers)
    }

    // values_of.rs
    fn values_of(&self, former: Global) -> crate::comparison::values_of::ValuesOf {
        ConvertingForRules::converting_for_rules(self).values_of(former)
    }

    // kinds.rs
    fn kind_now(&mut self, closure: ClosureNode) -> Result<Kinding, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).kind_now(closure)
    }
    fn kind_read(&mut self, closure: ClosureNode) -> Rule<Kind> {
        ConvertingForRules::converting_for_rules_mut(self).kind_read(closure)
    }
    fn kind_standing(&mut self, unknown: Unknown) -> Option<crate::value::Standing<Kind>> {
        ConvertingForRules::converting_for_rules_mut(self).kind_standing(unknown)
    }
    fn kind_owed(&mut self, kind: Kinded<Unknown>) -> Rule<Kind> {
        ConvertingForRules::converting_for_rules_mut(self).kind_owed(kind)
    }

    // known.rs
    fn known_name(&self, global: Global) -> Option<Known> {
        ConvertingForRules::converting_for_rules(self).known_name(global)
    }
    fn part_binder(&mut self, declared: Value) -> Rule<Option<(u32, Value)>> {
        ConvertingForRules::converting_for_rules_mut(self).part_binder(declared)
    }
    fn instance_premises(
        &mut self,
        judgment: Judgment,
        node: RigidNode,
    ) -> Rule<Option<crate::types::known::Premises>> {
        ConvertingForRules::converting_for_rules_mut(self).instance_premises(judgment, node)
    }
    fn token_call(
        &mut self,
        type_: Value,
    ) -> Rule<Option<(crate::types::known::TokenHead, Arguments)>> {
        ConvertingForRules::converting_for_rules_mut(self).token_call(type_)
    }
    fn fractional_at_field(
        &mut self,
        function: Value,
        arguments: Arguments,
    ) -> Rule<Option<(u32, crate::types::known::Premises)>> {
        ConvertingForRules::converting_for_rules_mut(self).fractional_at_field(function, arguments)
    }
    fn is_known(&self, global: Global, known: fn(Known) -> bool) -> bool {
        ConvertingForRules::converting_for_rules(self).is_known(global, known)
    }
    fn operation_of(
        &mut self,
        global: Global,
    ) -> Result<Option<(Operation, Option<Known>)>, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).operation_of(global)
    }
    fn companion(&mut self, of: Global, target: Target) -> Result<Global, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).companion(of, target)
    }
    fn known_value(&mut self, global: Global, at: Instance) -> Result<Value, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).known_value(global, at)
    }

    // layer.rs
    fn new(below: Work<'s>, keeping: Option<Box<Keeping<'s>>>) -> Self
    where
        Self: Sized;
    fn take_levels(&mut self) -> Option<LevelsKept> {
        ConvertingForRules::converting_for_rules_mut(self).take_levels()
    }
    fn levels_set_apart(&mut self) -> Option<LevelsKept> {
        ConvertingForRules::converting_for_rules_mut(self).levels_set_apart()
    }
    fn close_sorts(&mut self, sites: &[Option<luminus_terms::Site>]) {
        ConvertingForRules::converting_for_rules_mut(self).close_sorts(sites)
    }
    #[must_use]
    fn level_blamed(&self) -> Option<luminus_terms::Site> {
        ConvertingForRules::converting_for_rules(self).level_blamed()
    }
    fn keeps_facts(&self) -> bool {
        ConvertingForRules::converting_for_rules(self).keeps_facts()
    }
    fn refine_to(&mut self, to: Option<crate::value::Refinement>) {
        ConvertingForRules::converting_for_rules_mut(self).refine_to(to)
    }
    fn refine_local(
        &mut self,
        local: crate::value::Local,
        value: crate::value::Value,
    ) -> crate::value::Refinement {
        ConvertingForRules::converting_for_rules_mut(self).refine_local(local, value)
    }
    fn position_moved_here(&mut self) {
        ConvertingForRules::converting_for_rules_mut(self).position_moved_here()
    }
    fn memos_and_writer(&mut self) -> (&mut ConversionMemos, &luminus_work::builder::Writer<'s>) {
        ConvertingForRules::converting_for_rules_mut(self).memos_and_writer()
    }
    fn comparing_at_last(&mut self, at_last: bool) -> bool {
        ConvertingForRules::converting_for_rules_mut(self).comparing_at_last(at_last)
    }
    fn comparisons_levels_aside(&mut self, begins: bool) {
        ConvertingForRules::converting_for_rules_mut(self).comparisons_levels_aside(begins)
    }
    fn keep_type(
        &mut self,
        key: (luminus_terms::Term, crate::value::Environment),
        type_: crate::value::Value,
        reads: Option<luminus_values::answers::Reads>,
    ) {
        ConvertingForRules::converting_for_rules_mut(self).keep_type(key, type_, reads)
    }

    // layout.rs
    fn in_program(&mut self, type_: Value) -> Result<Option<crate::types::class::Answer>, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).in_program(type_)
    }
    fn layout_words(&mut self, call: RigidNode) -> Result<Option<Words>, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).layout_words(call)
    }
    fn laid(
        &mut self,
        words: Words,
        type_: Value,
        laying: &mut Laying,
    ) -> Result<Option<Laid>, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).laid(words, type_, laying)
    }
    fn layout_member(&mut self) -> Result<Option<RigidNode>, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).layout_member()
    }

    // level.rs
    #[must_use]
    fn level_sites(&self, level: Level) -> Option<Vec<Site>> {
        ConvertingForRules::converting_for_rules(self).level_sites(level)
    }
    fn sort_definable(&mut self, level: Level) {
        ConvertingForRules::converting_for_rules_mut(self).sort_definable(level)
    }
    fn sort_written(&mut self, site: Site, found: Found) -> Result<(), Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).sort_written(site, found)
    }
    #[must_use]
    fn one_level(&self, found: Found) -> Option<Level> {
        ConvertingForRules::converting_for_rules(self).one_level(found)
    }
    fn levels_at_most(&mut self, found: Found, steps: u32, expected: Found) -> Result<bool, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).levels_at_most(found, steps, expected)
    }
    fn levels_mark(&self) -> u32 {
        ConvertingForRules::converting_for_rules(self).levels_mark()
    }
    fn levels_refused_since(&self, mark: u32) -> bool {
        ConvertingForRules::converting_for_rules(self).levels_refused_since(mark)
    }
    fn type_of_sort(&mut self, site: Option<Site>) -> Result<Value, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).type_of_sort(site)
    }
    fn fields_at_most(&mut self, fields: &[Found], sort: Found) -> Result<(), Refusal> {
        ConvertingForRules::converting_for_rules_mut(self).fields_at_most(fields, sort)
    }

    // mentions.rs
    fn mentioned_globals(&mut self, value: Value, met: &mut Vec<Global>) -> Result<(), Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).mentioned_globals(value, met)
    }
    fn mentions(
        &mut self,
        walk: &mut Walk<'_>,
        value: Value,
        under_constructors: bool,
    ) -> Result<Mentions, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).mentions(walk, value, under_constructors)
    }
    fn mentions_term(
        &mut self,
        walk: &mut Walk<'_>,
        closure: ClosureNode,
    ) -> Result<Mentions, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).mentions_term(walk, closure)
    }
    fn at_variables(&mut self, former: Mention) -> Rule<(RigidNode, Vec<Local>)> {
        ConvertingForRules::converting_for_rules_mut(self).at_variables(former)
    }

    // reading.rs
    fn stated_by_reading(
        &mut self,
        global: Global,
        operation: Operation,
        number: Global,
    ) -> Result<bool, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self)
            .stated_by_reading(global, operation, number)
    }
    fn stated_law(&mut self, global: Global, law: FractionLaw, of: Global) -> Result<bool, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).stated_law(global, law, of)
    }
    fn stated_fraction_function(
        &mut self,
        global: Global,
        function: Operation,
        of: Global,
    ) -> Result<bool, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self)
            .stated_fraction_function(global, function, of)
    }
    fn stated_fraction_order(
        &mut self,
        global: Global,
        strict: bool,
        of: Global,
    ) -> Result<bool, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).stated_fraction_order(global, strict, of)
    }

    // sites.rs
    fn new_site(&mut self) -> Result<Site, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).new_site()
    }

    // telescope.rs
    fn telescope_or(&mut self, type_: Value, wrong: Wrong) -> Rule<Telescope> {
        ConvertingForRules::converting_for_rules_mut(self).telescope_or(type_, wrong)
    }
    fn record(&mut self, type_: Value) -> Rule<Option<Record>> {
        ConvertingForRules::converting_for_rules_mut(self).record(type_)
    }
    fn record_by_constructor(
        &mut self,
        type_: Value,
        value: Option<Value>,
    ) -> Rule<Option<(Record, luminus_terms::ConstructorNumber)>> {
        ConvertingForRules::converting_for_rules_mut(self).record_by_constructor(type_, value)
    }
    fn record_told(
        &mut self,
        type_: Value,
        told: Told,
    ) -> Rule<Option<(Record, luminus_terms::ConstructorNumber)>> {
        ConvertingForRules::converting_for_rules_mut(self).record_told(type_, told)
    }
    fn telescope_of(&mut self, closure: Closure) -> Result<Telescope, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).telescope_of(closure)
    }
    fn over_telescope(&mut self, over: crate::value::Over) -> Result<Telescope, Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).over_telescope(over)
    }
    fn next_binder(&self, telescope: &Telescope) -> Result<Binder, Wrong> {
        ConvertingForRules::converting_for_rules(self).next_binder(telescope)
    }
    fn given(&self, telescope: &Telescope) -> Arguments {
        ConvertingForRules::converting_for_rules(self).given(telescope)
    }
    fn give(&mut self, telescope: &mut Telescope, value: impl Into<Value>) -> Result<(), Wrong> {
        ConvertingForRules::converting_for_rules_mut(self).give(telescope, value)
    }

    // undecided.rs
    fn comparison_to_fit(&self, found: Value, expected: Value) -> Comparison {
        ConvertingForRules::converting_for_rules(self).comparison_to_fit(found, expected)
    }
    fn comparison_to_be_one(&self, found: Value, expected: Value) -> Comparison {
        ConvertingForRules::converting_for_rules(self).comparison_to_be_one(found, expected)
    }
    fn answered_where_asked(&self, comparison: &Comparison) -> Result<(), Wrong> {
        ConvertingForRules::converting_for_rules(self).answered_where_asked(comparison)
    }
    fn refusal_of(&self, blocked: Blocked) -> luminus_work::run::Refusal {
        ConvertingForRules::converting_for_rules(self).refusal_of(blocked)
    }
    fn fitted_after(
        &mut self,
        comparison: Comparison,
        answer: Conversion,
        levels_refused: bool,
    ) -> Rule<()> {
        ConvertingForRules::converting_for_rules_mut(self).fitted_after(
            comparison,
            answer,
            levels_refused,
        )
    }

    // walk.rs
    fn walk<P: Property<'s>>(&mut self, property: &mut P, type_: Value) -> Rule<P::Answer> {
        ConvertingForRules::converting_for_rules_mut(self).walk(property, type_)
    }
}

impl<'s> ConvertingForRules<'s> for Converting<'s> {
    fn converting_for_rules(&self) -> &Converting<'s> {
        self
    }
    fn converting_for_rules_mut(&mut self) -> &mut Converting<'s> {
        self
    }
    fn new(below: Work<'s>, keeping: Option<Box<Keeping<'s>>>) -> Self {
        Converting::new(below, keeping)
    }
}
