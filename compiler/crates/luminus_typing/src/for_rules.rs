//! What the layer of typing offers the layers of the rules above it and
//! no one else: each method is the method of the same name of
//! `Typing`, which is private to this crate. `luminus_rules` does not
//! re-export this trait, so whoever drives the rules, which depends on
//! `luminus_rules` alone, cannot name it, and calls of the layer only
//! what is public on it: the rules a driver runs and the reads that
//! make nothing.
//!
//! Time and space: those of each method.

#![allow(clippy::too_many_arguments)]

use crate::evaluate::Arm;
use crate::forms::decided::Decided;
use crate::kernel::entries::Showing;
use crate::kernel::entries::{ReadAs, ReadsBack};
use crate::kernel::layer::Typing;
use crate::kernel::readback::shape::BranchBody;
use crate::kernel::readback::writes::Waits;
use crate::kernel::scope::Names;
use crate::kernel::scope::Sequence;
use crate::kernel::scope::StatementAt;
use crate::kernel::search::Probe;
use crate::kernel::steps::in_attempt::InAttempt;
use crate::kernel::steps::owed::Unmet;
use crate::kernel::steps::parts::PartStep;
use crate::kernel::steps::waiting::Compared;
use crate::kernel::termination::holds::Holding;
use crate::kernel::termination::recursion::CycleMention;
use crate::kernel::typed::Typed;
use crate::value::Closure;
use crate::value::Environment;
use crate::value::Local;
use crate::value::Refinement;
use crate::value::Value;
use luminus_conversion::level::Found;
use luminus_conversion::telescope::Telescope;
use luminus_count::action::Reason;
use luminus_count::layer::CountLayer;
use luminus_terms::Holds;
use luminus_terms::Member;
use luminus_terms::Target;
use luminus_terms::Target as Import;
use luminus_terms::Unknown;
use luminus_terms::{Class, Term};
use luminus_terms::{Name, Site};
use luminus_work::builder::Fresh;
use luminus_work::entries::Leaned;
use luminus_work::entries::Made;
use luminus_work::entries::Verdict;
use luminus_work::run::Refusal;
use luminus_work::run::Rule;
use luminus_work::run::Wrong;

/// What a part offers the layers above typing and no one else: what it
/// holds that may not end leaves it only to the part or the name a rule
/// makes of it (`Typed::holding`).
pub trait TypedForRules {
    /// The unknown that stands for a part whose walk waits
    /// (`Typed::standing_for_walk`).
    #[must_use]
    fn standing_for_walk(self, unknown: Unknown) -> Self;
    /// What it holds, taken (`Typed::holding_taken`).
    fn holding_taken(&mut self) -> Option<Box<Holding>>;
}

impl TypedForRules for Typed {
    fn standing_for_walk(self, unknown: Unknown) -> Self {
        Typed::standing_for_walk(self, unknown)
    }
    fn holding_taken(&mut self) -> Option<Box<Holding>> {
        Typed::holding_taken(self)
    }
}

/// What the layer of typing offers the layers above it.
pub trait TypingForRules<'s> {
    /// The layer itself, read.
    fn typing_for_rules(&self) -> &Typing<'s>;
    /// The layer itself.
    fn typing_for_rules_mut(&mut self) -> &mut Typing<'s>;

    // layer.rs
    fn mark_whole(&mut self) -> crate::layer::Stood<'s> {
        TypingForRules::typing_for_rules_mut(self).mark_whole()
    }
    fn back_to(&mut self, stood: crate::layer::Stood<'s>) {
        TypingForRules::typing_for_rules_mut(self).back_to(stood, crate::layer::Levels::Back);
    }

    // in_attempt.rs
    fn opened<'a, S>(&self, step: &'a mut InAttempt<S>) -> Result<&'a mut S, Wrong> {
        step.open(TypingForRules::typing_for_rules(self))
    }

    // brackets.rs

    // cells.rs
    fn frame(&mut self, of: Value) -> Rule<Option<crate::cells::frame::Frame>> {
        TypingForRules::typing_for_rules_mut(self).frame(of)
    }

    // decided.rs
    fn decided(&mut self, node: Fresh, locals: u32, certificate: Vec<u32>) -> PartStep<Decided> {
        TypingForRules::typing_for_rules_mut(self).decided(node, locals, certificate)
    }

    fn decided_goal(&mut self, term: Term) -> Result<Value, Refusal> {
        TypingForRules::typing_for_rules_mut(self).decided_goal(term)
    }

    // declarations.rs
    fn stated_class_fits(&mut self, former: Member) -> Result<(), Refusal> {
        TypingForRules::typing_for_rules_mut(self).stated_class_fits(former)
    }

    // entries.rs
    fn entry_made(
        &mut self,
        unknown: Unknown,
        type_: Value,
        (environment, refined): (Environment, Option<Refinement>),
    ) -> Result<(), Wrong> {
        TypingForRules::typing_for_rules_mut(self).entry_made(
            unknown,
            type_,
            (environment, refined),
        )
    }
    fn reserved_gave(&mut self, reserved: Unknown, verdict: Verdict, members: &[Leaned]) {
        TypingForRules::typing_for_rules_mut(self).reserved_gave(reserved, verdict, members)
    }
    fn take_made(&mut self) -> Vec<Made> {
        TypingForRules::typing_for_rules_mut(self).take_made()
    }
    fn entries_open(&self) -> usize {
        TypingForRules::typing_for_rules(self).entries_open()
    }
    fn fill_entry(
        &mut self,
        unknown: Unknown,
        value: luminus_terms::Inferable,
        showing: Showing<'_>,
    ) -> Result<(), Refusal> {
        TypingForRules::typing_for_rules_mut(self).fill_entry(unknown, value, showing)
    }
    fn give_checked(
        &mut self,
        unknown: Unknown,
        value: luminus_terms::Inferable,
    ) -> Result<(), Refusal> {
        TypingForRules::typing_for_rules_mut(self).give_checked(unknown, value)
    }
    fn read_at(
        &mut self,
        term: Term,
        environment: Environment,
        read: ReadAs,
        written_back: bool,
    ) -> Result<crate::kernel::typed::Typed, Refusal> {
        ReadsBack::read_at(
            TypingForRules::typing_for_rules_mut(self),
            term,
            environment,
            read,
            written_back,
        )
    }
    fn operand_read(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Option<Value>,
    ) -> Result<crate::kernel::typed::Typed, Refusal> {
        TypingForRules::typing_for_rules_mut(self).operand_read(term, environment, expected)
    }
    fn give_part(&mut self, unknown: Unknown, type_: Value, environment: Environment) {
        TypingForRules::typing_for_rules_mut(self).give_part(unknown, type_, environment)
    }

    // forms.rs
    fn has_type_or_waits<E: From<Refusal>>(
        &mut self,
        found: Value,
        expected: Value,
        value: impl FnOnce(&mut Typing<'s>) -> Result<Value, E>,
    ) -> Result<Compared, E> {
        TypingForRules::typing_for_rules_mut(self).has_type_or_waits(found, expected, value)
    }
    fn is_sort(&mut self, type_: Value) -> Rule<Found> {
        TypingForRules::typing_for_rules_mut(self).is_sort(type_)
    }
    fn mention_type(&mut self, target: Target, site: Option<Site>) -> Rule<Value> {
        TypingForRules::typing_for_rules_mut(self).mention_type(target, site)
    }
    fn give_value(&mut self, sequence: &mut Names, value: impl Into<Value>) -> Result<(), Wrong> {
        TypingForRules::typing_for_rules_mut(self).give_value(sequence, value)
    }
    fn statement_part(
        &mut self,
        at: StatementAt,
        under: u32,
        typed: &Typed,
    ) -> Result<luminus_terms::Term, Wrong> {
        TypingForRules::typing_for_rules_mut(self).statement_part(at, under, typed)
    }
    fn here(&mut self, part: &Typed) -> luminus_terms::Term {
        TypingForRules::typing_for_rules_mut(self).here(part)
    }
    fn statement_written(
        &mut self,
        at: StatementAt,
        term: luminus_terms::Term,
        type_: Value,
    ) -> Result<luminus_terms::Term, Wrong> {
        TypingForRules::typing_for_rules_mut(self).statement_written(at, term, type_)
    }
    fn named_in(
        &mut self,
        sequence: &mut Sequence,
        name: Option<Name>,
    ) -> (luminus_terms::Variable, Option<Name>) {
        TypingForRules::typing_for_rules_mut(self).named_in(sequence, name)
    }
    fn name_value(
        &mut self,
        sequence: &mut Names,
        (mark, constant, entry): (Option<Class>, bool, luminus_count::log::Entry),
        type_: Value,
        value: Value,
        verdict: Verdict,
        members: &[luminus_work::entries::Leaned],
    ) -> Result<Local, Wrong> {
        TypingForRules::typing_for_rules_mut(self).name_value(
            sequence,
            (mark, constant, entry),
            type_,
            value,
            verdict,
            members,
        )
    }
    fn inferred(&self, part: Typed) -> Result<Typed<luminus_terms::Inferable>, Typed> {
        TypingForRules::typing_for_rules(self).inferred(part)
    }
    fn inferring_term(&self, term: Term) -> Result<luminus_terms::Inferable, Wrong> {
        TypingForRules::typing_for_rules(self).inferring_term(term)
    }
    fn check_term(&mut self, term: Term, environment: Environment, expected: Value) -> Rule<Typed> {
        TypingForRules::typing_for_rules_mut(self).check_term(term, environment, expected)
    }
    fn under(
        &mut self,
        term: Term,
        environment: Environment,
        value: Value,
    ) -> Result<Value, Wrong> {
        TypingForRules::typing_for_rules_mut(self).under(term, environment, value)
    }

    // holds.rs
    fn pending_given(
        &mut self,
        unknown: Unknown,
        holding: Option<Box<Holding>>,
    ) -> Result<(), Wrong> {
        TypingForRules::typing_for_rules_mut(self).pending_given(unknown, holding)
    }
    fn walk_not_given(&self) -> Option<Unknown> {
        TypingForRules::typing_for_rules(self).walk_not_given()
    }
    fn stated_holds(&mut self, member: Member, logged: &[(Member, Holds)]) -> Result<(), Wrong> {
        TypingForRules::typing_for_rules_mut(self).stated_holds(member, logged)
    }
    fn local_holds(&mut self, local: Local, holding: Option<Box<Holding>>) {
        TypingForRules::typing_for_rules_mut(self).local_holds(local, holding)
    }

    // layer.rs
    fn new(below: CountLayer<'s>) -> Self
    where
        Self: Sized;
    fn judging(&self) -> Option<luminus_terms::Member> {
        TypingForRules::typing_for_rules(self).judging()
    }
    fn take_formers_owed(&mut self) -> Vec<luminus_terms::Member> {
        TypingForRules::typing_for_rules_mut(self).take_formers_owed()
    }
    fn take_declaration_refused(&mut self) -> Option<(Option<luminus_terms::Member>, Wrong)> {
        TypingForRules::typing_for_rules_mut(self).take_declaration_refused()
    }
    fn judging_ended(&mut self) {
        TypingForRules::typing_for_rules_mut(self).judging_ended()
    }
    fn first_body(&self) -> Option<luminus_terms::Member> {
        TypingForRules::typing_for_rules(self).first_body()
    }
    fn take_first_body(&mut self) -> Option<luminus_terms::Member> {
        TypingForRules::typing_for_rules_mut(self).take_first_body()
    }
    fn own_written(&self) -> u64 {
        TypingForRules::typing_for_rules(self).own_written()
    }
    fn walk_waits_for(&mut self, unknown: luminus_terms::Unknown) {
        TypingForRules::typing_for_rules_mut(self).walk_waits_for(unknown)
    }
    fn lean_binding(
        &mut self,
        local: crate::value::Local,
        members: &[luminus_work::entries::Leaned],
    ) {
        TypingForRules::typing_for_rules_mut(self).lean_binding(local, members)
    }
    fn take_leaned(
        &mut self,
        local: crate::value::Local,
    ) -> Option<Vec<luminus_work::entries::Leaned>> {
        TypingForRules::typing_for_rules_mut(self).take_leaned(local)
    }

    // owed.rs
    fn owed_at_end(&mut self) -> Result<(), Unmet> {
        TypingForRules::typing_for_rules_mut(self).owed_at_end()
    }

    // proposition.rs
    fn proposition_holds(&mut self, former: Member) -> Rule<()> {
        TypingForRules::typing_for_rules_mut(self).proposition_holds(former)
    }

    // search.rs
    fn probe(
        &mut self,
        type_: Value,
        value: Value,
        number: luminus_terms::ConstructorNumber,
        environment: Environment,
    ) -> Result<Option<Probe>, Refusal> {
        TypingForRules::typing_for_rules_mut(self).probe(type_, value, number, environment)
    }
    fn unprobe(&mut self, probe: Probe) {
        TypingForRules::typing_for_rules_mut(self).unprobe(probe)
    }

    // shape.rs
    fn telescope_names(&self, telescope: &Telescope) -> Result<Vec<Option<String>>, Wrong> {
        TypingForRules::typing_for_rules(self).telescope_names(telescope)
    }
    fn branch_body(
        &mut self,
        closure: Closure,
        arm: Arm,
        values: &[Value],
    ) -> Result<BranchBody, Wrong> {
        TypingForRules::typing_for_rules_mut(self).branch_body(closure, arm, values)
    }
    fn new_variable(&mut self, type_: Value) -> Local {
        TypingForRules::typing_for_rules_mut(self).new_variable(type_)
    }

    // termination.rs
    fn take_mentions(&mut self) -> Result<Vec<CycleMention>, Wrong> {
        TypingForRules::typing_for_rules_mut(self).take_mentions()
    }
    fn take_not_ending(&mut self) -> Vec<(Member, luminus_terms::Holds)> {
        TypingForRules::typing_for_rules_mut(self).take_not_ending()
    }
    fn take_asked(&mut self) -> Vec<crate::kernel::termination::holds::HoldsQuestion> {
        TypingForRules::typing_for_rules_mut(self).take_asked()
    }
    fn take_logged_of(
        &mut self,
        member: Member,
    ) -> Result<crate::kernel::termination::recursion::Logged, Wrong> {
        TypingForRules::typing_for_rules_mut(self).take_logged_of(member)
    }

    // typed.rs
    fn take(&mut self, part: &Typed) -> Result<(), Wrong> {
        TypingForRules::typing_for_rules_mut(self).take(part)
    }
    fn stands_inside(&mut self, part: &Typed) {
        TypingForRules::typing_for_rules_mut(self).stands_inside(part)
    }
    fn write_declared(&mut self, member: Member, type_: &Typed) {
        TypingForRules::typing_for_rules_mut(self).write_declared(member, type_)
    }
    fn write_defined(&mut self, member: Member, body: &Typed) {
        TypingForRules::typing_for_rules_mut(self).write_defined(member, body)
    }
    fn write_external(
        &mut self,
        member: Member,
        type_: &Typed,
        mark: Option<Class>,
        variadic: Option<u32>,
        stated: (luminus_terms::Polarities, Option<u8>, bool),
    ) {
        TypingForRules::typing_for_rules_mut(self)
            .write_external(member, type_, mark, variadic, stated)
    }

    // verdict.rs
    fn stated_action(&mut self, member: Member, reasons: &[Reason]) -> Result<(), Wrong> {
        TypingForRules::typing_for_rules_mut(self).stated_action(member, reasons)
    }

    // writes.rs
    fn stated_value(
        &mut self,
        value: Value,
        type_: Value,
        naming: &[(crate::value::Local, luminus_terms::BinderLevel)],
    ) -> Result<Term, Refusal> {
        TypingForRules::typing_for_rules_mut(self).stated_value(value, type_, naming)
    }
    fn member_site(&mut self, target: Import) -> Result<Option<luminus_terms::Site>, Wrong> {
        TypingForRules::typing_for_rules_mut(self).member_site(target)
    }
    fn unknown_here(&mut self, type_: Value) -> Result<(Unknown, Term), Wrong> {
        TypingForRules::typing_for_rules_mut(self).unknown_here(type_)
    }
    fn written_read(&mut self, term: Term, environment: Environment) -> Result<(), Wrong> {
        TypingForRules::typing_for_rules_mut(self).written_read(term, environment)
    }
    fn type_fitted(
        &mut self,
        value: Value,
        found: Value,
        binder: Value,
        waits: &mut Waits,
    ) -> Result<(), Refusal> {
        TypingForRules::typing_for_rules_mut(self).type_fitted(value, found, binder, waits)
    }
}

impl<'s> TypingForRules<'s> for Typing<'s> {
    fn typing_for_rules(&self) -> &Typing<'s> {
        self
    }
    fn typing_for_rules_mut(&mut self) -> &mut Typing<'s> {
        self
    }
    fn new(below: CountLayer<'s>) -> Self {
        Typing::new(below)
    }
}
