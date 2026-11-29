//! The writer of a block in work: the builder, where only the rules write
//! a term, and the environment of the scope the next node stands in.
//!
//! Time: each node written is O(1) beside what its rule costs; freezing
//! is O(the nodes and the unknowns of the block). Space: the nodes of the
//! block in work.

use std::sync::Arc;

use luminus_terms::{
    Acts, Block, Branch, BranchForm, Class, Declaration, Depth, Form, FreezeError, Import, Known,
    Member, Name, Read, Site, Target, Term, TermBuilder, Unknown, Variable, Written,
};

use crate::rules::count::Driver;
use crate::rules::run::Wrong;
use crate::rules::typed::{Fresh, Typed};
use crate::rules::value::Environment;

/// The builder of the block in work, where only the rules write a term,
/// and the environment of the scope the next node stands in. Whoever
/// runs the rules holds it and reaches through it what writes no term:
/// names, imports, what a block states, and the frozen block.
pub struct Writer<'s> {
    pub(crate) builder: TermBuilder<'s>,
    environment: Environment,
    /// The mention the block states it read of each member it imports
    /// so, by its slot: an index of what the builder states.
    stated: luminus_structures::Map<Target, Term>,
    /// The members a statement that failed left (`fail`).
    failed: Vec<Member>,
}

/// What the rules ask of the writer of the block in work.
impl<'s> Writer<'s> {
    pub(crate) fn kind_unknown(&mut self) -> Unknown {
        self.builder.kind_unknown()
    }

    pub(crate) fn take_back(&mut self, unknown: Unknown) {
        self.builder.unsolve(unknown);
    }

    pub(crate) fn fill(&mut self, unknown: Unknown, value: Term) {
        self.builder.solve(unknown, value);
    }

    pub(crate) fn find_kind(&mut self, unknown: Unknown, kind: Option<luminus_terms::Kind>) {
        self.builder.find_kind(unknown, kind);
    }

    pub(crate) fn stand_back(&mut self, depth: Depth, environment: Environment) {
        self.builder.abandon(depth);
        self.environment = environment;
    }

    pub(crate) fn site(&mut self) -> Site {
        self.builder.site()
    }

    /// The node of a rule that is done: the one that exists, or the one
    /// written now.
    pub(crate) fn write(
        &mut self,
        node: Fresh,
        make: impl FnOnce(&mut TermBuilder<'_>) -> Term,
    ) -> Term {
        match node.existing() {
            Some((term, _)) => term,
            None => make(&mut self.builder),
        }
    }

    /// The environment a node stands in: the one it was read in, or the
    /// scope the writer stands in for a node to write.
    pub(crate) fn environment(&self, node: Fresh) -> Environment {
        node.existing()
            .map_or_else(|| self.environment_now(), |(_, environment)| environment)
    }

    pub(crate) fn write_branch(
        &mut self,
        names: &[(Variable, Option<Name>)],
        hypotheses: &[Term],
        body: Term,
    ) -> luminus_terms::Branch {
        self.builder.branch_with(names, hypotheses, body)
    }

    pub(crate) fn bind(&mut self, node: Fresh) -> Option<Variable> {
        node.existing().is_none().then(|| self.builder.bind())
    }

    pub(crate) fn stand_in(&mut self, node: Fresh, environment: Environment) {
        if node.existing().is_none() {
            self.environment = environment;
        }
    }

    /// A term written at `written`, as it stands where the writer stands:
    /// where it is the mention of a new unknown, the rule gives the
    /// unknown the term (`Check::give_part`).
    pub(crate) fn raise(&mut self, term: Term, written: Depth) -> (Term, Option<Unknown>) {
        self.builder.standing_here(term, written)
    }

    /// A term written at `written`, as it stands at `at` (`raise`); none
    /// where `at` does not stand between `written` and the writer.
    pub(crate) fn raise_to(
        &mut self,
        term: Term,
        written: Depth,
        at: Depth,
    ) -> Option<(Term, Option<Unknown>)> {
        self.builder.standing_at(term, written, at)
    }

    pub(crate) fn stated_read(&self, block: &'s Arc<Block>, member: Member) -> Option<Term> {
        let target = self.builder.slot(block, member)?;
        self.stated.get(&target).copied()
    }

    /// The lemma of a rule of computation, or a member of a role a rule
    /// asks for, as a mention at a site of its own where its block has
    /// levels: the rules read it where the block states it.
    pub(crate) fn state_read(
        &mut self,
        block: &'s Arc<Block>,
        member: Member,
        site: Option<Site>,
    ) -> Term {
        let target = self.builder.import(block, member);
        *self.stated.entry(target).or_insert_with(|| {
            let mention = self.builder.mention(target, site);
            self.builder.state_rule(mention);
            mention
        })
    }

    pub(crate) fn import_at(
        &mut self,
        block: &'s Arc<Block>,
        member: Member,
        site: Option<Site>,
    ) -> Target {
        let target = self.builder.import(block, member);
        if let (Target::Imported(import), Some(site)) = (target, site) {
            self.builder.mention_read_at(site, import);
        }
        target
    }
}

impl Default for Writer<'_> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'s> Writer<'s> {
    #[must_use]
    pub fn new() -> Self {
        Self::over(TermBuilder::new())
    }

    /// The writer of a block written by hand, as the rules' tests
    /// write one.
    #[must_use]
    pub fn over(builder: TermBuilder<'s>) -> Self {
        Self {
            builder,
            environment: Environment::EMPTY,
            stated: luminus_structures::Map::default(),
            failed: Vec::new(),
        }
    }

    /// Sets the binders open aside, and stands under `depth` binders no
    /// variable names: a walk taken up stands where it stood. O(1).
    pub(crate) fn detach(&mut self, depth: Depth) -> luminus_terms::Detached {
        self.builder.detach(depth)
    }

    /// Brings back the binders `detach` set aside, closing with no term
    /// any opened since. O(1).
    pub(crate) fn attach(&mut self, detached: luminus_terms::Detached) {
        self.builder.attach(detached);
    }

    /// The environment of the scope the next node stands in.
    #[must_use]
    pub fn environment_now(&self) -> Environment {
        self.environment
    }

    pub(crate) fn name(&mut self, text: &str) -> Name {
        self.builder.name(text)
    }

    pub(crate) fn reserve(&mut self) -> Member {
        self.builder.reserve()
    }

    pub(crate) fn import(&mut self, block: &'s Arc<Block>, member: Member) -> Target {
        self.builder.import(block, member)
    }

    #[must_use]
    pub fn imported(&self, import: Import) -> (&'s Arc<Block>, Member) {
        self.builder.imported(import)
    }

    /// The block of each member the block in work mentions, in the order
    /// first mentioned.
    pub fn imports(&self) -> impl Iterator<Item = &'s Arc<Block>> + '_ {
        self.builder.imports()
    }

    pub fn members(&self) -> impl Iterator<Item = Member> + use<> {
        self.builder.members()
    }

    /// The members a statement that failed left: none stands, and the
    /// block is not admitted while one is (`Check::failed`).
    #[must_use]
    pub(crate) fn failed(&self) -> &[Member] {
        &self.failed
    }

    pub(crate) fn state_gives_proof(&mut self, member: Member, gives_proof: bool) {
        self.builder.state_gives_proof(member, gives_proof);
    }

    pub(crate) fn state_budget(&mut self, member: Member, budget: std::num::NonZeroU64) {
        self.builder.state_budget(member, budget);
    }

    pub(crate) fn state_only_when_closed(&mut self, member: Member) {
        self.builder.state_only_when_closed(member);
    }

    /// States that a former declares a log (`TermBuilder::state_log`).
    pub(crate) fn state_log(&mut self, former: Member, log: luminus_terms::Log) {
        self.builder.state_log(former, log);
    }

    pub(crate) fn state_known(&mut self, member: Member, known: Option<Known>) {
        self.builder.state_known(member, known);
    }

    pub(crate) fn close_cycle(&mut self, cycle: &[luminus_terms::Ending<'_>]) {
        self.builder.close_cycle(cycle);
    }

    /// Declares a member ahead of its body, of a type a rule typed.
    pub(crate) fn declare(&mut self, member: Member, type_: &Typed) {
        self.builder.declare_ahead(member, type_.term);
    }

    /// The body of a member declared ahead, a term a rule typed; or the
    /// new body of a definition, at its type (`TermBuilder::rewrite_body`).
    pub(crate) fn define(&mut self, member: Member, body: &Typed) {
        match self.builder.declaration(member) {
            Some(Declaration::Declared { type_ }) => self.builder.define(member, type_, body.term),
            _ => self.builder.rewrite_body(member, body.term),
        }
    }

    /// A member declared with no body, of a type a rule typed, held as a
    /// mark says, with the polarity of each binder and the binder of its
    /// depth where it is a former.
    pub(crate) fn external(
        &mut self,
        member: Member,
        type_: &Typed,
        mark: Option<Class>,
        variadic: Option<u32>,
        (polarities, depth): (luminus_terms::Polarities, Option<u8>),
    ) {
        self.builder
            .external_held(member, type_.term, mark, variadic, polarities, depth);
    }

    /// A member a statement that failed left: one declared ahead keeps
    /// its type, and a definition its type with no body, each assumed;
    /// one with no type, or `closed`, is declared of the tuple type of no
    /// field, which is closed. It is the recovery after an error, and the
    /// block is not admitted.
    pub(crate) fn fail(&mut self, member: Member, closed: bool) {
        if !self.failed.contains(&member) {
            self.failed.push(member);
        }
        match self.builder.declaration(member) {
            Some(Declaration::Declared { type_ }) if !closed => {
                self.builder.external(member, type_);
            }
            Some(Declaration::Definition { .. }) => self.builder.assume(member),
            Some(Declaration::Declared { .. }) | None => {
                let nothing = self.builder.tuple_type(&[]);
                self.builder.external(member, nothing);
            }
            Some(_) => {}
        }
    }

    /// A former, of a type a rule typed, with `parameters` parameters
    /// and the bytes of the tag an attribute fixes.
    pub(crate) fn former(
        &mut self,
        member: Member,
        type_: &Typed,
        parameters: u32,
        tag: Option<luminus_terms::TagWidth>,
    ) {
        self.builder.former(member, type_.term, parameters, tag);
    }

    /// A constructor of a former, of a type a rule typed.
    pub(crate) fn constructor(&mut self, member: Member, former: Member, type_: &Typed) {
        self.builder.constructor(member, former, type_.term);
    }

    pub(crate) fn set_acts(&mut self, member: Member, acts: Acts) {
        self.builder.set_acts(member, acts);
    }

    /// The binders open.
    #[must_use]
    pub fn depth(&self) -> Depth {
        self.builder.depth()
    }

    /// The binders that were open when an unknown was made.
    #[must_use]
    pub fn unknown_depth(&self, unknown: Unknown) -> Depth {
        self.builder.unknown_depth(unknown)
    }

    #[must_use]
    pub fn kind_found(&self, unknown: Unknown) -> Option<luminus_terms::Kind> {
        self.builder.kind_found(unknown)
    }

    /// The block a group of members would be set apart in
    /// (`TermBuilder::freeze_group`).
    ///
    /// # Errors
    ///
    /// As `TermBuilder::freeze_group`.
    pub(crate) fn freeze_group(
        &self,
        group: &[Member],
        before: &[(&[Member], &std::sync::Arc<Block>)],
    ) -> Result<(Block, Vec<Option<Site>>), FreezeError> {
        self.builder.freeze_group(group, before)
    }
}

/// A writer is read as its builder: evaluation reads the block in work
/// through it (`luminus_values`), and only the rules write through the
/// writer.
impl<'s> std::ops::Deref for Writer<'s> {
    type Target = TermBuilder<'s>;

    fn deref(&self) -> &TermBuilder<'s> {
        &self.builder
    }
}

impl<'s> luminus_terms::Imports<'s> for Writer<'s> {
    fn imported(&self, import: Import) -> (&'s Arc<Block>, Member) {
        self.builder.imported(import)
    }
}

impl Read for Writer<'_> {
    type Unknown = Unknown;

    fn solution(&self, unknown: Unknown) -> Option<Term> {
        self.builder.solution(unknown)
    }

    fn form(&self, term: Term) -> Form<'_, Unknown> {
        self.builder.form(term)
    }

    fn branch_form(&self, branch: Branch) -> BranchForm<'_> {
        self.builder.branch_form(branch)
    }

    fn text(&self, name: Name) -> &str {
        self.builder.text(name)
    }

    fn free_range(&self, term: Term) -> Depth {
        self.builder.free_range(term)
    }

    fn tag(&self, term: Term) -> luminus_terms::Tag {
        self.builder.tag(term)
    }

    fn declaration(&self, member: Member) -> Option<Declaration> {
        self.builder.declaration(member)
    }

    fn constructors(&self, former: Member) -> &[Member] {
        self.builder.constructors(former)
    }

    fn height(&self, member: Member) -> u32 {
        self.builder.height(member)
    }

    fn stated(&self, member: Member) -> Option<&luminus_terms::Stated> {
        self.builder.stated(member)
    }

    fn acts(&self, member: Member) -> Option<luminus_terms::Acts> {
        self.builder.acts(member)
    }

    fn written(&self, member: Member) -> Option<Written> {
        self.builder.written(member)
    }

    fn of_site(&self, site: Site) -> luminus_terms::OfSite {
        self.builder.of_site(site)
    }

    fn defined(&self, site: Site) -> Option<&[luminus_terms::Atom]> {
        self.builder.defined(site)
    }
}

/// Why the block in work does not freeze (`Check::freeze`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NotFrozen {
    /// An entry is still open.
    Open,
    /// What the builder refuses.
    Refused(FreezeError),
}

impl<'s> crate::rules::check::Check<'s> {
    /// The writer of the block in work, read: what it declares and
    /// states, and where it stands. Whoever runs the rules writes
    /// through them alone.
    pub fn writer(&self) -> &Writer<'s> {
        &self.work
    }

    /// A name of the block in work, which the terms its rules write
    /// read: no statement of the theory.
    pub fn name(&mut self, text: &str) -> Name {
        self.work.name(text)
    }

    /// A new member of the block in work, with no declaration: no
    /// statement until a rule declares it, and the block freezes only
    /// with each member declared.
    pub fn reserve_member(&mut self) -> Member {
        self.work.reserve()
    }

    /// A mention of a member of another block, through the table of
    /// imports of the block in work: whether that block stood is held
    /// where the block is admitted (`Admissions`).
    pub fn import(&mut self, block: &'s Arc<Block>, member: Member) -> Target {
        self.work.import(block, member)
    }

    /// Stands where an entry was made, the driver's `inside`: the writer
    /// in the entry's scope, under the binders open there and no other,
    /// and the refinement it was made under in force; then everything as
    /// it was, on every path. So work kept with an entry, a walk that
    /// waited on it or a stage that fills it, is taken up where the
    /// entry stands, and a driver puts no other scope and no other
    /// refinement in force. O(the refinements between the two, both
    /// ways) beside `inside`.
    ///
    /// # Errors
    ///
    /// `Given::NotOpen` where it is no entry of a type, and nothing is
    /// run.
    pub fn in_scope_of<D: Driver<'s>, T>(
        driver: &mut D,
        unknown: Unknown,
        inside: impl FnOnce(&mut D) -> T,
    ) -> Result<T, crate::rules::run::Wrong> {
        let check = driver.check();
        let (Some(environment), Some(refined)) = (
            check.entries.environment(unknown),
            check.entries.refinement(unknown),
        ) else {
            return Err(crate::rules::run::Wrong::Given(
                crate::rules::run::Given::NotOpen,
            ));
        };
        let depth = check.work.builder.unknown_depth(unknown);
        Ok(Self::standing_in(
            driver,
            (depth, environment, refined),
            inside,
        ))
    }

    /// Stands at the top of the block, the driver's `inside`: no binder
    /// open, no local in scope and no refinement in force, as a member
    /// written there; then everything as it was, on every path. O(the
    /// refinements in force, both ways) beside `inside`.
    pub fn at_top<D: Driver<'s>, T>(driver: &mut D, inside: impl FnOnce(&mut D) -> T) -> T {
        Self::standing_in(driver, (Depth::OUTERMOST, Environment::EMPTY, None), inside)
    }

    fn standing_in<D: Driver<'s>, T>(
        driver: &mut D,
        (depth, environment, refined): (
            Depth,
            Environment,
            Option<crate::rules::value::Refinement>,
        ),
        inside: impl FnOnce(&mut D) -> T,
    ) -> T {
        let check = driver.check();
        let from = (check.work.environment_now(), check.refinement());
        let detached = check.work.detach(depth);
        check.work.stand_in(Fresh::NEW, environment);
        check.refine_to(refined);
        let opened = check.bracket_opens();
        let answer = inside(driver);
        let check = driver.check();
        check.bracket_closes(opened);
        // The binders open around are brought back whatever an attempt
        // inside took back, as the writer stood before.
        check.work.attach(detached);
        check.work.stand_in(Fresh::NEW, from.0);
        check.refine_to(from.1);
        answer
    }

    /// Starts a statement of the block: the binders a statement that
    /// failed left open are given up, and the writer stands at the top,
    /// with no refinement in force. Inside a bracket, where a rule is in
    /// work, it gives up nothing, and the check stands in a bracket from
    /// then on, so it ends no statement and is admitted nowhere
    /// (`bracket_open`). O(the refinements in force).
    pub fn statement_starts(&mut self) {
        if self.bracket_open() {
            self.replaced = true;
            return;
        }
        // What a statement that failed left open is given up with it.
        self.count.begun.clear();
        drop(self.work.detach(Depth::OUTERMOST));
        self.work.stand_in(Fresh::NEW, Environment::EMPTY);
        self.refine_to(None);
    }

    /// Declares a member reserved ahead of its body, of a type a rule
    /// typed.
    ///
    /// # Errors
    ///
    /// `Malformed` where the member is declared already, or the part is
    /// no type.
    pub fn declare(&mut self, member: Member, type_: &Typed) -> Result<(), Wrong> {
        self.is_type_of_member(member, type_)?;
        self.work.declare(member, type_);
        Ok(())
    }

    /// Declares a member with no body, of a type a rule typed, held as a
    /// mark says (`Declaration::External`): what it states is trusted,
    /// as `extern` is the trust boundary.
    ///
    /// # Errors
    ///
    /// `Malformed` where the member is declared already, or the part is
    /// no type.
    pub fn declare_external(
        &mut self,
        member: Member,
        type_: &Typed,
        mark: Option<luminus_terms::Class>,
        variadic: Option<u32>,
        polarities: (luminus_terms::Polarities, Option<u8>),
    ) -> Result<(), Wrong> {
        self.is_type_of_member(member, type_)?;
        self.work
            .external(member, type_, mark, variadic, polarities);
        Ok(())
    }

    /// Whether a part can be the type of a member declared now: the
    /// member has no declaration, and the part is of a sort. O(1).
    fn is_type_of_member(&mut self, member: Member, type_: &Typed) -> Result<(), Wrong> {
        if self.work.declaration(member).is_some() {
            return Err(Wrong::Malformed);
        }
        self.alive(type_.made.attempt)?;
        // A type made under a refinement is a type there alone.
        if !self.in_force(type_.made.refined) {
            return Err(Wrong::Misplaced);
        }
        match self.weak_head(type_.type_())? {
            crate::rules::value::Value::Sort(..) => Ok(()),
            _ => Err(Wrong::Malformed),
        }
    }

    /// A member a statement that failed left (`Writer::fail`): it stays
    /// with its type, or of a closed type, so that what mentions it is
    /// still checked, and the block is not admitted.
    pub fn failed(&mut self, member: Member) {
        self.work.fail(member, false);
    }

    /// States whether a definition is an action, as the driver found it
    /// from the reasons the rules logged: held, where the block ends,
    /// against those reasons (`ends.rs`, `stated_action`).
    pub fn state_acts(&mut self, member: Member, acts: luminus_terms::Acts) {
        self.work.set_acts(member, acts);
    }

    /// States that a cycle of calls is whole and how each of its
    /// definitions ends, as the driver found it: from here on each
    /// unfolds. Held, where the block ends, against the mentions and the
    /// places the rules logged (`ends.rs`, `stated_termination`,
    /// `stated_holds`). What was found while its definitions did not
    /// unfold may be found otherwise now: the rules stand at another
    /// position (`position_moved`).
    pub fn close_cycle(&mut self, cycle: &[luminus_terms::Ending<'_>]) {
        self.work.close_cycle(cycle);
        self.position_moved();
    }

    /// States the `n` of `budget(n)` a member is checked within: a
    /// limit, which only refuses.
    pub fn state_budget(&mut self, member: Member, budget: std::num::NonZeroU64) {
        self.work.state_budget(member, budget);
    }

    /// States that a definition unfolds only where its arguments are
    /// closed (`#[unfolds_only_when_closed]`): it unfolds in fewer places,
    /// and conversion decides less, never otherwise.
    pub fn state_only_when_closed(&mut self, member: Member) {
        self.work.state_only_when_closed(member);
    }

    /// States that a former declares a log at a binder
    /// (`TermBuilder::state_log`), which whoever searches for a proof
    /// reads: no statement a rule reads.
    pub fn state_log(&mut self, former: Member, log: luminus_terms::Log) {
        self.work.state_log(former, log);
    }

    /// States that a member is a name the rules know, or none, and holds
    /// it at once (`stated_known`): one refused is stated none.
    ///
    /// # Errors
    ///
    /// What `stated_known` refuses.
    pub fn state_known(
        &mut self,
        member: Member,
        known: Option<Known>,
    ) -> Result<(), crate::rules::run::Refusal> {
        self.work.state_known(member, known);
        let held = self.stated_known(member);
        if held.is_err() {
            self.work.state_known(member, None);
        }
        held
    }

    /// Gives up every entry still open, for a block that failed: nothing
    /// will give one a value, and no term the block keeps holds one, so
    /// the block freezes (`freeze`). O(the unknowns of the block).
    pub(crate) fn give_up_open(&mut self) {
        let open: Vec<Unknown> = self
            .work
            .builder
            .unsolved()
            .filter(|&unknown| {
                matches!(
                    self.entries.row(unknown),
                    crate::rules::entries::Entry::Of { .. }
                )
            })
            .collect();
        for unknown in open {
            self.entries.give_up(unknown);
        }
    }

    /// Ends the check and freezes the block in work, with groups of
    /// members set apart in blocks of their own
    /// (`TermBuilder::freeze_apart`): the value of each entry is written
    /// where the entry stood. `apart` holds each group that may be set
    /// apart with the block that is it, shared already; the answer says
    /// which were, by their place there, in the order set apart. Gives
    /// back the region, for the next check. This is the one way the
    /// writer leaves a check.
    ///
    /// # Errors
    ///
    /// `NotFrozen::Open` where an entry is still open, which a block that
    /// stands may not leave and a block that failed gives up first
    /// (`give_up_open`), and what the builder refuses.
    pub(crate) fn freeze(
        self,
        apart: &[(Vec<Member>, Arc<Block>)],
    ) -> (
        Result<(luminus_terms::Apart, Vec<usize>), NotFrozen>,
        crate::rules::value::Region,
    ) {
        let open = self.entries_open();
        let (writer, region) = self.finish();
        let groups: Vec<Vec<Member>> = apart.iter().map(|(group, _)| group.clone()).collect();
        let mut set_apart = Vec::new();
        let frozen = match open {
            0 => writer
                .builder
                .freeze_apart(&groups, |group, _, _| {
                    let at = apart
                        .iter()
                        .position(|(members, _)| members.as_slice() == group)
                        .expect("a group set apart is one of those given");
                    set_apart.push(at);
                    Arc::clone(&apart[at].1)
                })
                .map_err(NotFrozen::Refused),
            _ => Err(NotFrozen::Open),
        };
        (frozen.map(|frozen| (frozen, set_apart)), region)
    }

    /// Makes the row of an unknown of a block written by hand, which the
    /// builder made before the check: an open entry of `type_`, a value
    /// of the scope of no binder. Every unknown the check's writer makes
    /// has its row from its maker (`unknown_here`, `unknown_beside`, the
    /// raise). O(1).
    ///
    /// # Errors
    ///
    /// `Malformed` where the unknown has a row already or was made under
    /// a binder.
    pub fn declare_entry(
        &mut self,
        unknown: Unknown,
        type_: crate::rules::value::Value,
    ) -> Result<(), crate::rules::run::Wrong> {
        let made = self.entries.row(unknown);
        if !matches!(made, crate::rules::entries::Entry::GivenUp)
            || self.work.builder.unknown_depth(unknown) != Depth::OUTERMOST
            || unknown.index() < self.entries.len()
        {
            return Err(crate::rules::run::Wrong::Malformed);
        }
        self.entry_made(unknown, type_, (Environment::EMPTY, None))
    }
}
