//! The writer of a block in work: the builder, where only the rules write
//! a term, and the environment of the scope the next node stands in. A
//! check of a finished block has `Frozen` in its place (`typed.rs`).
//!
//! Time: each node written is O(1) beside what its rule costs; freezing
//! is O(the nodes and the unknowns of the block). Space: the nodes of the
//! block in work.

use std::sync::Arc;

use luminus_terms::{
    Acts, Block, Branch, BranchForm, Class, Declaration, Form, FreezeError, Import, Known, Member,
    Name, Read, Site, Target, Term, TermBuilder, Unknown, Variable, Written,
};

use crate::rules::typed::{Typed, Work, sealed};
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
}

impl sealed::Sealed for Writer<'_> {}

/// The node of a rule run by a writer: one to write, where it stands now
/// (`Fresh::NEW`), or one the kernel's driver read again.
#[derive(Clone, Copy, Debug, Default)]
pub struct Fresh(Option<(Term, Environment)>);

impl Fresh {
    /// A node to write, in the environment the writer stands in.
    pub const NEW: Self = Self(None);
}

impl<'s> Work<'s> for Writer<'s> {
    fn tries(&self) -> Option<&'s crate::rules::tries::Trying> {
        None
    }

    fn kind_unknown(&mut self) -> Option<Unknown> {
        Some(self.builder.kind_unknown())
    }

    type Node = Fresh;
    const WRITES: bool = true;

    fn take_back(&mut self, unknown: Unknown) {
        self.builder.unsolve(unknown);
    }

    fn fill(&mut self, unknown: Unknown, value: Term) {
        self.builder.solve(unknown, value);
    }

    fn find_kind(&mut self, unknown: Unknown, kind: Option<luminus_terms::Kind>) {
        self.builder.find_kind(unknown, kind);
    }

    fn kind_found(&self, unknown: Unknown) -> Option<luminus_terms::Kind> {
        self.builder.kind_found(unknown)
    }

    fn unknown_depth(&self, unknown: Unknown) -> u32 {
        self.builder.unknown_depth(unknown)
    }

    fn environment_now(&self) -> Environment {
        self.environment
    }

    fn stand_back(&mut self, depth: u32, environment: Environment) {
        self.builder.abandon(depth);
        self.environment = environment;
    }

    fn fresh() -> Option<Fresh> {
        Some(Fresh::NEW)
    }

    fn existing(node: Fresh) -> Option<(Term, Environment)> {
        node.0
    }

    fn site(&mut self) -> Option<Site> {
        Some(self.builder.site())
    }

    fn read(term: Term, environment: Environment) -> Fresh {
        Fresh(Some((term, environment)))
    }

    fn write(&mut self, node: Fresh, make: impl FnOnce(&mut TermBuilder<'_>) -> Term) -> Term {
        match node.0 {
            Some((term, _)) => term,
            None => make(&mut self.builder),
        }
    }

    fn environment(&self, node: Fresh) -> Environment {
        node.0
            .map_or(self.environment, |(_, environment)| environment)
    }

    fn depth(&self) -> u32 {
        self.builder.depth()
    }

    fn kind(kind: luminus_terms::Kinded<Unknown>) -> luminus_terms::Kinded<Unknown> {
        kind
    }

    fn write_branch(
        &mut self,
        names: &[(Variable, Option<Name>)],
        hypotheses: &[Term],
        body: Term,
    ) -> luminus_terms::Branch {
        self.builder.branch_with(names, hypotheses, body)
    }

    fn bind(&mut self, node: Fresh) -> Option<Variable> {
        node.0.is_none().then(|| self.builder.bind())
    }

    fn stand_in(&mut self, node: Fresh, environment: Environment) {
        if node.0.is_none() {
            self.environment = environment;
        }
    }

    fn raise(&mut self, term: Term, depth: u32) -> (Term, Option<Unknown>) {
        if self.builder.depth() == depth || self.builder.free_range(term) == 0 {
            return (term, None);
        }
        // An unknown of that depth, which the rule gives the term
        // (`Check::give_part`): freezing raises it by the binders opened
        // between (`luminus_terms`, `block.rs`).
        let detached = self.builder.detach(depth);
        let (unknown, _) = self.builder.unknown();
        self.builder.attach(detached);
        (self.builder.unknown_mention(unknown), Some(unknown))
    }

    fn raise_to(&mut self, term: Term, from: u32, to: u32) -> Option<(Term, Option<Unknown>)> {
        if from > to || to > self.builder.depth() {
            return None;
        }
        let outer = self.builder.detach(to);
        let raised = self.raise(term, from);
        self.builder.attach(outer);
        Some(raised)
    }

    fn stated_read(&self, block: &'s Arc<Block>, member: Member) -> Option<Term> {
        let target = self.builder.slot(block, member)?;
        self.stated.get(&target).copied()
    }

    /// The lemma of a rule of computation, or a member of a role a rule
    /// asks for, as a mention at a site of its own where its block has
    /// levels: the kernel reads it where the block states it.
    fn state_read(
        &mut self,
        block: &'s Arc<Block>,
        member: Member,
        site: Option<Site>,
    ) -> Option<Term> {
        let target = self.builder.import(block, member);
        let mention = *self.stated.entry(target).or_insert_with(|| {
            let mention = self.builder.mention(target, site);
            self.builder.state_rule(mention);
            mention
        });
        Some(mention)
    }

    fn import_at(
        &mut self,
        block: &'s Arc<Block>,
        member: Member,
        site: Option<Site>,
    ) -> Option<Target> {
        let target = self.builder.import(block, member);
        if let (Target::Imported(import), Some(site)) = (target, site) {
            self.builder.mention_read_at(site, import);
        }
        Some(target)
    }
}

impl crate::rules::run::Unknowns for Unknown {
    type Work<'s> = Writer<'s>;

    fn written_back<'s, R: crate::rules::run::Run<'s, Unknown = Unknown>>(
        check: &mut crate::rules::check::Check<'s, R>,
        value: crate::rules::value::Value<Unknown>,
        type_: crate::rules::value::Value<Unknown>,
        naming: &[(crate::rules::value::Local<Unknown>, u32)],
    ) -> Result<Term, crate::rules::run::Refusal<Unknown>> {
        check.stated_value(value, type_, naming)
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

    /// The writer of a block written by hand, as the kernel's tests
    /// write one.
    #[must_use]
    pub fn over(builder: TermBuilder<'s>) -> Self {
        Self {
            builder,
            environment: Environment::EMPTY,
            stated: luminus_structures::Map::default(),
        }
    }

    /// Sets the binders open aside, and stands under `depth` binders no
    /// variable names: a walk taken up stands where it stood. O(1).
    pub fn detach(&mut self, depth: u32) -> luminus_terms::Detached {
        self.builder.detach(depth)
    }

    /// Brings back the binders `detach` set aside, closing with no term
    /// any opened since. O(1).
    pub fn attach(&mut self, detached: luminus_terms::Detached) {
        self.builder.attach(detached);
    }

    /// Closes, with no term, every binder opened past `depth`: what was
    /// being written under them is given up.
    pub fn abandon(&mut self, depth: u32) {
        self.builder.abandon(depth);
    }

    /// The environment of the scope the next node stands in.
    #[must_use]
    pub fn environment_now(&self) -> Environment {
        self.environment
    }

    pub fn name(&mut self, text: &str) -> Name {
        self.builder.name(text)
    }

    pub fn reserve(&mut self) -> Member {
        self.builder.reserve()
    }

    pub fn import(&mut self, block: &'s Arc<Block>, member: Member) -> Target {
        self.builder.import(block, member)
    }

    #[must_use]
    pub fn imported(&self, import: Import) -> (&'s Arc<Block>, Member) {
        self.builder.imported(import)
    }

    pub fn members(&self) -> impl Iterator<Item = Member> + use<> {
        self.builder.members()
    }

    pub fn state_gives_proof(&mut self, member: Member, gives_proof: bool) {
        self.builder.state_gives_proof(member, gives_proof);
    }

    pub fn state_budget(&mut self, member: Member, budget: std::num::NonZeroU64) {
        self.builder.state_budget(member, budget);
    }

    pub fn state_only_when_closed(&mut self, member: Member) {
        self.builder.state_only_when_closed(member);
    }

    pub fn state_known(&mut self, member: Member, known: Option<Known>) {
        self.builder.state_known(member, known);
    }

    pub fn close_cycle(&mut self, cycle: &[luminus_terms::Ending<'_>]) {
        self.builder.close_cycle(cycle);
    }

    /// Declares a member ahead of its body, of a type a rule typed.
    pub fn declare(&mut self, member: Member, type_: &Typed<Unknown>) {
        self.builder.declare_ahead(member, type_.term);
    }

    /// The body of a member declared ahead, a term a rule typed.
    ///
    /// # Panics
    ///
    /// Where the member is not declared ahead.
    pub fn define(&mut self, member: Member, body: &Typed<Unknown>) {
        let Some(Declaration::Declared { type_ }) = self.builder.declaration(member) else {
            panic!("a member is declared ahead before its body is given");
        };
        self.builder.define(member, type_, body.term);
    }

    /// A definition given a new body a rule typed, at its type
    /// (`TermBuilder::rewrite_body`).
    pub fn rewrite_body(&mut self, member: Member, body: &Typed<Unknown>) {
        self.builder.rewrite_body(member, body.term);
    }

    /// A member declared with no body, of a type a rule typed, held as a
    /// mark says, with the polarity of each binder and the binder of its
    /// depth where it is a former.
    pub fn external(
        &mut self,
        member: Member,
        type_: &Typed<Unknown>,
        mark: Option<Class>,
        variadic: Option<u32>,
        (polarities, depth): (luminus_terms::Polarities, Option<u8>),
    ) {
        self.builder
            .external_held(member, type_.term, mark, variadic, polarities, depth);
    }

    /// A member declared ahead whose body failed: it keeps its type, and
    /// is assumed. Nothing is written but the declaration.
    pub fn keep_declared(&mut self, member: Member) {
        if let Some(Declaration::Declared { type_ }) = self.builder.declaration(member) {
            self.builder.external(member, type_);
        }
    }

    /// A member that a statement which failed reserved and nothing
    /// mentions: declared of the tuple type of no field, which is closed.
    /// It is the recovery after an error, and the block is not shown to
    /// the kernel.
    pub fn failed(&mut self, member: Member) {
        let nothing = self.builder.tuple_type(&[]);
        self.builder.external(member, nothing);
    }

    /// A former, of a type a rule typed, with `parameters` parameters
    /// and the bytes of the tag an attribute fixes.
    pub fn former(
        &mut self,
        member: Member,
        type_: &Typed<Unknown>,
        parameters: u32,
        tag: Option<luminus_terms::TagWidth>,
    ) {
        self.builder.former(member, type_.term, parameters, tag);
    }

    /// A constructor of a former, of a type a rule typed.
    pub fn constructor(&mut self, member: Member, former: Member, type_: &Typed<Unknown>) {
        self.builder.constructor(member, former, type_.term);
    }

    /// A member of a cycle no list ends, assumed at its type.
    pub fn assume(&mut self, member: Member) {
        self.builder.assume(member);
    }

    #[must_use]
    pub fn clock(&self) -> u32 {
        self.builder.clock()
    }

    pub fn set_acts(&mut self, member: Member, acts: Acts) {
        self.builder.set_acts(member, acts);
    }

    /// How many binders are open.
    #[must_use]
    pub fn depth(&self) -> u32 {
        self.builder.depth()
    }

    /// How many binders were open when an unknown was made.
    #[must_use]
    pub fn unknown_depth(&self, unknown: Unknown) -> u32 {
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
    pub fn freeze_group(
        &self,
        group: &[Member],
        before: &[(&[Member], &std::sync::Arc<Block>)],
    ) -> Result<(Block, Vec<Option<Site>>), FreezeError> {
        self.builder.freeze_group(group, before)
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

    fn free_range(&self, term: Term) -> u32 {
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

impl<'s, R: crate::rules::run::Run<'s, Unknown = Unknown>> crate::rules::check::Check<'s, R> {
    /// The writer of the block in work, for what writes no term: names,
    /// imports, what a block states.
    pub fn writer(&self) -> &Writer<'s> {
        &self.work
    }

    /// The writer of the block in work, for what writes no term.
    pub fn writer_mut(&mut self) -> &mut Writer<'s> {
        &mut self.work
    }

    /// Gives up every entry still open, for a block that failed: nothing
    /// will give one a value, and no term the block keeps holds one, so
    /// the block freezes (`freeze`). O(the unknowns of the block).
    pub fn give_up_open(&mut self) {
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
    /// where the entry stood. Gives back who ran the rules and the region,
    /// for the next check. This is the one way the writer leaves a check.
    ///
    /// # Errors
    ///
    /// `NotFrozen::Open` where an entry is still open, which a block that
    /// stands may not leave and a block that failed gives up first
    /// (`give_up_open`), and what the builder refuses.
    pub fn freeze(
        self,
        groups: &[Vec<Member>],
        apart: impl FnMut(&[Member], Block, Vec<Option<Site>>) -> Arc<Block>,
    ) -> (
        Result<luminus_terms::Apart, NotFrozen>,
        R,
        crate::rules::value::Region<Unknown>,
    ) {
        let open = self.entries_open();
        let (run, writer, region) = self.finish();
        let frozen = match open {
            0 => writer
                .builder
                .freeze_apart(groups, apart)
                .map_err(NotFrozen::Refused),
            _ => Err(NotFrozen::Open),
        };
        (frozen, run, region)
    }

    /// Who runs the rules and the writer of the block in work, held side
    /// by side.
    pub fn run_and_writer(&mut self) -> (&mut R, &mut Writer<'s>) {
        (&mut self.run, &mut self.work)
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
        type_: crate::rules::value::Value<Unknown>,
    ) -> Result<(), crate::rules::run::Wrong> {
        let made = self.entries.row(unknown);
        if !matches!(made, crate::rules::entries::Entry::GivenUp)
            || self.work.builder.unknown_depth(unknown) != 0
            || unknown.index() < self.entries.len()
        {
            return Err(crate::rules::run::Wrong::Malformed);
        }
        self.entry_made(unknown, type_, Environment::EMPTY)
    }
}
