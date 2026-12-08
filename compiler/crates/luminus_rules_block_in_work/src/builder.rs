//! The writer of a block in work: the builder, where only the rules write
//! a term, and the environment of the scope the next node stands in.
//!
//! Time: each node written is O(1) beside what its rule costs; freezing
//! is O(the nodes and the unknowns of the block). Space: the nodes of the
//! block in work.

use std::sync::Arc;

use luminus_terms::{
    Acts, Block, Branch, BranchForm, Checkable, Declaration, Depth, Form, FreezeError, Import,
    Inferable, Known, Member, Name, Read, Site, Target, Term, TermBuilder, Unknown, Variable,
    Written,
};

use crate::value::Environment;

/// The builder of the block in work, where only the rules write a term,
/// and the environment of the scope the next node stands in. Whoever
/// runs the rules holds it and reaches through it what writes no term:
/// names, imports, what a block states, and the frozen block.
pub struct Writer<'s> {
    pub builder: TermBuilder<'s>,
    environment: Environment,
    /// The mention the block states it read of each member it imports
    /// so, by its slot: an index of what the builder states.
    // tidy(table): no answer: the mention the block states it read of each member it imports, by
    // its slot: an index of what the builder states
    stated: luminus_structures::Map<Target, Term>,
    /// The members a statement that failed left (`fail`).
    failed: Vec<Member>,
}

/// What the rules ask of the writer of the block in work.
impl<'s> Writer<'s> {
    pub fn kind_unknown(&mut self) -> Unknown {
        self.builder.kind_unknown()
    }

    pub(crate) fn take_back(&mut self, unknown: Unknown) {
        self.builder.unsolve(unknown);
    }

    pub fn fill(&mut self, unknown: Unknown, value: Inferable) {
        self.builder.solve(unknown, value);
    }

    pub fn find_kind(&mut self, unknown: Unknown, kind: Option<luminus_terms::Kind>) {
        self.builder.find_kind(unknown, kind);
    }

    pub(crate) fn stand_back(&mut self, depth: Depth, environment: Environment) {
        self.builder.abandon(depth);
        self.environment = environment;
    }

    pub fn site(&mut self) -> Site {
        self.builder.site()
    }

    /// The node of a rule that is done: the one that exists, or the one
    /// written now.
    // tidy(handed_code): the rules writing a node of their own: a driver has the writer only by a
    // shared reference (`Check::writer`), since only the rules make one (`new_work`), so it cannot
    // call this
    pub fn write(&mut self, node: Fresh, make: impl FnOnce(&mut TermBuilder<'_>) -> Term) -> Term {
        match node.existing() {
            Some((term, _)) => term,
            None => make(&mut self.builder),
        }
    }

    /// The environment a node stands in: the one it was read in, or the
    /// scope the writer stands in for a node to write.
    pub fn environment(&self, node: Fresh) -> Environment {
        node.existing()
            .map_or_else(|| self.environment_now(), |(_, environment)| environment)
    }

    // tidy(decides branch_with): the node of a branch a rule writes, the hypotheses it asked
    pub fn write_branch(
        &mut self,
        names: &[(Variable, Option<Name>)],
        hypotheses: &[Term],
        body: Term,
    ) -> luminus_terms::Branch {
        self.builder.branch_with(names, hypotheses, body)
    }

    pub fn bind(&mut self, node: Fresh) -> Option<Variable> {
        node.existing().is_none().then(|| self.builder.bind())
    }

    /// Opens a binder of a node to write: a name a statement of a
    /// sequence binds, which the statement carries.
    pub fn bind_new(&mut self) -> Variable {
        self.builder.bind()
    }

    pub fn stand_in(&mut self, node: Fresh, environment: Environment) {
        if node.existing().is_none() {
            self.environment = environment;
        }
    }

    /// A term written at `written`, as it stands where the writer stands,
    /// of its class: where it is the mention of a new unknown, solved to
    /// the term as it is made, the rule makes the unknown's row
    /// (`Check::give_part`).
    pub fn raise<C: Checkable>(&mut self, term: C, written: Depth) -> (C, Option<Unknown>) {
        self.builder.standing_here(term, written)
    }

    /// A term written at `written`, as it stands at `at` (`raise`); none
    /// where `at` does not stand between `written` and the writer.
    pub fn raise_to<C: Checkable>(
        &mut self,
        term: C,
        written: Depth,
        at: Depth,
    ) -> Option<(C, Option<Unknown>)> {
        self.builder.standing_at(term, written, at)
    }

    pub fn stated_read(&self, block: &'s Arc<Block>, member: Member) -> Option<Term> {
        let target = self.builder.slot(block, member)?;
        self.stated.get(&target).copied()
    }

    /// The lemma of a rule of computation, or a member of a role a rule
    /// asks for, as a mention at a site of its own where its block has
    /// levels: the rules read it where the block states it.
    pub fn state_read(
        &mut self,
        block: &'s Arc<Block>,
        member: Member,
        site: Option<Site>,
    ) -> Term {
        let target = self.builder.import(block, member);
        *self.stated.entry(target).or_insert_with(|| {
            let mention = self.builder.mention(target, site);
            self.builder.state_rule(mention);
            mention.term()
        })
    }

    pub fn import_at(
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

impl<'s> Writer<'s> {
    /// The writer of a block written by hand, as the rules' tests
    /// write one (`work_over`); a check makes its own over a new
    /// builder (`new_work`), so whoever drives the rules has no writer
    /// but the one a check lends it to read.
    #[must_use]
    pub(crate) fn over(builder: TermBuilder<'s>) -> Self {
        Self {
            builder,
            environment: Environment::EMPTY,
            stated: luminus_structures::Map::default(),
            failed: Vec::new(),
        }
    }

    /// Sets the binders open aside, and stands under `depth` binders no
    /// variable names: a walk taken up stands where it stood. O(1).
    pub fn detach(&mut self, depth: Depth) -> luminus_terms::Detached {
        self.builder.detach(depth)
    }

    /// Sets the binders open aside and stands under those the scope of
    /// an unknown was made under: a walk taken up where the unknown
    /// stands. O(1).
    pub fn detach_into(&mut self, unknown: luminus_terms::Unknown) -> luminus_terms::Detached {
        self.builder.detach_into(unknown)
    }

    /// Brings back the binders `detach` set aside, closing with no term
    /// any opened since. O(1).
    pub fn attach(&mut self, detached: luminus_terms::Detached) {
        self.builder.attach(detached);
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
    pub fn failed(&self) -> &[Member] {
        &self.failed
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

    pub fn state_names_no_value(&mut self, member: Member) {
        self.builder.state_names_no_value(member);
    }

    /// States that a former declares a log (`TermBuilder::state_log`).
    pub fn state_log(&mut self, former: Member, log: luminus_terms::Log) {
        self.builder.state_log(former, log);
    }

    pub fn state_known(&mut self, member: Member, known: Option<Known>) {
        self.builder.state_known(member, known);
    }

    pub fn close_cycle(&mut self, cycle: &[luminus_terms::Ending<'_>]) {
        self.builder.close_cycle(cycle);
    }

    /// A member a statement that failed left: one declared ahead keeps
    /// its type, and a definition its type with no body, each assumed;
    /// one with no type, `closed`, or whose declared type still reaches
    /// an unknown its value was to fill, is declared of the tuple type of
    /// no field, which is closed. It is the recovery after an error, and
    /// the block is not admitted. What it is left as: where it has no
    /// type, what mentions it is not checked. Each holds the evidence
    /// that it failed (`Failed`), which a reader of its value takes.
    pub fn fail(&mut self, member: Member, closed: bool) -> FailedMember {
        if !self.failed.contains(&member) {
            self.failed.push(member);
        }
        match self.builder.declaration(member) {
            Some(Declaration::Declared { type_ })
                if !closed && !self.builder.reaches_unsolved(type_) =>
            {
                self.builder.fail(member, type_);
                FailedMember::KeepsItsType
            }
            Some(Declaration::Definition { type_, .. }) => {
                self.builder.fail(member, type_);
                FailedMember::KeepsItsType
            }
            Some(Declaration::Declared { .. }) | None => {
                let nothing = self.builder.tuple_type(&[]);
                self.builder.fail(member, nothing);
                FailedMember::HasNoType
            }
            Some(_) => FailedMember::KeepsItsType,
        }
    }

    pub fn set_acts(&mut self, member: Member, acts: Acts) {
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
    pub fn freeze_group(
        &self,
        group: &[Member],
        before: &[(&[Member], &std::sync::Arc<Block>)],
    ) -> Result<(Block, Vec<Option<Site>>, luminus_terms::Reached), FreezeError> {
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

/// The node of a rule: one to write where the writer stands now
/// (`Fresh::NEW`), or the term the driver of a finished term read and its
/// environment.
#[derive(Clone, Copy, Debug, Default)]
pub struct Fresh(Option<(Term, Environment)>);

impl Fresh {
    /// A node to write, in the environment the writer stands in.
    pub const NEW: Self = Self(None);

    /// The node of a term the driver of a finished term read.
    pub fn read(term: Term, environment: Environment) -> Self {
        Self(Some((term, environment)))
    }

    /// The term and the environment of a node that exists, as the
    /// driver of a finished term read it; none for a node to write.
    pub fn existing(self) -> Option<(Term, Environment)> {
        self.0
    }
}

/// What a member a statement that failed is left as (`Writer::fail`).
#[must_use = "what mentions a member left with no type is not checked"]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FailedMember {
    /// It keeps the type it was declared at, assumed, so what mentions it
    /// is still checked.
    KeepsItsType,
    /// It has no type of its own: what mentions it is not checked.
    HasNoType,
}

impl FailedMember {
    /// What a name of the member stands for: the member where it keeps
    /// its type, nothing where it has none.
    pub fn named(self, member: Member) -> Option<Member> {
        match self {
            Self::KeepsItsType => Some(member),
            Self::HasNoType => None,
        }
    }
}
