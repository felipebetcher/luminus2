//! A term that a rule typed, the type a rule asks of a part, and who
//! writes the node of a rule.
//!
//! **Only a rule makes a typed term.** `Typed` has no public constructor.
//! A rule takes its parts as `Typed`, reads their types and their values
//! itself, writes its node and answers a `Typed`. So the node written,
//! the type of each part and the value of each part are each said once,
//! by the rule, and a driver can tell a rule nothing it did not answer.
//! This is the certified term of the LCF provers (Isabelle's `cterm`,
//! which `Thm.apply` makes from two `cterm`s), with two differences the
//! language asks for: the rules run with unknowns, and a typed term is
//! true where it was made, so it carries that place.
//!
//! **Where a typed term was made** (`Made`) is three things. The
//! environment it is read in: its value is found there, by
//! `Check::value`, where it is read, so no driver evaluates a part in the
//! wrong scope. The binders open in the writer: a name bound in front of
//! a statement since opens one more, and the rule that writes the node
//! raises the part over it (`Check::here`), so nobody has to remember to.
//! And the position of the count of uses it was walked in: a rule takes a
//! part only in the position it entered for it, so a part walked where
//! nothing is counted cannot stand where its uses count, nor the other
//! way round. A part walked apart (`Check::apart`) carries its events,
//! and the rule that takes it places them where it stands.
//!
//! **Who writes.** A run of the rules is either a run that writes the
//! block in work, the elaborator's, or one that reads a finished block,
//! the kernel's (`Run::Writing`). The trait is sealed: `Writer` holds the
//! builder of the block and writes each node a rule makes, and `Reads`
//! answers the node the kernel's driver read, with no builder at all. So
//! `Kernel::admit` reaches no constructor of a term, by type, and the
//! constructors of terms are reached from outside this crate only through
//! the rules. A rule says what a node states that is a value it holds (the
//! type of a statement, a motive, the type of a hypothesis) through
//! `Check::stated`, which writes it back in one run and compares it with
//! what the node states in the other.
//!
//! Time and space: a typed term is a term, a value and its place, some
//! forty bytes, held on the stack of the walk; taking a part is O(1), and
//! raising it O(1).

use std::sync::Arc;

use luminus_terms::{
    Acts, Block, Branch, BranchForm, Class, Declaration, Form, FreezeError, Import, Known, Measure,
    Member, Name, Never, Read, Site, Target, Term, TermBuilder, Termination, Unknown, Variable,
    Written,
};

use crate::check::Check;
use crate::count::{Apart, Position};
use crate::run::Refusal;
use crate::run::{Run, Wrong};
use crate::value::{Environment, Value};

mod sealed {
    pub trait Sealed {}
}

/// Who writes the nodes the rules make: the builder of a block in work,
/// or nobody, for a run that reads a finished block. Sealed: `Writer` and
/// `Reads` are the only two.
pub trait Writing: sealed::Sealed {
    /// What an unknown is to it.
    type Unknown: Copy;

    /// What a rule is run over: a node to write, for a run that writes,
    /// and the term read and its environment, for one that reads.
    type Node: Copy;

    /// Whether the run writes the block: what only a writer does is not
    /// in a run that reads, not even as code.
    const WRITES: bool;

    /// The node of a term that exists, as the kernel's driver reads it.
    #[doc(hidden)]
    fn read(term: Term, environment: Environment) -> Self::Node;

    /// The node of a rule that is done: written, or the one read.
    #[doc(hidden)]
    fn write(&mut self, node: Self::Node, make: impl FnOnce(&mut TermBuilder) -> Term) -> Term;

    /// The environment a node stands in.
    #[doc(hidden)]
    fn environment(&self, node: Self::Node) -> Environment;

    /// A node to write, for a run that writes; none for one that reads.
    #[doc(hidden)]
    fn fresh() -> Option<Self::Node>;

    /// The term and the environment of a node that exists: the one the
    /// kernel's driver read. None for a node to write.
    #[doc(hidden)]
    fn existing(node: Self::Node) -> Option<(Term, Environment)>;

    /// A new site of the block in work, for a sort or a mention a rule
    /// writes; none for a run that writes nothing.
    #[doc(hidden)]
    fn site(&mut self) -> Option<Site>;

    /// How many binders are open in the writer: zero for a run that
    /// reads.
    #[doc(hidden)]
    fn depth(&self) -> u32;

    /// A kind as the builder writes it.
    #[doc(hidden)]
    fn kind(kind: luminus_terms::Kinded<Self::Unknown>) -> luminus_terms::Kinded<Unknown>;

    /// Writes a branch, which closes its binders: none is written by a
    /// run that reads, which opens none.
    #[doc(hidden)]
    fn write_branch(
        &mut self,
        names: &[(Variable, Option<Name>)],
        hypotheses: &[Term],
        body: Term,
    ) -> luminus_terms::Branch;

    /// Opens a binder inside every binder open, for a node to write:
    /// none for a node that exists.
    #[doc(hidden)]
    fn bind(&mut self, node: Self::Node) -> Option<Variable>;

    /// Stands in the environment of a scope a rule entered, for a node
    /// to write.
    #[doc(hidden)]
    fn stand_in(&mut self, node: Self::Node, environment: Environment);

    /// A term written under `depth` binders as it stands under those
    /// open now, and the unknown it made for that, which whoever runs the
    /// rules is told of (`Run::made`).
    #[doc(hidden)]
    fn raise(&mut self, term: Term, depth: u32) -> (Term, Option<Self::Unknown>);
}

/// The kernel's: it reads a finished block and writes nothing.
#[derive(Clone, Copy, Debug, Default)]
pub struct Reads;

impl sealed::Sealed for Reads {}

impl Writing for Reads {
    type Unknown = Never;
    type Node = (Term, Environment);
    const WRITES: bool = false;

    #[inline]
    fn fresh() -> Option<Self::Node> {
        None
    }

    #[inline]
    fn existing(node: Self::Node) -> Option<(Term, Environment)> {
        Some(node)
    }

    #[inline]
    fn site(&mut self) -> Option<Site> {
        None
    }

    #[inline]
    fn read(term: Term, environment: Environment) -> Self::Node {
        (term, environment)
    }

    #[inline]
    fn write(
        &mut self,
        (term, _): (Term, Environment),
        _make: impl FnOnce(&mut TermBuilder) -> Term,
    ) -> Term {
        term
    }

    #[inline]
    fn environment(&self, (_, environment): (Term, Environment)) -> Environment {
        environment
    }

    #[inline]
    fn depth(&self) -> u32 {
        0
    }

    #[inline]
    fn kind(kind: luminus_terms::Kinded<Never>) -> luminus_terms::Kinded<Unknown> {
        match kind {
            luminus_terms::Kinded::Is(kind) => luminus_terms::Kinded::Is(kind),
            luminus_terms::Kinded::Waits(never) => match never {},
        }
    }

    #[inline]
    fn write_branch(
        &mut self,
        _names: &[(Variable, Option<Name>)],
        _hypotheses: &[Term],
        _body: Term,
    ) -> luminus_terms::Branch {
        unreachable!("a run that reads opens no binder, so it writes no branch")
    }

    #[inline]
    fn bind(&mut self, _node: Self::Node) -> Option<Variable> {
        None
    }

    #[inline]
    fn stand_in(&mut self, _node: Self::Node, _environment: Environment) {}

    #[inline]
    fn raise(&mut self, term: Term, _depth: u32) -> (Term, Option<Never>) {
        (term, None)
    }
}

/// The builder of the block in work, where only the rules write a term,
/// and the environment of the scope the next node stands in. Whoever
/// runs the rules holds it and reaches through it what writes no term:
/// names, imports, what a block states, and the frozen block.
pub struct Writer {
    pub(crate) builder: TermBuilder,
    environment: Environment,
}

impl sealed::Sealed for Writer {}

/// The node of a rule run by a writer: one to write, where it stands now
/// (`Fresh::NEW`), or one the kernel's driver read again.
#[derive(Clone, Copy, Debug, Default)]
pub struct Fresh(Option<(Term, Environment)>);

impl Fresh {
    /// A node to write, in the environment the writer stands in.
    pub const NEW: Self = Self(None);
}

impl Writing for Writer {
    type Unknown = Unknown;
    type Node = Fresh;
    const WRITES: bool = true;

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

    fn write(&mut self, node: Fresh, make: impl FnOnce(&mut TermBuilder) -> Term) -> Term {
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
        // An unknown of that depth solved to the term: freezing raises it
        // by the binders opened between (`luminus_terms`, `block.rs`).
        let detached = self.builder.detach(depth);
        let (unknown, _) = self.builder.unknown();
        self.builder.attach(detached);
        self.builder.solve(unknown, term);
        (self.builder.unknown_mention(unknown), Some(unknown))
    }
}

impl Default for Writer {
    fn default() -> Self {
        Self::new()
    }
}

impl Writer {
    #[must_use]
    pub fn new() -> Self {
        Self {
            builder: TermBuilder::new(),
            environment: Environment::EMPTY,
        }
    }

    /// The writer of a block written by hand, as the kernel's tests
    /// write one.
    #[must_use]
    pub fn over(builder: TermBuilder) -> Self {
        Self {
            builder,
            environment: Environment::EMPTY,
        }
    }

    /// Solves an unknown to a term under the binders it was made under,
    /// in a block written by hand.
    pub fn solve(&mut self, unknown: Unknown, solution: Term) {
        self.builder.solve(unknown, solution);
    }

    /// Takes the solution of an unknown back.
    pub fn unsolve(&mut self, unknown: Unknown) {
        self.builder.unsolve(unknown);
    }

    /// A new unknown that stands for the kind of a function type not
    /// found yet: no term, a number the kind is found for.
    pub fn kind_unknown(&mut self) -> Unknown {
        self.builder.kind_unknown()
    }

    /// The kind an unknown stands for, found.
    pub fn find_kind(&mut self, unknown: Unknown, kind: Option<luminus_terms::Kind>) {
        self.builder.find_kind(unknown, kind);
    }

    /// Sets the binders open aside, and stands under `depth` binders no
    /// variable names: a walk taken up stands where it stood. O(1).
    pub fn detach(&mut self, depth: u32) -> luminus_terms::Detached {
        self.builder.detach(depth)
    }

    /// Brings back the binders `detach` set aside. O(1).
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

    pub fn import(&mut self, block: &Arc<Block>, member: Member) -> Target {
        self.builder.import(block, member)
    }

    #[must_use]
    pub fn imported(&self, import: Import) -> (&Arc<Block>, Member) {
        self.builder.imported(import)
    }

    pub fn members(&self) -> impl Iterator<Item = Member> + use<> {
        self.builder.members()
    }

    pub fn state_gives_proof(&mut self, member: Member, gives_proof: bool) {
        self.builder.state_gives_proof(member, gives_proof);
    }

    pub fn state_known(&mut self, member: Member, known: Option<Known>) {
        self.builder.state_known(member, known);
    }

    pub fn close_cycle(&mut self, cycle: &[(Member, &[Measure])]) {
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

    /// A member declared with no body, of a type a rule typed, held as a
    /// mark says.
    pub fn external(&mut self, member: Member, type_: &Typed<Unknown>, mark: Option<Class>) {
        self.builder.external_held(member, type_.term, mark);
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

    /// A former, of a type a rule typed, with `parameters` parameters.
    pub fn former(&mut self, member: Member, type_: &Typed<Unknown>, parameters: u32) {
        self.builder.former(member, type_.term, parameters);
    }

    /// A constructor of a former, of a type a rule typed.
    pub fn constructor(&mut self, member: Member, former: Member, type_: &Typed<Unknown>) {
        self.builder.constructor(member, former, type_.term);
    }

    /// A member of a cycle no list ends, assumed at its type.
    pub fn assume(&mut self, member: Member) {
        self.builder.assume(member);
    }

    /// States that the block reads a member it need not mention, the
    /// lemma of a rule of computation or the member that reads a number:
    /// a mention of it, at a site of its own where its block has levels.
    /// The answer is the mention and its site, which the kernel reads
    /// where the block states it.
    pub fn state_read(&mut self, target: Target, has_levels: bool) -> (Term, Option<Site>) {
        let site = has_levels.then(|| self.builder.site());
        let mention = self.builder.mention(target, site);
        self.builder.state_rule(mention);
        (mention, site)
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
    pub fn solution(&self, unknown: Unknown) -> Option<Term> {
        self.builder.solution(unknown)
    }

    #[must_use]
    pub fn kind_found(&self, unknown: Unknown) -> Option<luminus_terms::Kind> {
        self.builder.kind_found(unknown)
    }

    /// The block written, frozen.
    ///
    /// # Errors
    ///
    /// `TooLarge` where a node was made past what a node holds.
    pub fn freeze_with_sites(self) -> Result<(Block, Vec<Option<Site>>), FreezeError> {
        self.builder.freeze_with_sites()
    }
}

impl Read for Writer {
    type Unknown = Unknown;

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

    fn declaration(&self, member: Member) -> Option<Declaration> {
        self.builder.declaration(member)
    }

    fn constructors(&self, former: Member) -> &[Member] {
        self.builder.constructors(former)
    }

    fn height(&self, member: Member) -> u32 {
        self.builder.height(member)
    }

    fn acts(&self, member: Member) -> Acts {
        self.builder.acts(member)
    }

    fn termination(&self, member: Member) -> Option<&Termination> {
        self.builder.termination(member)
    }

    fn written(&self, member: Member) -> Option<Written> {
        self.builder.written(member)
    }

    fn gives_proof(&self, member: Member) -> bool {
        self.builder.gives_proof(member)
    }

    fn known(&self, member: Member) -> Option<Known> {
        self.builder.known(member)
    }

    fn path(&self, site: Site) -> Option<(Site, Site)> {
        self.builder.path(site)
    }

    fn mentioned_at(&self, site: Site) -> Option<Import> {
        self.builder.mentioned_at(site)
    }

    fn defined(&self, site: Site) -> Option<&[luminus_terms::Atom]> {
        self.builder.defined(site)
    }
}

/// A run that writes the block in work: an elaborator's. What a value
/// written back as a term reads of the scope (`quote.rs`), and what it is
/// told of what the writer made. `Kernel::admit`'s run is none, so it has
/// no quote and no unknown, by type.
pub trait Writes<'s>: Run<'s, Unknown = Unknown, Writing = Writer> {
    /// The environment an unknown's scope reads.
    fn home(&self, unknown: Unknown) -> Environment;

    /// Whether the scope of `inner` is that of `outer` or goes on from it.
    fn within(&self, outer: Unknown, inner: Unknown) -> bool;

    /// Whether the scope of an unknown is the scope now, or one it goes
    /// on from.
    fn open(&self, unknown: Unknown) -> bool;

    /// Told of an unknown the writer made in the scope of another, of a
    /// type.
    fn made_beside(&mut self, unknown: Unknown, other: Unknown, type_: Value<Unknown>);

    /// Told that an unknown was solved in the writer: what waits on it
    /// wakes.
    fn now_solved(&mut self, unknown: Unknown);

    /// Told of an unknown the writer made in the scope now, of a type,
    /// which the end of its statement must see filled.
    fn made_here(&mut self, unknown: Unknown, type_: Value<Unknown>);

    /// Told that an unknown, whose value is `written`, stands for a value
    /// that cannot be written yet: the two are to be one.
    ///
    /// # Errors
    ///
    /// What comparing the two refuses.
    fn stands_for(
        check: &mut Check<'s, Self>,
        written: Value<Unknown>,
        value: Value<Unknown>,
    ) -> Result<(), Refusal<Unknown>>;

    /// The slot of the imports that names a member of another block.
    fn import(&mut self, block: &'s Arc<Block>, member: Member) -> Target;
}

impl<'s, R: Writes<'s>> Check<'s, R> {
    /// A term a rule of the writer wrote at the scope now, at the type
    /// the rule gives it: an unknown, a value written back.
    pub(crate) fn written_here(&mut self, term: Term, type_: Value<Unknown>) -> Typed<Unknown> {
        let environment = self.run.writing().environment_now();
        let depth = self.run.writing().depth();
        Typed {
            term,
            type_,
            made: Made {
                environment,
                depth,
                position: self.position(),
                apart: None,
            },
        }
    }

    /// The rule of a term found where a type is asked, for a run whose
    /// comparisons may wait: where the comparison waits on an unknown,
    /// whoever runs the rules keeps it and asks it again once the unknown
    /// is solved (`Writes::stands_for`). The answer is the term at the
    /// type asked, or the term given back where the two types differ, for
    /// whoever may cast between them.
    ///
    /// # Errors
    ///
    /// What the comparison refuses other than a mismatch.
    pub fn checked_waiting(
        &mut self,
        found: Typed<Unknown>,
        expected: Expected<Unknown>,
    ) -> Result<Result<Typed<Unknown>, Typed<Unknown>>, Refusal<Unknown>> {
        if found.type_ != expected.0 {
            let compared = self.has_type(found.type_, expected.0, |check| {
                check.value(&found).map_err(Refusal::from)
            });
            match compared {
                Ok(()) => {}
                Err(Refusal::Wrong(Wrong::Mismatch)) => return Ok(Err(found)),
                Err(Refusal::Stuck(_)) => R::stands_for(self, found.type_, expected.0)?,
                Err(refusal) => return Err(refusal),
            }
        }
        Ok(Ok(Typed {
            term: found.term,
            type_: expected.0,
            made: found.made,
        }))
    }

    /// A new unknown of the scope of another, of a type. O(1).
    pub(crate) fn unknown_beside(&mut self, other: Unknown, type_: Value<Unknown>) -> Unknown {
        let builder = &mut self.run.writing().builder;
        let depth = builder.unknown_depth(other);
        let detached = builder.detach(depth);
        let (unknown, _) = builder.unknown();
        builder.attach(detached);
        self.run.made_beside(unknown, other, type_);
        unknown
    }

    /// Solves an unknown to a term of its scope, and wakes what waits on
    /// it.
    #[doc(hidden)]
    pub fn solve_unknown(&mut self, unknown: Unknown, solution: Term) {
        self.run.writing().builder.solve(unknown, solution);
        self.run.now_solved(unknown);
    }
}

/// What a rule is run over, for whoever runs it.
pub type Over<'s, R> = <<R as Run<'s>>::Writing as Writing>::Node;

/// A term of the block in work that a rule typed, its type, and where it
/// was made. Only a rule makes one (the top of this module).
#[derive(Debug)]
#[must_use]
pub struct Typed<U> {
    term: Term,
    type_: Value<U>,
    made: Made,
}

/// Where a typed term is true.
#[derive(Clone, Copy, Debug)]
struct Made {
    /// The environment its term is read in.
    environment: Environment,
    /// How many binders were open in the writer.
    depth: u32,
    /// The position of the count of uses it was walked in.
    position: Position,
    /// Its events in the log of the count, where it was walked apart.
    apart: Option<Apart>,
}

impl<U: Copy> Typed<U> {
    /// Its type.
    #[must_use]
    pub fn type_(&self) -> Value<U> {
        self.type_
    }

    /// How many binders were open in the writer where it was made.
    pub(crate) fn depth(&self) -> u32 {
        self.made.depth
    }

    /// Its term, to read. A term alone is no part of any rule.
    #[must_use]
    pub fn term(&self) -> Term {
        self.term
    }
}

/// The type a rule asks a part at. Only a rule makes one, so a driver
/// hands down the type the rule wanted there and no other.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Expected<U>(Value<U>);

impl<U: Copy> Expected<U> {
    pub(crate) fn of(type_: Value<U>) -> Self {
        Self(type_)
    }

    /// The type.
    #[must_use]
    pub fn type_(&self) -> Value<U> {
        self.0
    }
}

impl<'s, R: Run<'s>> Check<'s, R> {
    /// A new site of the block in work, of which whoever runs the rules
    /// is told (`Run::site_made`).
    ///
    /// # Errors
    ///
    /// `Malformed` for a run that writes nothing.
    pub(crate) fn new_site(&mut self) -> Result<Site, Wrong> {
        let site = self.run.writing().site().ok_or(Wrong::Malformed)?;
        self.run.site_made(site);
        Ok(site)
    }

    /// A value a node states: the type of a number or of a list, of a
    /// statement, of a hypothesis, a motive. Where the rule writes its
    /// node it is written back (`Run::written_back`); where it reads one,
    /// it is the term the node states there, which `slot` reads, and the
    /// driver read the value from that term.
    ///
    /// # Errors
    ///
    /// `Malformed` where the node read states no such term, and what
    /// writing the value back refuses.
    pub(crate) fn stated(
        &mut self,
        node: Over<'s, R>,
        value: Value<R::Unknown>,
        type_: Value<R::Unknown>,
        slot: impl FnOnce(Form<'_, R::Unknown>) -> Option<Term>,
    ) -> Result<Term, Refusal<R::Unknown>> {
        match <R::Writing as Writing>::existing(node) {
            Some((term, _)) => Ok(slot(self.run.root().form(term)).ok_or(Wrong::Malformed)?),
            None => R::written_back(self, value, type_, &[]),
        }
    }

    /// The node of a term the kernel's driver reads.
    pub(crate) fn read_node(term: Term, environment: Environment) -> Over<'s, R> {
        <R::Writing as Writing>::read(term, environment)
    }

    /// The type a rule asks a part at.
    pub(crate) fn expected(&self, type_: Value<R::Unknown>) -> Expected<R::Unknown> {
        Expected(type_)
    }

    /// A typed term a rule answers: its node, written or read, of a type,
    /// standing where the node does.
    pub(crate) fn typed(
        &mut self,
        node: Over<'s, R>,
        type_: Value<R::Unknown>,
        make: impl FnOnce(&mut TermBuilder) -> Term,
    ) -> Typed<R::Unknown> {
        let writing = self.run.writing();
        let environment = writing.environment(node);
        let term = writing.write(node, make);
        let depth = writing.depth();
        Typed {
            term,
            type_,
            made: Made {
                environment,
                depth,
                position: self.position(),
                apart: None,
            },
        }
    }

    /// A part a rule takes: it was walked in the position the rule
    /// entered for it, or apart, and then its events are placed here.
    ///
    /// # Errors
    ///
    /// `Misplaced` where it was walked in another position.
    pub(crate) fn take(&mut self, part: &Typed<R::Unknown>) -> Result<(), Wrong> {
        // A run that reads walks each part where its term stands.
        if !<R::Writing as Writing>::WRITES {
            return Ok(());
        }
        match part.made.apart {
            Some(apart) => self.stands(apart),
            None if part.made.position != self.position() => return Err(Wrong::Misplaced),
            None => {}
        }
        Ok(())
    }

    /// The value of a typed term, in the environment it was made in. A
    /// suspension: O(1), and the term is evaluated where the value is
    /// opened.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn value(&mut self, typed: &Typed<R::Unknown>) -> Result<Value<R::Unknown>, Wrong> {
        let root = self.state.root;
        self.state
            .argument(&self.run, root, typed.term, typed.made.environment)
    }

    /// The term of a part as it stands under the binders open now, for
    /// the node of the rule that takes it. O(1).
    pub(crate) fn here(&mut self, typed: &Typed<R::Unknown>) -> Term {
        let (term, made) = self.run.writing().raise(typed.term, typed.made.depth);
        if let Some(unknown) = made {
            self.run.made(unknown, typed.type_);
        }
        term
    }

    /// Walks a part before the rule that takes it says where it stands:
    /// its events are placed where it is taken (`Check::apart`).
    pub fn walked_apart<E>(
        &mut self,
        walk: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E>,
    ) -> Result<Typed<R::Unknown>, E> {
        let (walked, apart) = self.apart(walk);
        let mut typed = walked?;
        typed.made.apart = Some(apart);
        Ok(typed)
    }

    /// The rule of a type that stands as the type expected: a term typed
    /// whose type is a sort is a type a rule may ask a part at.
    ///
    /// # Errors
    ///
    /// `NotAType`, and the unknown its type waits on.
    pub fn as_expected(
        &mut self,
        type_: &Typed<R::Unknown>,
    ) -> Result<Expected<R::Unknown>, Refusal<R::Unknown>> {
        self.is_sort(type_.type_())?;
        Ok(Expected(self.value(type_)?))
    }

    /// The rule of a term found where a type is asked: the two fit, and
    /// a type belongs to a marked sort by its class. The answer is the
    /// term at the type asked.
    ///
    /// # Errors
    ///
    /// `Mismatch`, and the unknown the comparison waits on.
    pub fn checked(
        &mut self,
        found: Typed<R::Unknown>,
        expected: Expected<R::Unknown>,
    ) -> Result<Typed<R::Unknown>, Refusal<R::Unknown>> {
        if found.type_ != expected.0 {
            self.has_type(found.type_, expected.0, |check| {
                check.value(&found).map_err(Refusal::from)
            })?;
        }
        Ok(Typed {
            term: found.term,
            type_: expected.0,
            made: found.made,
        })
    }

    /// A second typed term of a part that stood where nothing is
    /// counted: it has no events, so it may stand twice.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the part was walked where its uses count.
    pub fn again(&self, typed: &Typed<R::Unknown>) -> Result<Typed<R::Unknown>, Wrong> {
        if typed.made.apart.is_some() || typed.made.position != Position::Erased {
            return Err(Wrong::Misplaced);
        }
        Ok(Typed {
            term: typed.term,
            type_: typed.type_,
            made: typed.made,
        })
    }

    /// A part a rule took, handed back to a part of the rule that makes
    /// the use the rule made of it: the scrutinee, to the default branch
    /// of a `match`. Its term is the one the rule wrote, under the binders
    /// open now.
    pub(crate) fn given_back(
        &mut self,
        term: Term,
        type_: Value<R::Unknown>,
        environment: Environment,
    ) -> Typed<R::Unknown> {
        let depth = self.run.writing().depth();
        Typed {
            term,
            type_,
            made: Made {
                environment,
                depth,
                position: self.position(),
                apart: None,
            },
        }
    }
}
