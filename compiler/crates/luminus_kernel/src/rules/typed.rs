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
//! And what the count of uses holds of its walk: a part a driver walks
//! through `Check::walked`, as each driver walks every part, carries the
//! record of the events of its walk, and the rule that takes it places
//! the record where it stands, wherever and whenever the part was walked.
//! A part a rule made with no walk of its own is taken only in the
//! position it was made in, so a part made where nothing is counted
//! cannot stand where its uses count, nor the other way round.
//!
//! **Who writes.** The block in work is the check's (`Work`): the writer
//! of a block with unknowns, the elaborator's, or a finished block, the
//! kernel's, named by the unknowns of the run (`Unknowns::Work`). The
//! trait is sealed: `Writer` holds the builder of the block and writes
//! each node a rule makes, and `Frozen` answers the node the kernel's
//! driver read, with no builder at all. So
//! `Kernel::admit` reaches no constructor of a term, by type, and the
//! constructors of terms are reached from outside this crate only through
//! the rules. A rule says what a node states that is a value it holds (the
//! type of a statement, a motive, the type of a hypothesis) through
//! `Check::stated`, which writes it back in one run and compares it with
//! what the node states in the other.
//!
//! **The mark of a cell in the frame.** A local that holds the mark of a
//! cell of the frame, a `Frame` or a tuple with one in a field
//! (`known.rs`, `holds_frame`), is a `Typed` made with `Made::frame`. A
//! rule takes one only where its cell ends (`end_cell`) or where the
//! statement that opens what `cell` gave stands, and any other place is
//! LUS4031 (`Check::take`). So a mark never leaves the frame, and each
//! path ends the cell once, and the search for tokens never offers one
//! elsewhere, as it offers a `Mask`. `Frame` has no instance of `NoMask`
//! too, so a value that holds a mark is no field and crosses to no thread
//! (`judgment.rs`). One flag is read for each part taken, O(1).
//!
//! Time and space: a typed term is a term, a value and its place, some
//! forty bytes, held on the stack of the walk; taking a part is O(1), and
//! raising it O(1).

use luminus_terms::{
    Block, Form, Imports, Name, Never, Read, Site, Term, TermBuilder, Unknown, Variable,
};

use crate::rules::tries::Trying;

use crate::rules::check::Check;
use crate::rules::count::{Logged, Position};
use crate::rules::holds::Holding;
use crate::rules::run::Refusal;
use crate::rules::run::{Run, Wrong};
use crate::rules::undecided::{Compared, GoesOn, Next, Waiting};
use crate::rules::value::{Environment, Value};

pub(crate) mod sealed {
    pub trait Sealed {}
}

/// The block in work a check holds (`Check::work`): where the terms of
/// the block are read, and the slots of its imports, each from its one
/// table, and who writes the node of each rule. Sealed: `Frozen`, the
/// kernel's, and `Writer`, of a block with unknowns, are the only two,
/// each named by the unknowns of its run (`Unknowns::Work`).
pub trait Work<'s>: sealed::Sealed + Read + Imports<'s> {
    /// What a rule is run over: a node to write, for the writer, and the
    /// term read and its environment, for a frozen block.
    type Node: Copy;

    /// Whether the block is written: what only a writer does is not in a
    /// check of a frozen block, not even as code.
    const WRITES: bool;

    /// The alternatives the kernel's driver tries of the terms of the
    /// block where it first walks them (`tries.rs`): none but for the
    /// oracle's walk.
    #[doc(hidden)]
    fn tries(&self) -> Option<&'s Trying>;

    /// The mention, in the block in work, of a member of another block
    /// that the block states it read beside its terms (`Block::rules`),
    /// where it states one already. None for a frozen block. O(1)
    /// expected.
    fn stated_read(
        &self,
        block: &'s std::sync::Arc<luminus_terms::Block>,
        member: luminus_terms::Member,
    ) -> Option<Term>;

    /// Imports a member of another block and states the block read it, at
    /// `site` where its block has levels: the mention, written once a
    /// member. None for a frozen block.
    fn state_read(
        &mut self,
        block: &'s std::sync::Arc<luminus_terms::Block>,
        member: luminus_terms::Member,
        site: Option<Site>,
    ) -> Option<Term>;

    /// Imports a member of another block for a mention a rule reads at
    /// `site`, where its block has levels, and notes that site: the
    /// target. None for a frozen block.
    fn import_at(
        &mut self,
        block: &'s std::sync::Arc<luminus_terms::Block>,
        member: luminus_terms::Member,
        site: Option<Site>,
    ) -> Option<luminus_terms::Target>;

    /// A new unknown to stand for the kind of a function type not found
    /// yet; none for a frozen block, whose every function type states
    /// its kind.
    #[doc(hidden)]
    fn kind_unknown(&mut self) -> Option<Self::Unknown>;

    /// Takes back the value an open entry was given, for a checkpoint
    /// given up (`Check::rollback`).
    #[doc(hidden)]
    fn take_back(&mut self, unknown: Self::Unknown);

    /// Writes the value of an open entry, which `Check::give_entry` checked.
    #[doc(hidden)]
    fn fill(&mut self, unknown: Self::Unknown, value: Term);

    /// Writes the kind an entry that stands for the kind of a function
    /// type stands for; none takes it back (`Check::kind_stands`).
    #[doc(hidden)]
    fn find_kind(&mut self, unknown: Self::Unknown, kind: Option<luminus_terms::Kind>);

    /// The kind an entry stands for, once one is found.
    #[doc(hidden)]
    fn kind_found(&self, unknown: Self::Unknown) -> Option<luminus_terms::Kind>;

    /// The environment of the scope the writer stands in; empty for a
    /// frozen block, which raises nothing.
    #[doc(hidden)]
    fn environment_now(&self) -> Environment;

    /// Stands again under `depth` of the binders open, those opened
    /// since closed with no term, in `environment`: where a question
    /// asked aside began (`Check::give_entry`).
    #[doc(hidden)]
    fn stand_back(&mut self, depth: u32, environment: Environment);

    /// How many binders were open when an unknown was made.
    #[doc(hidden)]
    fn unknown_depth(&self, unknown: Self::Unknown) -> u32;

    /// The node of a term that exists, as the kernel's driver reads it.
    #[doc(hidden)]
    fn read(term: Term, environment: Environment) -> Self::Node;

    /// The node of a rule that is done: written, or the one read.
    #[doc(hidden)]
    fn write(&mut self, node: Self::Node, make: impl FnOnce(&mut TermBuilder<'_>) -> Term) -> Term;

    /// The environment a node stands in.
    #[doc(hidden)]
    fn environment(&self, node: Self::Node) -> Environment;

    /// A node to write, for the writer; none for a frozen block.
    #[doc(hidden)]
    fn fresh() -> Option<Self::Node>;

    /// The term and the environment of a node that exists: the one the
    /// kernel's driver read. None for a node to write.
    #[doc(hidden)]
    fn existing(node: Self::Node) -> Option<(Term, Environment)>;

    /// A new site of the block in work, for a sort or a mention a rule
    /// writes; none for the writer nothing.
    #[doc(hidden)]
    fn site(&mut self) -> Option<Site>;

    /// How many binders are open in the writer: zero for a frozen
    /// block.
    #[doc(hidden)]
    fn depth(&self) -> u32;

    /// A kind as the builder writes it.
    #[doc(hidden)]
    fn kind(kind: luminus_terms::Kinded<Self::Unknown>) -> luminus_terms::Kinded<Unknown>;

    /// Writes a branch, which closes its binders: none is written by a
    /// frozen block, which opens none.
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
    /// open now, and the unknown it made for that, which the rule gives
    /// the term (`Check::give_part`) and the driver is told of
    /// (`Check::take_made`).
    #[doc(hidden)]
    fn raise(&mut self, term: Term, depth: u32) -> (Term, Option<Self::Unknown>);

    /// A term written under `from` binders as it stands under `to` of
    /// those open now, `from` at most `to`; none where `from` is more.
    #[doc(hidden)]
    fn raise_to(&mut self, term: Term, from: u32, to: u32)
    -> Option<(Term, Option<Self::Unknown>)>;
}

/// The kernel's work: a frozen block, read, with the oracle's tries where
/// it shows them, each read of a term that has tries noted (`tries.rs`).
/// It writes nothing and has no unknown, so a check of it reaches no
/// constructor of a term, by type.
#[derive(Clone, Copy)]
pub struct Frozen<'s> {
    block: &'s Block,
    tries: Option<&'s Trying>,
}

impl<'s> Frozen<'s> {
    /// A frozen block, read with no tries.
    #[must_use]
    pub fn new(block: &'s Block) -> Self {
        Self { block, tries: None }
    }

    /// A frozen block, read with tries, which note each read.
    pub(crate) fn trying(block: &'s Block, tries: &'s Trying) -> Self {
        Self {
            block,
            tries: Some(tries),
        }
    }

    fn note(&self, term: Term) {
        if let Some(tries) = self.tries {
            tries.note(term);
        }
    }
}

impl sealed::Sealed for Frozen<'_> {}

impl<'s> Imports<'s> for Frozen<'s> {
    fn imported(
        &self,
        import: luminus_terms::Import,
    ) -> (&'s std::sync::Arc<Block>, luminus_terms::Member) {
        let block: &'s Block = self.block;
        block.imported(import)
    }
}

impl Read for Frozen<'_> {
    type Unknown = Never;

    fn solution(&self, unknown: Never) -> Option<Term> {
        match unknown {}
    }

    fn form(&self, term: Term) -> Form<'_, Never> {
        self.note(term);
        self.block.form(term)
    }

    fn branch_form(&self, branch: luminus_terms::Branch) -> luminus_terms::BranchForm<'_> {
        self.block.branch_form(branch)
    }

    fn text(&self, name: Name) -> &str {
        self.block.text(name)
    }

    fn free_range(&self, term: Term) -> u32 {
        self.note(term);
        self.block.free_range(term)
    }

    /// Not noted: an alternative is its term written again below its
    /// head, which it keeps.
    fn tag(&self, term: Term) -> luminus_terms::Tag {
        self.block.tag(term)
    }

    fn declaration(&self, member: luminus_terms::Member) -> Option<luminus_terms::Declaration> {
        self.block.declaration(member)
    }

    fn constructors(&self, former: luminus_terms::Member) -> &[luminus_terms::Member] {
        self.block.constructors(former)
    }

    fn height(&self, member: luminus_terms::Member) -> u32 {
        self.block.height(member)
    }

    fn stated(&self, member: luminus_terms::Member) -> Option<&luminus_terms::Stated> {
        self.block.stated(member)
    }

    fn written(&self, member: luminus_terms::Member) -> Option<luminus_terms::Written> {
        self.block.written(member)
    }

    fn of_site(&self, site: Site) -> luminus_terms::OfSite {
        self.block.of_site(site)
    }

    fn defined(&self, site: Site) -> Option<&[luminus_terms::Atom]> {
        self.block.defined(site)
    }
}

impl<'s> Work<'s> for Frozen<'s> {
    fn tries(&self) -> Option<&'s Trying> {
        self.tries
    }

    fn stated_read(
        &self,
        _: &'s std::sync::Arc<luminus_terms::Block>,
        _: luminus_terms::Member,
    ) -> Option<Term> {
        None
    }

    fn state_read(
        &mut self,
        _: &'s std::sync::Arc<luminus_terms::Block>,
        _: luminus_terms::Member,
        _: Option<Site>,
    ) -> Option<Term> {
        None
    }

    fn import_at(
        &mut self,
        _: &'s std::sync::Arc<luminus_terms::Block>,
        _: luminus_terms::Member,
        _: Option<Site>,
    ) -> Option<luminus_terms::Target> {
        None
    }

    type Node = (Term, Environment);
    const WRITES: bool = false;

    fn take_back(&mut self, unknown: Never) {
        match unknown {}
    }

    fn kind_unknown(&mut self) -> Option<Never> {
        None
    }

    fn fill(&mut self, unknown: Never, _: Term) {
        match unknown {}
    }

    fn find_kind(&mut self, unknown: Never, _: Option<luminus_terms::Kind>) {
        match unknown {}
    }

    fn kind_found(&self, unknown: Never) -> Option<luminus_terms::Kind> {
        match unknown {}
    }

    fn unknown_depth(&self, unknown: Never) -> u32 {
        match unknown {}
    }

    fn environment_now(&self) -> Environment {
        Environment::EMPTY
    }

    fn stand_back(&mut self, _depth: u32, _environment: Environment) {}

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
        _make: impl FnOnce(&mut TermBuilder<'_>) -> Term,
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

    #[inline]
    fn raise_to(&mut self, term: Term, _from: u32, _to: u32) -> Option<(Term, Option<Never>)> {
        Some((term, None))
    }
}

impl crate::rules::run::Unknowns for Never {
    type Work<'s> = Frozen<'s>;
}

/// What a rule is run over, for whoever runs it.
pub type Over<'s, R> = <WorkOf<'s, <R as Run<'s>>::Unknown> as Work<'s>>::Node;

/// The work of a check whose unknowns are `U`.
pub type WorkOf<'s, U> = <U as crate::rules::run::Unknowns>::Work<'s>;

/// What may not end a part holds, carried to the part that stands for it.
#[derive(Clone, Debug)]
pub struct HoldsWhat(Option<Box<Holding>>);

/// A term of the block in work that a rule typed, its type, and where it
/// was made. Only a rule makes one (the top of this module).
#[must_use]
pub struct Typed<U> {
    pub(crate) term: Term,
    pub(crate) type_: Value<U>,
    pub(crate) made: Made,
    /// Its value, once a rule asked it, with the count of drops of the
    /// region it was found at (`Check::value`). It is derived from the
    /// term and the environment, so it can only save work.
    pub(crate) value: std::cell::Cell<Option<(Value<U>, u64)>>,
    /// What may not end its value holds, where it is a definition that
    /// holds some, or a call or a field of one: whoever takes it says
    /// where it stands (`holds.rs`). It is given where the part is made
    /// (`Check::typed`), and a part made of another moves it whole, so no
    /// rule sets it after and none can forget to.
    holding: Option<Box<Holding>>,
}

impl<U: std::fmt::Debug> std::fmt::Debug for Typed<U> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("Typed")
            .field("term", &self.term)
            .field("type_", &self.type_)
            .field("made", &self.made)
            .finish_non_exhaustive()
    }
}

/// Where a typed term is true.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Made {
    /// The environment its term is read in.
    pub(crate) environment: Environment,
    /// How many binders were open in the writer.
    pub(crate) depth: u32,
    /// The position of the count of uses it was made in.
    pub(crate) position: Position,
    /// The events of its walk, where a driver walked it as a part
    /// (`Check::walked`): the rule that takes it places them.
    pub(crate) logged: Option<Logged>,
    /// Whether it is a local that holds the mark of a cell in the frame,
    /// which only `end_cell` and the statement that opens what `cell`
    /// gave take (`Check::take`, LUS4031).
    pub(crate) frame: bool,
}

/// Whether a part was walked where nothing is counted, so that it has
/// no events and may stand twice: its walk logged none.
fn stood_where_nothing_counts(made: &Made) -> bool {
    made.position == Position::Erased && made.logged.is_none_or(Logged::is_empty)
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

    /// What may not end its value holds (`holds.rs`).
    pub(crate) fn holding(&self) -> Option<&Holding> {
        self.holding.as_deref()
    }

    /// What may not end it holds, for the term of a walk that waits and
    /// stands for it (`holding_as`).
    #[must_use]
    pub fn holds_what(&self) -> HoldsWhat {
        HoldsWhat(self.holding.clone())
    }

    /// The term of a walk that waits, which stands for a part: it holds
    /// what may not end as the part does, which the walk taken up gives
    /// as its solution (`luminus_elaborator`, `meetings.rs`).
    pub fn holding_as(mut self, holds: HoldsWhat) -> Self {
        self.holding = holds.0;
        self
    }

    /// The part, where a rule may take it anywhere: its walk has a
    /// record of its own (`Check::walked`), or logged nothing. A part a
    /// rule made in a counted position with no walk of its own is given
    /// back: its events stand where it was made.
    ///
    /// # Errors
    ///
    /// The part, where it may stand only where it was made.
    pub fn standing_anywhere(self) -> Result<Self, Self> {
        if self.made.logged.is_none() && self.made.position != Position::Erased {
            return Err(self);
        }
        Ok(self)
    }

    /// What it holds, taken to be given to the part a rule makes of it,
    /// or to the name it is bound to.
    pub(crate) fn holding_taken(&mut self) -> Option<Box<Holding>> {
        self.holding.take()
    }
}

/// A part whose type differs from the one asked of it (`Check::checked`):
/// given back whole with the type asked, for whoever may cast between
/// the two types, and a mismatch of the two for any other.
#[must_use]
pub struct Mismatched<U>(pub Typed<U>, pub Value<U>);

/// A part at the type asked, or given back where its type differs.
pub type Checked<U> = Result<Typed<U>, Mismatched<U>>;

impl<U> From<Mismatched<U>> for Refusal<U> {
    fn from(Mismatched(part, expected): Mismatched<U>) -> Self {
        Refusal::Differs(
            Wrong::Mismatch,
            crate::rules::run::Differ {
                found: part.type_,
                expected,
            },
        )
    }
}

/// What the rule of a part found where a type is asked answers: the part
/// at the type or given back, or that its comparison waits.
pub type Checking<'s, R> = Next<'s, R, CheckedWaits<<R as Run<'s>>::Unknown>>;

/// Where the rule of a part found where a type is asked stopped at a
/// comparison that is blocked: the part, and the type asked.
pub struct CheckedWaits<U> {
    found: Typed<U>,
    expected: Expected<U>,
}

impl<U> CheckedWaits<U> {
    /// The part, at the type asked.
    fn at_type(self) -> Typed<U> {
        let Self { found, expected } = self;
        Typed {
            term: found.term,
            type_: expected.0,
            made: found.made,
            value: found.value,
            holding: found.holding,
        }
    }
}

impl<'s, R: Run<'s>> GoesOn<'s, R> for CheckedWaits<R::Unknown> {
    type Step = Checked<R::Unknown>;

    fn go_on(self, _: &mut Check<'s, R>) -> Result<Checked<R::Unknown>, Refusal<R::Unknown>> {
        Ok(Ok(self.at_type()))
    }

    /// Two types found apart once the driver answered: the part given
    /// back, as where they are apart at once.
    fn refused(
        self,
        _: &mut Check<'s, R>,
        refusal: Refusal<R::Unknown>,
    ) -> Result<Checked<R::Unknown>, Refusal<R::Unknown>> {
        match refusal {
            refusal if refusal.is_mismatch() => Ok(Err(Mismatched(self.found, self.expected.0))),
            refusal => Err(refusal),
        }
    }
}

impl<U> crate::rules::undecided::sealed::Sealed for CheckedWaits<U> {}

/// The type a rule asks a part at. Only a rule makes one, so a driver
/// hands down the type the rule wanted there and no other.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Expected<U>(pub(crate) Value<U>);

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
    /// A new site of the block in work, kept with the spot the driver
    /// stands at, in the order made (`Check::sites_made`).
    ///
    /// # Errors
    ///
    /// `Malformed` for a run that writes nothing.
    pub(crate) fn new_site(&mut self) -> Result<Site, Wrong> {
        let site = self.work.site().ok_or(Wrong::Malformed)?;
        self.sites_made.push((site, self.standing));
        Ok(site)
    }

    /// A value a node states: the type of a number or of a list, of a
    /// statement, of a hypothesis, a motive. Where the rule writes its
    /// node it is written back (`Check::write_back`); where it reads one,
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
        match Self::existing(node) {
            Some((term, _)) => Ok(slot(self.work.form(term)).ok_or(Wrong::Malformed)?),
            None => self.write_back(value, type_, &[]),
        }
    }

    /// Whether the check writes the block in work: what only a writer
    /// does is no code in a check of a frozen block.
    pub(crate) const WRITES: bool = <WorkOf<'s, R::Unknown> as Work<'s>>::WRITES;

    /// The term and the environment of a node that exists, as the
    /// kernel's driver read it; none for a node to write.
    pub(crate) fn existing(node: Over<'s, R>) -> Option<(Term, Environment)> {
        <WorkOf<'s, R::Unknown> as Work<'s>>::existing(node)
    }

    /// A node to write, for a check that writes; none for one that reads.
    pub(crate) fn fresh() -> Option<Over<'s, R>> {
        <WorkOf<'s, R::Unknown> as Work<'s>>::fresh()
    }

    /// A kind as the builder writes it.
    pub(crate) fn kind(kind: luminus_terms::Kinded<R::Unknown>) -> luminus_terms::Kinded<Unknown> {
        <WorkOf<'s, R::Unknown> as Work<'s>>::kind(kind)
    }

    /// A value a node states, written back as a term of the scope now
    /// where the work is the writer (`Check::stated_value`). A frozen
    /// block, whose every node is read, writes none.
    ///
    /// # Errors
    ///
    /// What writing the value back refuses, and `Malformed` for a frozen
    /// block. `naming` holds locals the rule bound whose binders whoever
    /// runs the rules has not brought into its scope yet, each with the
    /// level of its binder.
    pub(crate) fn write_back(
        &mut self,
        value: Value<R::Unknown>,
        type_: Value<R::Unknown>,
        naming: &[(crate::rules::value::Local<R::Unknown>, u32)],
    ) -> Result<Term, Refusal<R::Unknown>> {
        <R::Unknown as crate::rules::run::Unknowns>::written_back(self, value, type_, naming)
    }

    /// The node of a term the kernel's driver reads.
    pub(crate) fn read_node(term: Term, environment: Environment) -> Over<'s, R> {
        <WorkOf<'s, R::Unknown> as Work<'s>>::read(term, environment)
    }

    /// The type a rule asks a part at.
    pub(crate) fn expected(&self, type_: Value<R::Unknown>) -> Expected<R::Unknown> {
        Expected(type_)
    }

    /// A typed term a rule answers: its node, written or read, of a type,
    /// standing where the node does, and what its value holds that may
    /// not end (`holds.rs`), which the rule says as it makes the part.
    pub(crate) fn typed(
        &mut self,
        node: Over<'s, R>,
        type_: Value<R::Unknown>,
        holding: Option<Box<Holding>>,
        make: impl FnOnce(&mut TermBuilder<'_>) -> Term,
    ) -> Typed<R::Unknown> {
        let writing = &mut self.work;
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
                logged: None,
                frame: false,
            },
            value: std::cell::Cell::new(None),
            holding,
        }
    }

    /// A part a rule takes: it was walked in the position the rule
    /// entered for it, or apart, and then its events are placed here.
    ///
    /// # Errors
    ///
    /// `Misplaced` where it was walked in another position.
    pub(crate) fn take(&mut self, part: &Typed<R::Unknown>) -> Result<(), Wrong> {
        self.take_place(part)?;
        // What may not end it holds stands where it is taken.
        self.part_holds_taken(part)
    }

    /// A part a rule takes to read a field of it or to call it, which
    /// gives what it holds that may not end to what the rule makes
    /// (`holds.rs`).
    pub(crate) fn take_passing(
        &mut self,
        part: &Typed<R::Unknown>,
    ) -> Result<Option<Box<Holding>>, Wrong> {
        self.take_place(part)?;
        Ok(part.holding.clone())
    }

    pub(crate) fn take_place(&mut self, part: &Typed<R::Unknown>) -> Result<(), Wrong> {
        // The mark of a cell in the frame is taken where its cell ends, or
        // where what `cell` gave is opened: nothing else holds one.
        if part.made.frame && !self.frame_taken {
            return Err(Wrong::Fault(
                crate::rules::count::FaultKind::FrameMarkOutOfPlace,
            ));
        }
        match part.made.logged {
            Some(logged) => self.stands(logged),
            // A run that reads walks each part where its term stands.
            None if Check::<'s, R>::WRITES && part.made.position != self.position() => {
                return Err(Wrong::Misplaced);
            }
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
        let now = self.state.region.dropped;
        let root = self.state.root;
        if let Some((value, found)) = typed.value.get() {
            // A value is still the one kept where nothing was dropped
            // since, and a suspension where its node is still the closure
            // of the term.
            let kept = found == now
                || matches!(value, Value::Suspended(suspended)
                if self.state.region.suspensions.get(suspended.0).is_some_and(|node| {
                    node.closure.term == typed.term
                        && node.closure.environment == typed.made.environment
                        && node.closure.instance == root
                }));
            if kept {
                return Ok(value);
            }
        }
        let value = self
            .state
            .argument(&self.work, root, typed.term, typed.made.environment)?;
        typed.value.set(Some((value, now)));
        Ok(value)
    }

    /// The term of a part as it stands under the binders open now, for
    /// the node of the rule that takes it. O(1).
    pub(crate) fn here(&mut self, typed: &Typed<R::Unknown>) -> Term {
        let (term, made) = self.work.raise(typed.term, typed.made.depth);
        if let Some(unknown) = made {
            self.give_part(unknown, typed.term, typed.type_, typed.made.environment);
            self.made_as(unknown, crate::rules::entries::MadeAs::Raised);
        }
        term
    }

    /// Walks a part where the rule that takes it asked it, in the
    /// position the rule entered: the events of its walk are a record of
    /// their own, which the rule places where it stands (`Check::stands`).
    /// Each driver walks every part through it or `walked_apart`. The
    /// engine may read a statement finished inside it before the rule
    /// takes it (`Check::count_finished`), so the rule takes it there,
    /// with nothing logged between. A part the walk gives that carries a
    /// record of its own stands as the whole of this walk: its record is
    /// placed at the end of this one. O(1) beside the walk.
    ///
    /// # Errors
    ///
    /// What `walk` refuses.
    pub fn walked<E>(
        &mut self,
        walk: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E>,
    ) -> Result<Typed<R::Unknown>, E> {
        self.walked_where(true, walk)
    }

    /// Walks a part whose place a later rule decides, as the scrutinee of
    /// a `match` that rows take or an operand that is a part of the next:
    /// as `walked`, but nothing inside it is read before it is taken,
    /// wherever and whenever that is.
    ///
    /// # Errors
    ///
    /// What `walk` refuses.
    pub fn walked_apart<E>(
        &mut self,
        walk: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E>,
    ) -> Result<Typed<R::Unknown>, E> {
        self.walked_where(false, walk)
    }

    fn walked_where<E>(
        &mut self,
        where_asked: bool,
        walk: impl FnOnce(&mut Self) -> Result<Typed<R::Unknown>, E>,
    ) -> Result<Typed<R::Unknown>, E> {
        let (walked, logged) = self.apart(where_asked, |check| {
            let mut typed = walk(check)?;
            if let Some(inner) = typed.made.logged.take() {
                check.stands(inner);
            }
            Ok(typed)
        });
        let mut typed = walked?;
        typed.made.logged = Some(logged);
        Ok(typed)
    }

    /// Places the record of a part here, inside the position a rule
    /// entered for it, where the rule leaves the position before it
    /// gives the part on: whoever takes it later places nothing. O(1).
    pub(crate) fn stands_inside(&mut self, part: &Typed<R::Unknown>) {
        if let Some(logged) = part.made.logged {
            self.stands(logged);
        }
    }

    /// A part a walk taken up gives, inside `resume`: it stands where the
    /// walk stood, so the events of a part the walk kept from before,
    /// walked apart, are placed here. The answer has none left to place,
    /// and is written as the solution of its unknown (`fill_unknown`).
    /// O(1).
    pub fn taken_up(&mut self, mut part: Typed<R::Unknown>) -> Typed<R::Unknown> {
        if let Some(logged) = part.made.logged.take() {
            self.stands(logged);
        }
        part
    }

    /// Gives up a part that no rule takes: the events of its walk apart
    /// stand nowhere, and its uses are spent on no path (`spent`). What
    /// else the walk did stays: an unknown it made is one of its
    /// statement, solved by a stage or said open where the statement
    /// ends, as any other. A part walked in place has no events to give
    /// up. O(the locals the walk used and their uses).
    pub fn given_up(&mut self, part: Typed<R::Unknown>) {
        if let Some(logged) = part.made.logged {
            self.placed_nowhere(logged);
        }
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
    /// a type belongs to a marked sort by its class. A rule of one step:
    /// the term at the type asked, or the term given back where the two
    /// types differ, for whoever may cast between them; where the
    /// comparison is blocked, that it waits (`Next::Waits`), the term
    /// held, and the driver answers what came of the pairs
    /// (`Waiting::answered`): so no run that can wait has a rule that
    /// refuses there.
    ///
    /// # Errors
    ///
    /// What the comparison refuses other than a mismatch.
    pub fn checked(
        &mut self,
        found: Typed<R::Unknown>,
        expected: Expected<R::Unknown>,
    ) -> Result<Checking<'s, R>, Refusal<R::Unknown>> {
        let waits = CheckedWaits { found, expected };
        if waits.found.type_ == expected.0 {
            return Ok(Next::Step(Ok(waits.at_type())));
        }
        let compared = self.has_type_or_waits(waits.found.type_, expected.0, |check| {
            check.value(&waits.found).map_err(Refusal::from)
        });
        match compared {
            Ok(Compared::Holds) => Ok(Next::Step(Ok(waits.at_type()))),
            Ok(Compared::Waits(blocked, comparison)) => Ok(Next::Waits(Box::new(Waiting::new(
                waits, blocked, comparison,
            )))),
            Err(refusal) if refusal.is_mismatch() => {
                let expected = waits.expected.0;
                Ok(Next::Step(Err(Mismatched(waits.found, expected))))
            }
            Err(refusal) => Err(refusal),
        }
    }

    /// A second typed term of a part that stood where nothing is
    /// counted: it has no events, so it may stand twice.
    ///
    /// # Errors
    ///
    /// `Misplaced` where the part was walked where its uses count.
    pub fn again(&self, typed: &Typed<R::Unknown>) -> Result<Typed<R::Unknown>, Wrong> {
        if !stood_where_nothing_counts(&typed.made) {
            return Err(Wrong::Misplaced);
        }
        Ok(Typed {
            term: typed.term,
            type_: typed.type_,
            made: typed.made,
            value: std::cell::Cell::new(typed.value.get()),
            holding: typed.holding.clone(),
        })
    }

    /// A part a rule took, handed back to a part of the rule that makes
    /// the use the rule made of it: the scrutinee, to the default branch
    /// of a `match`. Its term is the one the rule wrote, under the binders
    /// open now. What it held stood where the rule took it. It logs no
    /// event of its own, so it is a walk apart of none, taken where the
    /// branch puts it: as the value of the binding of a name, a row there
    /// that names the scrutinee.
    pub(crate) fn given_back(
        &mut self,
        term: Term,
        type_: Value<R::Unknown>,
        environment: Environment,
    ) -> Typed<R::Unknown> {
        let mut part = self.part_now(term, type_, environment);
        part.made.logged = Some(Logged::NOTHING);
        part
    }

    /// A part of a term a rule wrote under the binders open now, read in
    /// an environment, which holds nothing that may not end: no mention
    /// of a definition stands in it as a part.
    pub(crate) fn part_now(
        &mut self,
        term: Term,
        type_: Value<R::Unknown>,
        environment: Environment,
    ) -> Typed<R::Unknown> {
        let depth = self.work.depth();
        Typed {
            term,
            type_,
            made: Made {
                environment,
                depth,
                position: self.position(),
                logged: None,
                frame: false,
            },
            value: std::cell::Cell::new(None),
            holding: None,
        }
    }
}
