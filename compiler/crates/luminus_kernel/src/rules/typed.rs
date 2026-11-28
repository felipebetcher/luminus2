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
//! between `Check::part_begins` and `part_ends`, as each driver walks every part, carries the
//! record of the events of its walk, and the rule that takes it places
//! the record where it stands, wherever and whenever the part was walked.
//! A part a rule made with no walk of its own is taken only in the
//! position it was made in, so a part made where nothing is counted
//! cannot stand where its uses count, nor the other way round.
//!
//! **Who writes.** The block in work is the check's (`Work`): the writer
//! of a block with unknowns, the elaborator's, or a finished block, the
//! kernel's, the two arms of one enum. `Writer` holds the builder of the
//! block and writes each node a rule makes, and `Frozen` answers the
//! node the kernel's driver read, with no builder at all, and writes
//! nothing. So `Kernel::admit` reaches no constructor of a term, and the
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
use crate::rules::run::Wrong;
use crate::rules::undecided::{Compared, GoesOn, Next, Waiting};
use crate::rules::value::{Environment, Value};

/// The block in work a check holds (`Check::work`): a frozen block the
/// kernel reads, or the writer of a block with unknowns, which an
/// elaborator and a proposer hold. Where the terms of the block are read,
/// and the slots of its imports, each from its one table, and who writes
/// the node of each rule. This is the one door from the rules to the
/// writer: a rule reaches it only through a method here, whose arm for a
/// frozen block writes nothing and holds no open entry, and every term a
/// frozen block holds reads no unknown, by the type of its forms
/// (`Read for Block`).
#[expect(
    clippy::large_enum_variant,
    reason = "one a check, held in place: a box would add a reach to every node written"
)]
pub enum Work<'s> {
    Frozen(Frozen<'s>),
    Writer(crate::writer::builder::Writer<'s>),
}

impl<'s> From<Frozen<'s>> for Work<'s> {
    fn from(frozen: Frozen<'s>) -> Self {
        Self::Frozen(frozen)
    }
}

impl<'s> From<crate::writer::builder::Writer<'s>> for Work<'s> {
    fn from(writer: crate::writer::builder::Writer<'s>) -> Self {
        Self::Writer(writer)
    }
}

/// The node of a rule: one to write where the writer stands now
/// (`Fresh::NEW`), or the term the kernel's driver read and its
/// environment.
#[derive(Clone, Copy, Debug, Default)]
pub struct Fresh(Option<(Term, Environment)>);

impl Fresh {
    /// A node to write, in the environment the writer stands in.
    pub const NEW: Self = Self(None);

    /// The node of a term the kernel's driver read.
    pub(crate) fn read(term: Term, environment: Environment) -> Self {
        Self(Some((term, environment)))
    }

    /// The term and the environment of a node that exists, as the
    /// kernel's driver read it; none for a node to write.
    pub(crate) fn existing(self) -> Option<(Term, Environment)> {
        self.0
    }
}

impl<'s> Work<'s> {
    /// The writer of a block written. Only a check of a block written
    /// reaches what asks it: the functions of `writer/`, which no rule
    /// and no part of the oracle names (`luminus_cli/tests/structure.rs`),
    /// and the arms of this door that write.
    pub(crate) fn writer(&self) -> &crate::writer::builder::Writer<'s> {
        match self {
            Self::Writer(writer) => writer,
            Self::Frozen(_) => unreachable!("a check of a frozen block reaches no writer"),
        }
    }

    /// The writer of a block written, to write with (`writer`).
    pub(crate) fn writer_mut(&mut self) -> &mut crate::writer::builder::Writer<'s> {
        match self {
            Self::Writer(writer) => writer,
            Self::Frozen(_) => unreachable!("a check of a frozen block reaches no writer"),
        }
    }

    /// Whether the block is written: what only a writer does.
    pub(crate) fn writes(&self) -> bool {
        matches!(self, Self::Writer(_))
    }

    /// A node to write, for the writer; none for a frozen block.
    pub(crate) fn fresh(&self) -> Option<Fresh> {
        self.writes().then_some(Fresh::NEW)
    }

    /// The alternatives the kernel's driver tries of the terms of the
    /// block where it first walks them (`tries.rs`): none but for the
    /// oracle's walk.
    pub(crate) fn tries(&self) -> Option<&'s Trying> {
        match self {
            Self::Frozen(frozen) => frozen.tries,
            Self::Writer(_) => None,
        }
    }

    /// The mention, in the block in work, of a member of another block
    /// that the block states it read beside its terms (`Block::rules`),
    /// where it states one already. None for a frozen block. O(1)
    /// expected.
    pub(crate) fn stated_read(
        &self,
        block: &'s std::sync::Arc<Block>,
        member: luminus_terms::Member,
    ) -> Option<Term> {
        match self {
            Self::Frozen(_) => None,
            Self::Writer(writer) => writer.stated_read(block, member),
        }
    }

    /// Imports a member of another block and states the block read it, at
    /// `site` where its block has levels: the mention, written once a
    /// member. None for a frozen block.
    pub(crate) fn state_read(
        &mut self,
        block: &'s std::sync::Arc<Block>,
        member: luminus_terms::Member,
        site: Option<Site>,
    ) -> Option<Term> {
        match self {
            Self::Frozen(_) => None,
            Self::Writer(writer) => Some(writer.state_read(block, member, site)),
        }
    }

    /// Imports a member of another block for a mention a rule reads at
    /// `site`, where its block has levels, and notes that site: the
    /// target. None for a frozen block.
    pub(crate) fn import_at(
        &mut self,
        block: &'s std::sync::Arc<Block>,
        member: luminus_terms::Member,
        site: Option<Site>,
    ) -> Option<luminus_terms::Target> {
        match self {
            Self::Frozen(_) => None,
            Self::Writer(writer) => Some(writer.import_at(block, member, site)),
        }
    }

    /// A new unknown to stand for the kind of a function type not found
    /// yet; none for a frozen block, whose every function type states
    /// its kind.
    pub(crate) fn kind_unknown(&mut self) -> Option<Unknown> {
        match self {
            Self::Frozen(_) => None,
            Self::Writer(writer) => Some(writer.kind_unknown()),
        }
    }

    /// Takes back the value an open entry was given, for a checkpoint
    /// given up (`Check::rollback`). A frozen block has no open entry:
    /// the table of entries holds none, so none is given here.
    pub(crate) fn take_back(&mut self, unknown: Unknown) {
        if let Self::Writer(writer) = self {
            writer.take_back(unknown);
        }
    }

    /// Writes the value of an open entry, which `Check::give_entry`
    /// checked.
    pub(crate) fn fill(&mut self, unknown: Unknown, value: Term) {
        if let Self::Writer(writer) = self {
            writer.fill(unknown, value);
        }
    }

    /// Writes the kind an entry that stands for the kind of a function
    /// type stands for; none takes it back (`Check::kind_stands`).
    pub(crate) fn find_kind(&mut self, unknown: Unknown, kind: Option<luminus_terms::Kind>) {
        if let Self::Writer(writer) = self {
            writer.find_kind(unknown, kind);
        }
    }

    /// The kind an entry stands for, once one is found.
    pub(crate) fn kind_found(&self, unknown: Unknown) -> Option<luminus_terms::Kind> {
        match self {
            Self::Frozen(_) => None,
            Self::Writer(writer) => writer.kind_found(unknown),
        }
    }

    /// The environment of the scope the writer stands in; empty for a
    /// frozen block, which raises nothing.
    pub(crate) fn environment_now(&self) -> Environment {
        match self {
            Self::Frozen(_) => Environment::EMPTY,
            Self::Writer(writer) => writer.environment_now(),
        }
    }

    /// The block of each member the block being written mentions; none
    /// for a frozen block, whose mentions are of blocks admitted.
    pub(crate) fn imports(&self) -> Option<impl Iterator<Item = &'s std::sync::Arc<Block>> + '_> {
        match self {
            Self::Frozen(_) => None,
            Self::Writer(writer) => Some(writer.imports()),
        }
    }

    /// Stands again under `depth` of the binders open, those opened
    /// since closed with no term, in `environment`: where a question
    /// asked aside began (`Check::give_entry`).
    pub(crate) fn stand_back(&mut self, depth: u32, environment: Environment) {
        if let Self::Writer(writer) = self {
            writer.stand_back(depth, environment);
        }
    }

    /// How many binders were open when an unknown was made.
    pub(crate) fn unknown_depth(&self, unknown: Unknown) -> u32 {
        match self {
            Self::Frozen(_) => 0,
            Self::Writer(writer) => writer.unknown_depth(unknown),
        }
    }

    /// The node of a rule that is done: the one read, or written.
    pub(crate) fn write(
        &mut self,
        node: Fresh,
        make: impl FnOnce(&mut TermBuilder<'_>) -> Term,
    ) -> Term {
        match (node.existing(), self) {
            (Some((term, _)), _) => term,
            (None, Self::Writer(writer)) => writer.write(make),
            (None, Self::Frozen(_)) => {
                unreachable!("a frozen block is read, so each node of it exists")
            }
        }
    }

    /// The environment a node stands in.
    pub(crate) fn environment(&self, node: Fresh) -> Environment {
        node.existing()
            .map_or_else(|| self.environment_now(), |(_, environment)| environment)
    }

    /// A new site of the block in work, for a sort or a mention a rule
    /// writes; none for a frozen block.
    pub(crate) fn site(&mut self) -> Option<Site> {
        match self {
            Self::Frozen(_) => None,
            Self::Writer(writer) => Some(writer.site()),
        }
    }

    /// How many binders are open in the writer: zero for a frozen block.
    pub(crate) fn depth(&self) -> u32 {
        match self {
            Self::Frozen(_) => 0,
            Self::Writer(writer) => writer.depth(),
        }
    }

    /// Writes a branch, which closes its binders: none is written by a
    /// frozen block, which opens none.
    pub(crate) fn write_branch(
        &mut self,
        names: &[(Variable, Option<Name>)],
        hypotheses: &[Term],
        body: Term,
    ) -> luminus_terms::Branch {
        match self {
            Self::Frozen(_) => {
                unreachable!("a run that reads opens no binder, so it writes no branch")
            }
            Self::Writer(writer) => writer.write_branch(names, hypotheses, body),
        }
    }

    /// Opens a binder inside every binder open, for a node to write:
    /// none for a node that exists.
    pub(crate) fn bind(&mut self, node: Fresh) -> Option<Variable> {
        match self {
            Self::Frozen(_) => None,
            Self::Writer(writer) => writer.bind(node),
        }
    }

    /// Stands in the environment of a scope a rule entered, for a node
    /// to write.
    pub(crate) fn stand_in(&mut self, node: Fresh, environment: Environment) {
        if let Self::Writer(writer) = self {
            writer.stand_in(node, environment);
        }
    }

    /// A term written under `depth` binders as it stands under those
    /// open now, and the unknown it made for that, which the rule gives
    /// the term (`Check::give_part`) and the driver is told of
    /// (`Check::take_made`).
    pub(crate) fn raise(&mut self, term: Term, depth: u32) -> (Term, Option<Unknown>) {
        match self {
            Self::Frozen(_) => (term, None),
            Self::Writer(writer) => writer.raise(term, depth),
        }
    }

    /// A term written under `from` binders as it stands under `to` of
    /// those open now, `from` at most `to`; none where `from` is more.
    pub(crate) fn raise_to(
        &mut self,
        term: Term,
        from: u32,
        to: u32,
    ) -> Option<(Term, Option<Unknown>)> {
        match self {
            Self::Frozen(_) => Some((term, None)),
            Self::Writer(writer) => writer.raise_to(term, from, to),
        }
    }
}

impl<'s> Imports<'s> for Work<'s> {
    fn imported(
        &self,
        import: luminus_terms::Import,
    ) -> (&'s std::sync::Arc<Block>, luminus_terms::Member) {
        match self {
            Self::Frozen(frozen) => frozen.imported(import),
            Self::Writer(writer) => writer.imported(import),
        }
    }
}

impl Read for Work<'_> {
    type Unknown = Unknown;

    fn solution(&self, unknown: Unknown) -> Option<Term> {
        match self {
            Self::Frozen(_) => None,
            Self::Writer(writer) => writer.solution(unknown),
        }
    }

    fn form(&self, term: Term) -> Form<'_, Unknown> {
        match self {
            Self::Frozen(frozen) => frozen.form(term).with_unknown(|never| match never {}),
            Self::Writer(writer) => writer.form(term),
        }
    }

    fn branch_form(&self, branch: luminus_terms::Branch) -> luminus_terms::BranchForm<'_> {
        match self {
            Self::Frozen(frozen) => frozen.branch_form(branch),
            Self::Writer(writer) => writer.branch_form(branch),
        }
    }

    fn text(&self, name: Name) -> &str {
        match self {
            Self::Frozen(frozen) => frozen.text(name),
            Self::Writer(writer) => writer.text(name),
        }
    }

    fn free_range(&self, term: Term) -> u32 {
        match self {
            Self::Frozen(frozen) => frozen.free_range(term),
            Self::Writer(writer) => writer.free_range(term),
        }
    }

    fn tag(&self, term: Term) -> luminus_terms::Tag {
        match self {
            Self::Frozen(frozen) => frozen.tag(term),
            Self::Writer(writer) => writer.tag(term),
        }
    }

    fn declaration(&self, member: luminus_terms::Member) -> Option<luminus_terms::Declaration> {
        match self {
            Self::Frozen(frozen) => frozen.declaration(member),
            Self::Writer(writer) => writer.declaration(member),
        }
    }

    fn constructors(&self, former: luminus_terms::Member) -> &[luminus_terms::Member] {
        match self {
            Self::Frozen(frozen) => frozen.constructors(former),
            Self::Writer(writer) => writer.constructors(former),
        }
    }

    fn height(&self, member: luminus_terms::Member) -> u32 {
        match self {
            Self::Frozen(frozen) => frozen.height(member),
            Self::Writer(writer) => writer.height(member),
        }
    }

    fn stated(&self, member: luminus_terms::Member) -> Option<&luminus_terms::Stated> {
        match self {
            Self::Frozen(frozen) => frozen.stated(member),
            Self::Writer(writer) => writer.stated(member),
        }
    }

    fn acts(&self, member: luminus_terms::Member) -> Option<luminus_terms::Acts> {
        match self {
            Self::Frozen(frozen) => frozen.acts(member),
            Self::Writer(writer) => writer.acts(member),
        }
    }

    fn written(&self, member: luminus_terms::Member) -> Option<luminus_terms::Written> {
        match self {
            Self::Frozen(frozen) => frozen.written(member),
            Self::Writer(writer) => writer.written(member),
        }
    }

    fn of_site(&self, site: Site) -> luminus_terms::OfSite {
        match self {
            Self::Frozen(frozen) => frozen.of_site(site),
            Self::Writer(writer) => writer.of_site(site),
        }
    }

    fn defined(&self, site: Site) -> Option<&[luminus_terms::Atom]> {
        match self {
            Self::Frozen(frozen) => frozen.defined(site),
            Self::Writer(writer) => writer.defined(site),
        }
    }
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
    pub(crate) fn new(block: &'s Block) -> Self {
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

/// What may not end a part holds, carried to the part that stands for it.
#[derive(Clone, Debug)]
pub struct HoldsWhat(Option<Box<Holding>>);

/// A term of the block in work that a rule typed, its type, and where it
/// was made. Only a rule makes one (the top of this module).
#[must_use]
pub struct Typed {
    pub(crate) term: Term,
    pub(crate) type_: Value,
    pub(crate) made: Made,
    /// Its value, once a rule asked it, with the count of drops of the
    /// region it was found at (`Check::value`). It is derived from the
    /// term and the environment, so it can only save work.
    pub(crate) value: std::cell::Cell<Option<(Value, u64)>>,
    /// What may not end its value holds, where it is a definition that
    /// holds some, or a call or a field of one: whoever takes it says
    /// where it stands (`holds.rs`). It is given where the part is made
    /// (`Check::typed`), and a part made of another moves it whole, so no
    /// rule sets it after and none can forget to.
    holding: Option<Box<Holding>>,
}

impl std::fmt::Debug for Typed {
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
    /// (`Check::part_begins`): the rule that takes it places them.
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

impl Typed {
    /// Its type.
    #[must_use]
    pub fn type_(&self) -> Value {
        self.type_
    }

    /// How many binders were open in the writer where it was made.
    pub(crate) fn depth(&self) -> u32 {
        self.made.depth
    }

    /// Its term, to read. A term alone is no part of any rule.
    #[must_use]
    pub(crate) fn term(&self) -> Term {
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
    /// record of its own (`Check::part_begins`), or logged nothing. A part a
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
pub struct Mismatched(pub Typed, pub Value);

/// A part at the type asked, or given back where its type differs.
pub type Checked = Result<Typed, Mismatched>;

impl From<Mismatched> for Refusal {
    fn from(Mismatched(part, expected): Mismatched) -> Self {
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
pub type Checking<'s> = Next<CheckedWaits>;

/// Where the rule of a part found where a type is asked stopped at a
/// comparison that is blocked: the part, and the type asked.
pub struct CheckedWaits {
    found: Typed,
    expected: Expected,
}

impl CheckedWaits {
    /// The part, at the type asked.
    fn at_type(self) -> Typed {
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

impl GoesOn for CheckedWaits {
    type Step = Checked;

    fn go_on<'s>(self, _: &mut Check<'s>) -> Result<Checked, Refusal> {
        Ok(Ok(self.at_type()))
    }

    /// Two types found apart once the driver answered: the part given
    /// back, as where they are apart at once.
    fn refused<'s>(self, _: &mut Check<'s>, refusal: Refusal) -> Result<Checked, Refusal> {
        match refusal {
            refusal if refusal.is_mismatch() => Ok(Err(Mismatched(self.found, self.expected.0))),
            refusal => Err(refusal),
        }
    }
}

impl crate::rules::undecided::sealed::Sealed for CheckedWaits {}

/// The type a rule asks a part at. Only a rule makes one, so a driver
/// hands down the type the rule wanted there and no other.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Expected(pub(crate) Value);

impl Expected {
    pub(crate) fn of(type_: Value) -> Self {
        Self(type_)
    }

    /// The type.
    #[must_use]
    pub fn type_(&self) -> Value {
        self.0
    }
}

impl<'s> Check<'s> {
    /// A new site of the block in work, kept with the spot the driver
    /// stands at, in the order made (`Check::sites_made`).
    ///
    /// # Errors
    ///
    /// `Malformed` for a run that writes nothing.
    pub(crate) fn new_site(&mut self) -> Result<Site, Wrong> {
        let site = self.work.site().ok_or(Wrong::Malformed)?;
        if std::env::var("LVALL").is_ok() {
            let bt = format!("{}", std::backtrace::Backtrace::force_capture());
            let frames: Vec<&str> = bt
                .lines()
                .filter(|line| {
                    line.contains("luminus_")
                        && !line.contains(" at ")
                        && !line.contains("closure")
                        && !line.contains("new_site")
                })
                .take(12)
                .map(|line| {
                    let mut parts = line.trim().rsplit("::");
                    let last = parts.next().unwrap_or(line);
                    if last.len() == 17 && last.starts_with('h') {
                        parts.next().unwrap_or(last)
                    } else {
                        last
                    }
                })
                .collect();
            eprintln!("LVSITE {} {}", site.index(), frames.join(" < "));
        }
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
        node: Fresh,
        value: Value,
        type_: Value,
        slot: impl FnOnce(Form<'_, Unknown>) -> Option<Term>,
    ) -> Result<Term, Refusal> {
        match Self::existing(node) {
            Some((term, _)) => Ok(slot(self.work.form(term)).ok_or(Wrong::Malformed)?),
            None => self.write_back(value, type_, &[]),
        }
    }

    /// Whether the check writes the block in work: what only a writer
    /// does.
    pub(crate) fn writes(&self) -> bool {
        self.work.writes()
    }

    /// The term and the environment of a node that exists, as the
    /// kernel's driver read it; none for a node to write.
    pub(crate) fn existing(node: Fresh) -> Option<(Term, Environment)> {
        node.existing()
    }

    /// A node to write, for a check that writes; none for one that reads.
    pub(crate) fn fresh(&self) -> Option<Fresh> {
        self.work.fresh()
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
        value: Value,
        type_: Value,
        naming: &[(crate::rules::value::Local, u32)],
    ) -> Result<Term, Refusal> {
        if !self.writes() {
            return Err(Wrong::Malformed.into());
        }
        let term = self.stated_value(value, type_, naming)?;
        self.levels_of_written(term, naming);
        Ok(term)
    }

    /// Reads a term a rule wrote back for the facts about levels its
    /// typing asks, where the check keeps them: the rule computed the
    /// value and typed no term, and the mentions quote wrote are read at
    /// sites of their own, whose levels are what the typing of the term
    /// asks of them. Read aside: what the reading made and logged is
    /// taken back, and the facts stay. A term whose reading waits or is
    /// refused keeps none. O(the term).
    fn levels_of_written(&mut self, term: Term, naming: &[(crate::rules::value::Local, u32)]) {
        if !self.keeps_facts() {
            return;
        }
        let Ok(environment) = self.environment_naming(naming) else {
            return;
        };
        let trial = self.checkpoint();
        let reading = std::mem::replace(&mut self.reading_back, false);
        let read = self.read_at(term, environment, crate::rules::entries::ReadAs::Inferred);
        self.reading_back = reading;
        match read {
            Ok(_) => self.rollback_keeping_levels(trial),
            Err(_) => self.rollback(trial),
        }
    }

    /// The node of a term the kernel's driver reads.
    pub(crate) fn read_node(term: Term, environment: Environment) -> Fresh {
        Fresh::read(term, environment)
    }

    /// The type a rule asks a part at.
    pub(crate) fn expected(&self, type_: Value) -> Expected {
        Expected(type_)
    }

    /// A typed term a rule answers: its node, written or read, of a type,
    /// standing where the node does, and what its value holds that may
    /// not end (`holds.rs`), which the rule says as it makes the part.
    pub(crate) fn typed(
        &mut self,
        node: Fresh,
        type_: Value,
        holding: Option<Box<Holding>>,
        make: impl FnOnce(&mut TermBuilder<'_>) -> Term,
    ) -> Typed {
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
    pub(crate) fn take(&mut self, part: &Typed) -> Result<(), Wrong> {
        self.take_place(part)?;
        // What may not end it holds stands where it is taken.
        self.part_holds_taken(part)
    }

    /// A part a rule takes to read a field of it or to call it, which
    /// gives what it holds that may not end to what the rule makes
    /// (`holds.rs`).
    pub(crate) fn take_passing(&mut self, part: &Typed) -> Result<Option<Box<Holding>>, Wrong> {
        self.take_place(part)?;
        Ok(part.holding.clone())
    }

    pub(crate) fn take_place(&mut self, part: &Typed) -> Result<(), Wrong> {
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
            None if self.writes() && part.made.position != self.position() => {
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
    pub fn value(&mut self, typed: &Typed) -> Result<Value, Wrong> {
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
    pub(crate) fn here(&mut self, typed: &Typed) -> Term {
        let (term, made) = self.work.raise(typed.term, typed.made.depth);
        if let Some(unknown) = made {
            self.give_part(unknown, typed.term, typed.type_, typed.made.environment);
            self.made_as(unknown, crate::rules::entries::MadeAs::Raised);
        }
        term
    }

    /// Places the record of a part here, inside the position a rule
    /// entered for it, where the rule leaves the position before it
    /// gives the part on: whoever takes it later places nothing. O(1).
    pub(crate) fn stands_inside(&mut self, part: &Typed) {
        if let Some(logged) = part.made.logged {
            self.stands(logged);
        }
    }

    /// A part a walk taken up gives, inside `resume`: it stands where the
    /// walk stood, so the events of a part the walk kept from before,
    /// walked apart, are placed here. The answer has none left to place,
    /// and is written as the solution of its unknown (`fill_unknown`).
    /// O(1).
    pub fn taken_up(&mut self, mut part: Typed) -> Typed {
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
    pub fn given_up(&mut self, part: Typed) {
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
    pub fn as_expected(&mut self, type_: &Typed) -> Result<Expected, Refusal> {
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
    pub fn checked(&mut self, found: Typed, expected: Expected) -> Result<Checking<'s>, Refusal> {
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
    pub fn again(&self, typed: &Typed) -> Result<Typed, Wrong> {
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
        type_: Value,
        environment: Environment,
    ) -> Typed {
        let mut part = self.part_now(term, type_, environment);
        part.made.logged = Some(Logged::NOTHING);
        part
    }

    /// A part of a term a rule wrote under the binders open now, read in
    /// an environment, which holds nothing that may not end: no mention
    /// of a definition stands in it as a part.
    pub(crate) fn part_now(&mut self, term: Term, type_: Value, environment: Environment) -> Typed {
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
