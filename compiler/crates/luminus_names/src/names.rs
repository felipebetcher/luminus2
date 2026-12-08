//! What a block gives the blocks after it, the names of a file, the
//! module a file is once it is checked, and the modules of a run.
//!
//! A module is never a term (`language/syntax.md`, Modules and
//! visibility): a path through one is resolved where it is written, to
//! the member it ends in, and the rules are shown a mention of that
//! member. So a module is a table of names, frozen when its file is
//! checked and shared by `Arc`: a file that reaches it copies nothing of
//! it, and reading a field is one lookup, O(1) expected, whatever the
//! module holds.
//!
//! Each name is kept with whether it is `public` and what it stands for: a
//! member, a module, or a definition that failed (`Stands`).
//! `Names::finish` freezes them into the `Module` the file is, which other
//! files read by `Module::field`, one lookup.
//!
//! `Program` is the modules of a run as a file sees them: the roots, what
//! each path reaches, and the module of each block, a value a file is
//! given when it is taken, which holds the modules it reaches and those
//! of the run checked by then, read only through a path, a name or a
//! block the file reaches. What a file reads of the modules below it
//! besides their names, the modules of roles below, whether one states a
//! rule and a module that writes each shape, is `Below`, in its `Header`:
//! a file reads nothing of a module of its run it does not reach, so its
//! module is a fact of its text, its name and the modules below it. The
//! `Header` also says whether the file is under the root `std`, whose
//! declarations may play roles (`luminus_checker_state`, `roles.rs`). A module is ordered among the modules by its
//! height and its name (`Module::order`), the same in every run, for the
//! rank of a definition (LUS2051).
//!
//! The names hold the rules of computation in force: those of the lemmas
//! of the blocks before, in the order of the blocks of the file; the rules
//! on a head of another module are that module's, which the program keeps
//! by the address of each of its blocks (`Program::rules`). A
//! lemma whose type states `Computes` is asked `rule_stands` once its
//! block is frozen (`luminus_checker`, `definition.rs`), LUS2051 where it is none or where
//! the head of its left side is of another module, and a rule a comparison
//! reads is stated in the block as a mention of its lemma
//! (`luminus_checker_state`, `checker.rs`, `stated`).
//!
//! Visibility is checked here and nowhere else: a name of another module
//! is found through `Module::field`, which answers LUS1005 for one that
//! is not `public` and LUS2011 for one the module has not, and a
//! constructor through `Checker::may_write`.

use std::sync::{Arc, OnceLock};

use luminus_abstract_syntax::{Node, Statement, Text};
use luminus_diagnostics::Diagnostic;
use luminus_rules::terms::{AskedBy, Block, Known, Member, Read as _, Target};
use luminus_rules::{Admitted, RowsByBlock, Rules, RulesByBlock, Spot, StatedRow, StatedRows};
use luminus_structures::{Map, PersistentMap, Set};

use crate::role_table::{Role, Roles};

/// A place of a reduced statement: a node, a text (a name or a literal),
/// or, for a fix, the first token written of a node or the token written
/// before it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum At {
    Text(Text),
    Node(Node),
    /// The first token written of a node.
    First(Node),
    /// The token written just before a node.
    Before(Node),
}

/// A place in a file that does not move when the text before its
/// statement changes: a statement by its number, and a node or a text
/// counted from its start.
///
/// A node or a text means something only in its own statement, so a
/// place gives what it names only with that statement (`written_in`): no
/// reader can pair it with another.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Place {
    statement: u32,
    at: At,
}

/// What a place names, with the statement it is counted in.
#[derive(Clone, Copy)]
pub struct WrittenAt<'file> {
    pub statement: Statement<'file>,
    pub at: At,
}

impl Place {
    /// The part `at` of the statement numbered `statement`.
    #[must_use]
    pub fn new(statement: u32, at: At) -> Self {
        Self { statement, at }
    }

    /// The number of the statement the place is counted in.
    #[must_use]
    pub fn statement(self) -> u32 {
        self.statement
    }

    /// What the place names, read in its statement among `statements`,
    /// those of its file. O(1).
    ///
    /// # Panics
    ///
    /// Where the file has no statement of the place's number.
    #[must_use]
    pub fn written_in<'file>(self, statements: &[Statement<'file>]) -> WrittenAt<'file> {
        WrittenAt {
            statement: statements[self.statement as usize],
            at: self.at,
        }
    }

    /// `written_in`, where the statement in work, of the number
    /// `in_work.0`, is read as `in_work.1`: the walk reads the text of a
    /// role's expected type in place of the statement of its attribute
    /// (`luminus_checker`, `expected_types.rs`), and its places name
    /// that text.
    #[must_use]
    pub fn written_where<'file>(
        self,
        statements: &[Statement<'file>],
        in_work: (u32, Statement<'file>),
    ) -> WrittenAt<'file> {
        if self.statement == in_work.0 {
            return WrittenAt {
                statement: in_work.1,
                at: self.at,
            };
        }
        self.written_in(statements)
    }

    /// The spot the rules keep for this place (`luminus_rules`,
    /// `Spot`): the statement above the 34 low bits, then which kind of
    /// place it is in two bits, then the text or the node, which is never
    /// zero, so no place is the spot zero. A statement number below 2^30
    /// fits, which every file of fewer than 2^30 statements gives.
    #[must_use]
    pub fn spot(self) -> Spot {
        let (kind, word) = match self.at {
            At::Text(text) => (0, text.word()),
            At::Node(node) => (1, node.word()),
            At::First(node) => (2, node.word()),
            At::Before(node) => (3, node.word()),
        };
        debug_assert!(self.statement < 1 << 30, "a statement number past 2^30");
        Spot(u64::from(self.statement) << 34 | kind << 32 | u64::from(word))
    }

    /// The place a spot the checker gave names; none for zero, which
    /// stands for no place.
    #[must_use]
    pub fn of_spot(spot: Spot) -> Option<Self> {
        #[allow(clippy::cast_possible_truncation)]
        let (statement, kind, word) = ((spot.0 >> 34) as u32, spot.0 >> 32 & 3, spot.0 as u32);
        let at = match kind {
            0 => At::Text(Text::from_word(word)?),
            1 => At::Node(Node::from_word(word)?),
            2 => At::First(Node::from_word(word)?),
            _ => At::Before(Node::from_word(word)?),
        };
        Some(Self { statement, at })
    }
}

/// A constructor of a `type`, by its name; none for the one with no name.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Constructor {
    pub name: Option<String>,
    pub member: Member,
    /// Whether another module may write it.
    pub public: bool,
}

impl Constructor {
    /// The constructor of a name among those of a `type`, by its number:
    /// the one of no name where `name` is none. O(the constructors).
    #[must_use]
    pub fn numbered(
        constructors: &[Self],
        name: Option<&str>,
    ) -> Option<luminus_rules::terms::ConstructorNumber> {
        luminus_rules::terms::ConstructorNumber::each(constructors.len())
            .zip(constructors)
            .find(|(_, constructor)| constructor.name.as_deref() == name)
            .map(|(number, _)| number)
    }
}

/// What a name of a file stands for.
#[derive(Clone)]
pub enum Stands {
    /// A member of a block, of this file or of another: a definition, or
    /// a name bound to a field of a module, which is that field.
    Member(Arc<Block>, Member),
    /// A module.
    Module(Arc<Module>),
    /// A definition that failed and left no type, and where.
    Failed(Failure),
}

/// Where a definition failed and left no type: its module and its
/// statement. A mention of it leads to the error of that statement.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Failure {
    pub module: Arc<str>,
    pub statement: u32,
}

/// What a statement of the top level gives a name.
#[derive(Clone)]
pub enum Gives {
    /// A member of the block of the statement; none where its definition
    /// failed and left no type.
    Own(Option<Member>),
    /// What a path through a module ends in: no member is made.
    Alias(Stands),
}

/// A name a block gives the file.
#[derive(Clone)]
pub struct Export {
    pub name: String,
    /// The statement that brings the name into scope: it is seen from the
    /// statement after.
    pub statement: u32,
    pub public: bool,
    pub gives: Gives,
}

impl Export {
    /// The member of the block the name stands for, where it is one.
    #[must_use]
    pub fn member(&self) -> Option<Member> {
        match self.gives {
            Gives::Own(member) => member,
            Gives::Alias(_) => None,
        }
    }
}

/// A definition that could not be checked, and the first name it
/// mentions that has no type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NotChecked {
    pub name: String,
    pub mentions: String,
    pub statement: u32,
    /// Where the name it mentions failed; none where it is of the same
    /// block, whose error is its own.
    pub failure: Option<Failure>,
}

/// What a lookup of a name in a module found.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Found {
    Public,
    Private,
    Absent,
}

/// A member as the table of instances keys it: the address of its block,
/// zero for the block in work, and its number there.
pub type Key = (usize, Member);

/// The slot of an instance: its trait, and the former at the head of the
/// type the trait is at.
pub type Slot = (Key, Key);

/// What a module holds at a slot: the instance, and the names of its
/// instances whose type failed.
type InModule<'a> = (Option<&'a (Arc<Block>, Member)>, &'a [(String, Failure)]);

/// What checker a block gives. Its block is read through whether
/// it stood (`Standing`), which no caller writes: a block that stood is
/// one the rules admitted, and only `check_block` makes one.
/// What the instance at a number of the language holds as an operation
/// (`operations.rs`): the former of the numbers by its role, the
/// operation, and the member, none where it gives a tuple, an operation
/// of the machine, which is no operator.
pub type NumberOperation = (
    Role,
    crate::operations::Operation,
    Option<(Arc<Block>, Member)>,
);

pub struct CheckedBlock {
    pub standing: Standing,
    pub exports: Vec<Export>,
    /// The constructors of each `type` of the block, by the block and the
    /// member of its former: one a name exports, one a block binds, and
    /// one nothing binds, which is in a block of its own.
    pub types: Vec<(Arc<Block>, Member, Vec<Constructor>)>,
    /// The blocks a `type` that nothing binds was set apart in, each the
    /// block of its shape in the run.
    pub shapes: Vec<Arc<Block>>,
    /// The place of each member of the block, for what the rules say of
    /// it.
    pub places: Vec<Place>,
    pub diagnostics: Vec<Diagnostic<Place>>,
    pub not_checked: Vec<NotChecked>,
    /// The rules of computation its lemmas state, each asked what
    /// LUS2051 asks: they are in force in the blocks after this one.
    pub rules: Vec<luminus_rules::Stood>,
    /// The roles its members play (`luminus_checker_state`, `roles.rs`).
    pub roles: Vec<(Role, Member)>,
    /// The roles it read of other modules, each once: a block that did
    /// not stand rests on their declarations.
    pub roles_read: Vec<Role>,
    /// The instances its members are, each by its slot (`luminus_checker_asking`, `instances.rs`,
    /// The table of instances), a former of the block itself at the
    /// address zero.
    pub instances: Vec<(Slot, Member)>,
    /// The names of the instances of the block whose type failed, which
    /// have no slot: a hole that finds none rests on them.
    pub instances_failed: Vec<(String, u32)>,
    /// The externals that cross to C, in the order they are written.
    pub symbols: Vec<ExternalSymbol>,
    /// The operations of numbers the block read first in its file and the
    /// modules below it (`NumberOperation`).
    pub operations: Vec<NumberOperation>,
}

/// Whether a block stood, with its block.
pub enum Standing {
    /// Every statement stood, and the rules admitted the block, where
    /// one has a member: the block is the one it admitted.
    Stands(Option<Admitted>),
    /// A statement did not stand. The block frozen, where one was, still
    /// gives its names, with the types they kept, to what mentions them.
    Failed(Option<Arc<Block>>),
}

impl CheckedBlock {
    /// Whether every statement stood, and the rules admitted the block
    /// where there is one.
    #[must_use]
    pub fn stands(&self) -> bool {
        matches!(self.standing, Standing::Stands(_))
    }

    /// The block, admitted or not: none where no member has a type.
    #[must_use]
    pub fn block(&self) -> Option<&Arc<Block>> {
        match &self.standing {
            Standing::Stands(admitted) => admitted.as_ref().map(Admitted::block),
            Standing::Failed(block) => block.as_ref(),
        }
    }
}

/// An `external` that crosses to C: its symbol, its C type and where it
/// is written (`language/compilation.md`, Declared functions).
#[derive(Clone, Debug)]
pub struct ExternalSymbol {
    /// The bytes of the symbol.
    pub symbol: Vec<u8>,
    /// Its C type, none where the declaration has none of its own: its
    /// `Type` binders or its keys are known only at each copy.
    pub prototype: Option<luminus_rules::Prototype>,
    /// The declared function, where this is its declaration: its member,
    /// of the block in work while it is checked_block and of the frozen
    /// block after. None for a call at a copy.
    pub member: Option<Member>,
    pub place: Place,
}

pub struct Named {
    pub statement: u32,
    public: bool,
    pub stands: Stands,
}

impl Named {
    /// Whether another module may read the name.
    #[must_use]
    pub fn public(&self) -> bool {
        self.public
    }
}

/// What a file is in its run, said by whoever orders the run.
#[derive(Clone)]
pub struct Header {
    /// The name errors print the module by: its path from a root, or the
    /// path of a file under no root.
    pub name: String,
    /// The longest chain of modules below it. With the name, it is the
    /// place of the module in an order that is a fact of the modules and
    /// not of the run: a module stands after those it reaches, and two
    /// runs that hold two modules order them alike (`Module::order`).
    pub height: u32,
    /// Whether it is a module of the root `std`: its declarations may
    /// play roles (`luminus_checker_state`, `roles.rs`), and its declared functions are
    /// instructions of the backend, no symbols of C.
    pub library: bool,
    /// Its number among the modules of roles of the run, where it is one
    /// (`Roles`).
    pub role_module: Option<u32>,
    /// The modules whose `public` names are bare in the file, below its
    /// own, in the order they are looked in.
    pub bare: Vec<Arc<Module>>,
    /// What the modules the file reaches hold below it.
    pub below: Below,
    /// Whether the file is the root module of a build, whose `main` the
    /// program runs (`language/library.md`, `main`).
    pub root_module: bool,
}

/// What a file reads of the modules below it, directly or through one
/// it reaches, besides their names: so it reads nothing of a module of
/// the run it does not reach, and its check is a fact of the modules
/// below it.
#[derive(Clone, Default)]
pub struct Below {
    /// Whether a module below states a rule of computation.
    rules: bool,
    /// The modules of roles below, as a set of their numbers.
    roles: Vec<u64>,
    /// The members of each module of roles below by the row a rule asks
    /// them by (`luminus_rules`, `stated.rs`), each module once, and
    /// the number of each.
    // tidy(table): no answer: the members of each module of roles below, by the row a rule asks
    // them by
    rows: Vec<Arc<StatedRows>>,
    rows_of: Vec<u32>,
    /// A module below that writes each shape, by the address of its
    /// block: one that holds the names of its constructors, the same in
    /// each. The rules keep one block of a shape for the whole run
    /// (`Admissions::admit_shape`), so the block of a shape a file writes may
    /// be first written by a module it does not reach, which it never
    /// reads.
    // tidy(table): no answer: a module below that writes each shape, by the address of its block
    shapes: PersistentMap<usize, Arc<Module>>,
    /// The cells of static memory the modules below declare
    /// (`language/values.md`, `memory.static`), each once: the program
    /// `main` runs holds the access to each (`language/library.md`,
    /// `main`).
    cells: Vec<(Arc<Block>, Member)>,
}

impl Below {
    /// What is below a file that reaches these modules. O(the modules,
    /// and the modules of roles of the run over 64 for each, the modules
    /// of roles below each, the shapes below each but the first that
    /// another holds as well, the members of each, and the cells of static
    /// memory below each, each compared with those found before).
    #[must_use]
    pub fn of(reached: &[Arc<Module>]) -> Self {
        let mut below = Self::default();
        for module in reached {
            let theirs = &module.names.header.below.shapes;
            if below.shapes.is_empty() {
                below.shapes = theirs.clone();
            } else if !below.shapes.same(theirs) {
                for (address, writer) in theirs.entries() {
                    if below.shapes.get(address).is_none() {
                        below.shapes = below.shapes.with(*address, Arc::clone(writer));
                    }
                }
            }
            for address in module.names.shapes.keys() {
                if below.shapes.get(address).is_none() {
                    below.shapes = below.shapes.with(*address, Arc::clone(module));
                }
            }
        }
        let rows = |below: &mut Self, number: u32, stated: &Arc<StatedRows>| {
            if !below.rows_of.contains(&number) {
                below.rows_of.push(number);
                below.rows.push(Arc::clone(stated));
            }
        };
        for module in reached {
            let theirs = header_cells(module);
            for (block, member) in theirs {
                let known = below
                    .cells
                    .iter()
                    .any(|(known, its)| Arc::ptr_eq(known, &block) && *its == member);
                if !known {
                    below.cells.push((block, member));
                }
            }
        }
        for module in reached {
            let header = &module.names.header;
            below.rules |= header.below.rules || !module.names.rules.is_empty();
            if below.roles.len() < header.below.roles.len() {
                below.roles.resize(header.below.roles.len(), 0);
            }
            for (word, theirs) in below.roles.iter_mut().zip(&header.below.roles) {
                *word |= theirs;
            }
            for (number, stated) in header.below.rows_of.iter().zip(&header.below.rows) {
                rows(&mut below, *number, stated);
            }
            if let Some(number) = header.role_module {
                let word = number as usize / 64;
                if below.roles.len() <= word {
                    below.roles.resize(word + 1, 0);
                }
                below.roles[word] |= 1 << (number % 64);
                rows(&mut below, number, &module.names.rows);
            }
        }
        below
    }

    /// A module below that writes the shape of this block. O(log32 of
    /// the shapes below).
    pub(crate) fn shape(&self, block: usize) -> Option<&Arc<Module>> {
        self.shapes.get(&block)
    }

    /// The cells of static memory the modules below declare.
    #[must_use]
    pub fn cells(&self) -> &[(Arc<Block>, Member)] {
        &self.cells
    }

    /// Whether the module of roles of this number is below.
    pub fn reaches_roles_of(&self, module: u32) -> bool {
        self.roles
            .get(module as usize / 64)
            .is_some_and(|word| word & (1 << (module % 64)) != 0)
    }

    /// The members of each module of roles below by the row a rule asks
    /// them by.
    fn rows(&self) -> &[Arc<StatedRows>] {
        &self.rows
    }
}

/// The cells of static memory of a module and of the modules below it.
/// O(the members of the module and the cells below it).
fn header_cells(module: &Module) -> Vec<(Arc<Block>, Member)> {
    let mut cells = module.names.header.below.cells.clone();
    cells.extend(
        module
            .names
            .cells()
            .map(|(block, member)| (Arc::clone(block), member)),
    );
    cells
}

/// The names of a file that the blocks checked_block so far give. A lookup
/// and an addition are O(1) expected.
pub struct Names {
    pub(crate) header: Header,
    // tidy(table): no answer: what each name of the file stands for, as the blocks added give it
    pub(crate) entries: Map<String, Named>,
    /// The constructors of each `type`, by the address of its block and
    /// its member.
    // tidy(table): no answer: the constructors of each `type` of the blocks added
    pub(crate) types: Map<(usize, Member), Vec<Constructor>>,
    /// The rules of computation in force after the blocks added: those
    /// of the lemmas of each block that stands before, in the order
    /// `blocks` gives the blocks of the file. So the rules a block is
    /// checked_block under are a fact of the file, whatever order a run
    /// takes its blocks in: whoever checks a block gives it the
    /// names of exactly the blocks before it. A rule is stated in the
    /// file of the head of its left side, so these are every rule on a
    /// head of the file, and no rule on any other.
    rules: Rules,
    /// The roles the blocks added play, each with its block and member.
    // tidy(table): no answer: the roles the blocks added play
    pub(crate) roles: Map<Role, (Arc<Block>, Member)>,
    /// The role each member that plays one plays, by the address of its
    /// block: the other way of `roles`, for what prints a member.
    // tidy(table): no answer: the role each member plays, the other way of `roles`
    played: Map<(usize, Member), Role>,
    /// The operations of numbers the blocks added read
    /// (`NumberOperation`), and the operation each member is, by the
    /// address of its block.
    // tidy(table): no answer: the operations of numbers the blocks added read
    numbers: Map<(Role, crate::operations::Operation), Option<(usize, Member)>>,
    // tidy(table): no answer: the operation each member of the blocks added is
    operations: Map<(usize, Member), crate::operations::Operation>,
    /// The members of the blocks added by the row a rule asks them by
    /// (`luminus_rules`, `stated.rs`): each that plays a role a rule
    /// asks by the member it names (`Known::stating`), or that is stated
    /// `Content` or `List`, and each instance the rules read.
    // tidy(table): no answer: the members of the blocks added by the row a rule asks them by
    rows: Arc<StatedRows>,
    /// The symbol of each declared function of the blocks added, by the
    /// address of its block and its member, for a copy that calls it
    /// (`luminus_checker_report`, `copies.rs`).
    // tidy(table): no answer: the symbol of each declared function of the blocks added
    pub(crate) external_symbols: Map<(usize, Member), Vec<u8>>,
    /// The instances the blocks added declare, by their slot: the table of
    /// instances of the file (`luminus_checker`, `operation.rs`).
    // tidy(table): no answer: the instances the blocks added declare, by their slot
    pub(crate) instances: Map<Slot, (Arc<Block>, Member)>,
    /// The instances whose type failed, which have no slot.
    pub(crate) instances_failed: Vec<(String, Failure)>,
    /// The place of each block added among them, by its address: a
    /// definition is above those of the blocks before its own in the
    /// order of the rules.
    // tidy(table): no answer: the place of each block added among them
    order: Map<usize, u32>,
    /// The blocks added, which keeps each address one block's.
    blocks: Vec<Arc<Block>>,
    /// The blocks of the shapes of the `type`s that nothing binds the file
    /// writes, which belong to no module: their constructors are read
    /// through any module below that writes them (`Below`).
    // tidy(table): no answer: the blocks of the shapes the file writes that belong to no module
    shapes: Map<usize, Arc<Block>>,
    /// How the file writes each member a name of it reaches, made the
    /// first time a message asks and forgotten when a block is added
    /// (`written`).
    // tidy(table): an answer read again: how the file writes each member a name of it reaches, made
    // the first time a message asks; `add`, the one change of the names, forgets it
    written: OnceLock<Written>,
}

/// How a file writes each member a name of it reaches, by the address of
/// its block.
type Written = Map<(usize, Member), (Reach, String)>;

/// How a name of a file reaches a member, the nearest first: its own
/// name, a `public` name of a module bare in it, or a `public` name of a
/// module it binds, behind that name.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Reach {
    Own,
    Bare,
    Behind,
}

/// The row a rule asks a member of a block by, where it asks for it by
/// one: what its known name states of the member it names, or the known
/// name alone for `Content` and `List`. O(1).
fn stated_row(block: &Arc<Block>, member: Member) -> Option<StatedRow> {
    let known = block.known(member)?;
    if let Some(row) = row_alone(known) {
        return Some(row);
    }
    let (stating, named) = known.stating()?;
    let named = named.map(|named| match named {
        Target::Own(named) => (block, named),
        Target::Imported(import) => block.imported(import),
    });
    Some(StatedRow::stating(stating, named))
}

/// The row of a known name that names no other member, where a rule
/// asks a member by it: the name alone for `Content`, `List` and the
/// types of `main`, or what it states of no member. O(1).
pub(crate) fn row_alone(known: Known) -> Option<StatedRow> {
    match known.asked_by()? {
        AskedBy::Alone => Some(StatedRow::Alone(known)),
        AskedBy::Stating(stating, None) => Some(StatedRow::Stating(stating, None)),
        AskedBy::Stating(_, Some(_)) => None,
    }
}

impl Stands {
    /// The module, where it stands for one.
    pub fn module(&self) -> &Arc<Module> {
        match self {
            Self::Module(module) => module,
            Self::Member(..) | Self::Failed(_) => unreachable!("asked of what stands for a module"),
        }
    }
}

impl Names {
    /// The blocks added.
    #[must_use]
    pub fn blocks(&self) -> &[Arc<Block>] {
        &self.blocks
    }

    /// The names the blocks added give, each with what it names.
    #[must_use]
    pub fn entries(&self) -> &Map<String, Named> {
        &self.entries
    }

    /// What the file is in its run.
    #[must_use]
    pub fn header(&self) -> &Header {
        &self.header
    }

    /// The instances the blocks added declare, by their slot.
    #[must_use]
    pub fn instances(&self) -> &Map<Slot, (Arc<Block>, Member)> {
        &self.instances
    }

    /// The place of each block added among them, by its address.
    #[must_use]
    pub fn order(&self) -> &Map<usize, u32> {
        &self.order
    }

    /// The roles the blocks added play, each with its block and member.
    #[must_use]
    pub fn roles(&self) -> &Map<Role, (Arc<Block>, Member)> {
        &self.roles
    }

    /// The rules of computation in force after the blocks added.
    #[must_use]
    pub fn rules(&self) -> &Rules {
        &self.rules
    }

    /// The constructors of each `type`, by the address of its block and its member.
    #[must_use]
    pub fn types(&self) -> &Map<(usize, Member), Vec<Constructor>> {
        &self.types
    }

    #[must_use]
    pub fn new(header: Header) -> Self {
        Self {
            header,
            entries: Map::default(),
            types: Map::default(),
            rules: Rules::new(),
            roles: Map::default(),
            played: Map::default(),
            numbers: Map::default(),
            operations: Map::default(),
            rows: Arc::default(),
            external_symbols: Map::default(),
            instances: Map::default(),
            instances_failed: Vec::new(),
            order: Map::default(),
            blocks: Vec::new(),
            shapes: Map::default(),
            written: OnceLock::new(),
        }
    }

    /// How the file writes a member of a block, and how near the name
    /// is: one of its own names bare, a `public` name of a module bare in
    /// it, or one of a module it binds as `module.name`. Where two names
    /// reach it as near, the shorter is taken, then the first in order,
    /// so the same file writes it the same way. The table is made the
    /// first time it is asked, in O(the names of the file and of the
    /// modules it binds or has bare), and each lookup is O(1) expected.
    pub fn written(&self, block: &Arc<Block>, member: Member) -> Option<(Reach, &str)> {
        let table = self.written.get_or_init(|| {
            let mut table = Written::default();
            let mut offer = |key: (usize, Member), reach: Reach, text: String| {
                let better = |kept: &(Reach, String)| {
                    (reach, text.len(), &text) < (kept.0, kept.1.len(), &kept.1)
                };
                match table.get(&key) {
                    Some(kept) if !better(kept) => {}
                    _ => {
                        table.insert(key, (reach, text));
                    }
                }
            };
            let members = |names: &Names| -> Vec<(usize, Member, String, bool)> {
                names
                    .entries
                    .iter()
                    .filter_map(|(name, named)| match &named.stands {
                        Stands::Member(block, member) => Some((
                            Arc::as_ptr(block) as usize,
                            *member,
                            name.clone(),
                            named.public,
                        )),
                        Stands::Module(_) | Stands::Failed(_) => None,
                    })
                    .collect()
            };
            for (address, member, name, _) in members(self) {
                offer((address, member), Reach::Own, name);
            }
            for module in &self.header.bare {
                for (address, member, name, public) in members(&module.names) {
                    if public {
                        offer((address, member), Reach::Bare, name);
                    }
                }
            }
            for (alias, named) in &self.entries {
                if let Stands::Module(module) = &named.stands {
                    for (address, member, name, public) in members(&module.names) {
                        if public {
                            offer((address, member), Reach::Behind, format!("{alias}.{name}"));
                        }
                    }
                }
            }
            table
        });
        table
            .get(&(Arc::as_ptr(block) as usize, member))
            .map(|(reach, text)| (*reach, text.as_str()))
    }

    /// The cells of static memory the blocks added declare
    /// (`Declaration::StaticCell`), in the order of the blocks. O(the
    /// members of the blocks).
    pub fn cells(&self) -> impl Iterator<Item = (&Arc<Block>, Member)> + '_ {
        self.blocks.iter().flat_map(|block| {
            block
                .members()
                .filter(|&member| {
                    block
                        .declaration(member)
                        .and_then(luminus_rules::terms::Declaration::static_cell)
                        .is_some()
                })
                .map(move |member| (block, member))
        })
    }

    /// Adds the names a block gives. A name the file has already keeps
    /// what it stood for.
    pub fn add(&mut self, checked_block: &CheckedBlock) {
        self.written = OnceLock::new();
        if let Some(block) = checked_block.block() {
            let place = self.order.len() as u32;
            self.order.insert(Arc::as_ptr(block) as usize, place);
            self.blocks.push(Arc::clone(block));
        }
        for (block, former, constructors) in &checked_block.types {
            let address = Arc::as_ptr(block) as usize;
            self.types.insert((address, *former), constructors.clone());
        }
        for shape in &checked_block.shapes {
            self.shapes
                .insert(Arc::as_ptr(shape) as usize, Arc::clone(shape));
        }
        for stood in &checked_block.rules {
            self.rules = self.rules.with(Arc::clone(&stood.rule));
            if let Some(order) = &stood.order {
                self.rules = self.rules.ordered(Arc::clone(order));
            }
        }
        for (role, operation, held) in &checked_block.operations {
            let held = held
                .as_ref()
                .map(|(block, member)| (Arc::as_ptr(block) as usize, *member));
            self.numbers.insert((*role, *operation), held);
            if let Some(held) = held {
                self.operations.insert(held, *operation);
            }
        }
        if let Some(block) = checked_block.block() {
            for symbol in &checked_block.symbols {
                if let Some(member) = symbol.member {
                    self.external_symbols
                        .insert((Arc::as_ptr(block) as usize, member), symbol.symbol.clone());
                }
            }
            for (role, member) in &checked_block.roles {
                self.roles.insert(*role, (Arc::clone(block), *member));
                self.played
                    .insert((Arc::as_ptr(block) as usize, *member), *role);
            }
            let instances = checked_block.instances.iter().map(|(_, member)| member);
            for member in checked_block
                .roles
                .iter()
                .map(|(_, member)| member)
                .chain(instances)
            {
                if let Some(row) = stated_row(block, *member) {
                    Arc::make_mut(&mut self.rows).insert(row, (Arc::clone(block), *member));
                }
            }
        }
        if let Some(block) = checked_block.block() {
            let address = Arc::as_ptr(block) as usize;
            for ((trait_, former), member) in &checked_block.instances {
                let own = |(at, member): Key| (if at == 0 { address } else { at }, member);
                self.instances
                    .insert((own(*trait_), own(*former)), (Arc::clone(block), *member));
            }
        }
        for (name, statement) in &checked_block.instances_failed {
            let failure = Failure {
                module: Arc::from(self.header.name.as_str()),
                statement: *statement,
            };
            self.instances_failed.push((name.clone(), failure));
        }
        for export in &checked_block.exports {
            let stands = match (&export.gives, checked_block.block()) {
                (Gives::Own(Some(member)), Some(block)) => {
                    Stands::Member(Arc::clone(block), *member)
                }
                (Gives::Own(_), _) => Stands::Failed(Failure {
                    module: Arc::from(self.header.name.as_str()),
                    statement: export.statement,
                }),
                (Gives::Alias(stands), _) => stands.clone(),
            };
            self.entries
                .entry(export.name.clone())
                .or_insert_with(|| Named {
                    statement: export.statement,
                    public: export.public,
                    stands,
                });
        }
    }

    /// The block of a shape the file wrote, by its address.
    pub fn shape(&self, address: usize) -> Option<&Arc<Block>> {
        self.shapes.get(&address)
    }

    /// The constructors of the former of a block, as the file holds
    /// them: the first member of the block of a shape is its former.
    /// O(1) expected.
    #[must_use]
    pub fn constructors_of(&self, block: &Arc<Block>, former: Member) -> Option<&[Constructor]> {
        self.types
            .get(&(Arc::as_ptr(block) as usize, former))
            .map(Vec::as_slice)
    }

    /// Whether a block added gives the file a name.
    #[must_use]
    pub fn defines(&self, name: &str) -> bool {
        self.entries.contains_key(name)
    }

    /// The module the file is, once every block is added.
    #[must_use]
    pub fn finish(self) -> Arc<Module> {
        Arc::new(Module { names: self })
    }

    /// The statement of the file that gives a member of one of its
    /// blocks a name. O(the names of the file), asked only where an error
    /// writes a fix in front of that statement.
    pub fn statement_of(&self, block: &Arc<Block>, member: Member) -> Option<u32> {
        self.entries
            .values()
            .find(|named| {
                matches!(&named.stands, Stands::Member(held, at) if Arc::ptr_eq(held, block) && *at == member)
            })
            .map(|named| named.statement)
    }

    /// Whether a block is of this file.
    pub fn holds(&self, block: usize) -> bool {
        self.order.contains_key(&block)
    }

    /// Whether a block of the file read the operation of numbers at the
    /// former that plays `role`. O(1) expected.
    #[must_use]
    pub fn number_read(&self, role: Role, operation: crate::operations::Operation) -> bool {
        self.numbers.contains_key(&(role, operation))
    }

    /// The operation of numbers a member is, where a block of the file
    /// read it as one. O(1) expected.
    #[must_use]
    pub fn operation_of(
        &self,
        block: &Arc<Block>,
        member: Member,
    ) -> Option<crate::operations::Operation> {
        self.operations
            .get(&(Arc::as_ptr(block) as usize, member))
            .copied()
    }

    /// The role a member of a block of the file plays, where it plays one.
    /// O(1) expected.
    pub fn role_of(&self, block: &Arc<Block>, member: Member) -> Option<Role> {
        self.played
            .get(&(Arc::as_ptr(block) as usize, member))
            .copied()
    }

    /// Whether a module below the file states a rule of computation.
    fn rules_below(&self) -> bool {
        self.header.below.rules
    }

    /// The members of the file, of the module of each block of another
    /// file and of the modules of roles below by the row a rule asks them
    /// by, for a block of the file added next, and the rows the roles of
    /// the run answer alone (`luminus_rules`, `RowsInForce`).
    #[must_use]
    pub fn rows_in_force<'a>(&'a self, program: &'a Program) -> luminus_rules::RowsInForce<'a> {
        luminus_rules::RowsInForce::new(
            &self.rows,
            program.rows(),
            self.header.below.rows(),
            program.roles.rows(),
        )
    }

    /// The rules of computation in force for a block of the file added
    /// next: those of the blocks of the file before it, and of the
    /// modules below that state one (`luminus_rules`, `InForce`).
    #[must_use]
    pub fn rules_in_force<'a>(&'a self, program: &'a Program) -> luminus_rules::InForce<'a> {
        luminus_rules::InForce::new(&self.rules, self.rules_below().then(|| program.rules()))
    }
}

/// A file that is checked: its names, frozen.
pub struct Module {
    pub(crate) names: Names,
}

impl Drop for Module {
    /// A module holds the modules its names stand for and those that
    /// are bare in it, so a chain of modules that were each dropped by
    /// the one before would nest once for each link. The modules this
    /// one was the last to hold are taken apart in a loop. O(its names).
    // tidy(ends): the modules this one was the last to hold, each held last once
    fn drop(&mut self) {
        let held = |names: &mut Names| -> Vec<Arc<Module>> {
            let mut held = std::mem::take(&mut names.header.bare);
            for named in names.entries.values_mut() {
                if matches!(named.stands, Stands::Module(_))
                    && let Stands::Module(module) = std::mem::replace(
                        &mut named.stands,
                        Stands::Failed(Failure {
                            module: Arc::from(""),
                            statement: 0,
                        }),
                    )
                {
                    held.push(module);
                }
            }
            held
        };
        let mut last = held(&mut self.names);
        while let Some(module) = last.pop() {
            if let Some(mut module) = Arc::into_inner(module) {
                last.extend(held(&mut module.names));
            }
        }
    }
}

impl Module {
    /// The names of the file the module is.
    #[must_use]
    pub fn names(&self) -> &Names {
        &self.names
    }

    /// The name errors print the module by.
    #[must_use]
    pub fn name(&self) -> &str {
        &self.names.header.name
    }

    /// Its place in the order of the modules: by height, then by name.
    /// Two modules of one run have two names, and the order of two is
    /// the same in every run that holds both.
    #[must_use]
    pub fn order(&self) -> (u32, &str) {
        (self.names.header.height, &self.names.header.name)
    }

    /// What a name stands for to another module, and whether it may be
    /// read there. O(1) expected.
    #[must_use]
    pub fn field(&self, name: &str) -> (Found, Option<&Stands>) {
        match self.names.entries.get(name) {
            Some(named) if named.public => (Found::Public, Some(&named.stands)),
            Some(_) => (Found::Private, None),
            None => (Found::Absent, None),
        }
    }

    /// The `public` names, for the names close to one that is none.
    pub fn fields(&self) -> impl Iterator<Item = &str> {
        self.names
            .entries
            .iter()
            .filter(|(_, named)| named.public)
            .map(|(name, _)| name.as_str())
    }

    /// The blocks of the module.
    fn blocks(&self) -> &[Arc<Block>] {
        &self.names.blocks
    }
}

/// What a path from a root reaches.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reached {
    Folder,
    /// A file, by its number in the run.
    File(u32),
}

/// The modules of a run, as the files being checked see them: the scope
/// outside every file. Whoever orders the run fills it: the roots and
/// what each path written reaches before any file is checked, and each
/// module when its file is. A file is checked after the modules it
/// reaches, and is given the value this is when it starts, which holds
/// them: it reads it and never waits, and what is added after is not
/// seen through it.
///
/// A path is found by its text, one lookup for each step, and a module
/// by the address of a block of it, O(log32 of the blocks of the run):
/// nothing here costs the modules or the names of the run, and a copy
/// costs nothing (`PersistentMap`).
#[derive(Clone, Default)]
pub struct Program {
    // tidy(table): no answer: the roots of the paths of the run, fixed before any file is checked
    roots: Arc<Set<String>>,
    // tidy(table): no answer: what each path written reaches, fixed before any file is checked
    paths: Arc<Map<String, Reached>>,
    /// Each module as a path that ends in its file holds it.
    // tidy(table): no answer: each module, by the path that ends in its file, added when its file
    // is checked
    modules: PersistentMap<u32, Stands>,
    /// The module of each block, by the address of the block.
    // tidy(table): no answer: the module of each block, added when its file is checked
    homes: PersistentMap<usize, Arc<Module>>,
    /// Each module, by its name.
    // tidy(table): no answer: each module by its name, added when its file is checked
    named: PersistentMap<String, Arc<Module>>,
    /// The rules of the module of each block of a module that states a
    /// rule, by the address of the block: what the rules read on a head
    /// of another file (`luminus_rules`, `InForce`).
    // tidy(table): no answer: the rules of the module of each block that states one, added when its
    // file is checked
    rules: RulesByBlock,
    /// The members of the module of each block of a module that has any
    /// a rule asks by row, by the address of the block (`luminus_rules`,
    /// `RowsInForce`).
    // tidy(table): no answer: the members by row of the module of each block, added when its file
    // is checked
    rows: RowsByBlock,
    /// The one declaration of each role (`luminus_checker_state`, `roles.rs`).
    pub roles: Arc<Roles>,
    /// The operations of numbers the modules of the run read
    /// (`NumberOperation`), and the operation each member is, by the
    /// address of its block.
    // tidy(table): no answer: the operations of numbers the modules of the run read
    numbers: PersistentMap<(Role, crate::operations::Operation), Option<(usize, Member)>>,
    // tidy(table): no answer: the operation each member of the modules of the run is
    operations: PersistentMap<(usize, Member), crate::operations::Operation>,
}

impl Program {
    /// The module and the statement of the one declaration of a role,
    /// read from the syntax: there whether or not it stood.
    #[must_use]
    pub fn role_declared_at(&self, role: Role) -> Option<(&str, u32)> {
        let (module, statement) = self.roles.declaration(role)?;
        Some((self.roles.name(module), statement))
    }

    /// The roots, by their names, what each path from a root reaches,
    /// the root first and a dot between the steps, and the declarations
    /// of the roles: what the run knows before any file is checked.
    #[must_use]
    pub fn of_paths(
        roots: impl IntoIterator<Item = String>,
        paths: impl IntoIterator<Item = (String, Reached)>,
        roles: Roles,
    ) -> Self {
        Self {
            roots: Arc::new(roots.into_iter().collect()),
            paths: Arc::new(paths.into_iter().collect()),
            roles: Arc::new(roles),
            ..Self::default()
        }
    }

    /// The module a file of the run is. O(its blocks) insertions.
    pub fn add(&mut self, file: u32, module: Arc<Module>) {
        let rules = &module.names.rules;
        for block in module.blocks() {
            let address = Arc::as_ptr(block) as usize;
            self.homes = self.homes.with(address, Arc::clone(&module));
            if !rules.is_empty() {
                self.rules = self.rules.with(address, rules.clone());
            }
            if !module.names.rows.is_empty() {
                self.rows = self.rows.with(address, Arc::clone(&module.names.rows));
            }
        }
        for (&number, &held) in module.names.numbers.iter() {
            self.numbers = self.numbers.with(number, held);
        }
        for (&held, &operation) in module.names.operations.iter() {
            self.operations = self.operations.with(held, operation);
        }
        self.named = self
            .named
            .with(module.name().to_owned(), Arc::clone(&module));
        self.modules = self.modules.with(file, Stands::Module(module));
    }

    pub fn is_root(&self, name: &str) -> bool {
        self.roots.contains(name)
    }

    pub(crate) fn reached(&self, path: &str) -> Option<Reached> {
        self.paths.get(path).copied()
    }

    #[must_use]
    pub fn module(&self, file: u32) -> Option<&Stands> {
        self.modules.get(&file)
    }

    /// Whether a module of the run read the operation of numbers at the
    /// former that plays `role`. O(log32 of those read).
    #[must_use]
    pub fn number_read(&self, role: Role, operation: crate::operations::Operation) -> bool {
        self.numbers.get(&(role, operation)).is_some()
    }

    /// The operation of numbers a member of a module of the run is, where
    /// a module read it as one. O(log32 of the members read).
    #[must_use]
    pub fn operation_of(
        &self,
        block: &Arc<Block>,
        member: Member,
    ) -> Option<crate::operations::Operation> {
        self.operations
            .get(&(Arc::as_ptr(block) as usize, member))
            .copied()
    }

    /// The module of a block of another file.
    pub fn home(&self, block: usize) -> Option<&Arc<Module>> {
        self.homes.get(&block)
    }

    /// The instance a module of the run declares at a slot, and the names
    /// of its instances whose type failed: the module of a block, by its
    /// address. O(1) expected.
    pub(crate) fn instance(&self, address: usize, slot: Slot) -> Option<InModule<'_>> {
        let module = self.home(address)?;
        Some((
            module.names.instances.get(&slot),
            &module.names.instances_failed,
        ))
    }

    /// The members of the module of each block of another file by the row
    /// a rule asks them by, by the address of the block.
    fn rows(&self) -> &RowsByBlock {
        &self.rows
    }

    /// The rules of the module of each block of another file that states
    /// a rule, by the address of the block.
    pub fn rules(&self) -> &RulesByBlock {
        &self.rules
    }
}
