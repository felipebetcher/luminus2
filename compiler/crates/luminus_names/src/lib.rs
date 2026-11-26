//! The names of a run, which both elaborators read: what a block gives
//! the blocks after it, the names of a file, the module a file is once it
//! is checked, the modules of a run, and the roles (`roles.rs`).
//!
//! A module is never a term (`language/syntax.md`, Modules and
//! visibility): a path through one is resolved where it is written, to
//! the member it ends in, and the kernel is shown a mention of that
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
//! given when it is taken, which holds the modules it reaches. What a file
//! reads of the modules below it besides their names, the modules of
//! roles below and whether one states a rule, is `Below`, in its `Header`:
//! a file reads nothing of a module of its run it does not reach, so its
//! module is a fact of its text, its name and the modules below it. The
//! `Header` also says whether the file is under the root `std`, whose
//! declarations may play roles (`roles.rs`). A module is ordered among the
//! modules by its height and its name (`Module::order`), the same in every
//! run, for the rank of a definition (LUS2051).
//!
//! The names hold the rules of computation in force: those of the lemmas
//! of the blocks before, in the order of the blocks of the file; the rules
//! on a head of another module are that module's (`luminus_elaborator`,
//! `Elaboration::rules`). A lemma whose type states `Computes` is asked
//! whether it is a rule once its block is frozen and admitted, by
//! whoever elaborates the block (`rules.rs`), LUS2051 where it is none,
//! and a rule a comparison reads is stated in the block as a mention of
//! its lemma (`luminus_elaborator`, `elaboration.rs`, `stated`).
//!
//! Visibility is checked here and nowhere else: a name of another module
//! is found through `Module::field`, which answers LUS1005 for one that
//! is not `public` and LUS2011 for one the module has not, and a
//! constructor through `Elaboration::may_write` (`luminus_elaborator`).
//! Each lookup of a name in another module is kept
//! (`Elaborated::names_read`).

use std::ops::Range;
use std::sync::Arc;

use luminus_diagnostics::Diagnostic;
use luminus_kernel::{Part, Rules, Symbol};
use luminus_structures::PersistentMap;
use luminus_syntax::{Node, Statement, Token};
use luminus_terms::{Block, Known, Member, Read as _, Stating, Target};

use luminus_structures::{Map, OnDisk, Set};

mod record;
mod roles;
mod rules;
pub use luminus_kernel::Stood;
pub use record::{Recorded, Unrecorded, read as read_record, write as write_record};
pub use roles::{Expected, Role, Roles, declared};
pub use rules::NoRule;

/// A token or a node of a statement.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, OnDisk)]
pub enum At {
    Token(Token),
    Node(Node),
}

/// A place in a file that does not move when the text before its
/// statement changes: a statement by its number, and a token or a node
/// counted from its start.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, OnDisk)]
pub struct Place {
    pub statement: u32,
    pub at: At,
}

impl Place {
    /// The bytes of the place, given its statement.
    #[must_use]
    pub fn bytes(self, statement: Statement<'_>) -> Range<u32> {
        match self.at {
            At::Token(token) => statement.token_bytes(token),
            At::Node(node) => statement.node_bytes(node),
        }
    }
}

/// A constructor of a `type`, by its name; none for the one with no name.
#[derive(Clone, PartialEq, Eq, Debug, OnDisk)]
pub struct Constructor {
    pub name: Option<String>,
    pub member: Member,
    /// Whether another module may write it.
    pub public: bool,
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
#[derive(Clone, PartialEq, Eq, Debug, OnDisk)]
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
#[derive(Clone, PartialEq, Eq, Debug, OnDisk)]
pub struct NotChecked {
    pub name: String,
    pub mentions: String,
    pub statement: u32,
    /// Where the name it mentions failed; none where it is of the same
    /// block, whose error is its own.
    pub failure: Option<Failure>,
}

/// A part of a member of another block that the rules read.
#[derive(Clone, Debug)]
pub struct ReadOf {
    pub block: Arc<Block>,
    pub member: Member,
    pub part: Part,
}

/// What a lookup of a name in a module found.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, OnDisk)]
pub enum Found {
    Public,
    Private,
    Absent,
}

/// A name looked up in another module, and what was found: a check of
/// the file holds for as long as each lookup answers the same.
#[derive(Clone)]
pub struct NameRead {
    pub module: Arc<Module>,
    pub name: String,
    pub found: Found,
}

/// A member as the table of instances keys it: the address of its block,
/// zero for the block in work, and its number there.
pub type Key = (usize, Member);

/// The slot of an instance: its trait, and the former at the head of the
/// type the trait is at.
pub type Slot = (Key, Key);

/// What the table of instances holds at a slot, of the blocks before the
/// one in work (`Names::instance_at`).
#[derive(Clone, Copy)]
pub enum InstanceAt<'n> {
    /// The instance, a member of a block admitted.
    Declared(&'n Arc<Block>, Member),
    /// None, where an instance that failed is at the slot, or may be:
    /// its name, and where it failed. One that failed keeps the slot its
    /// declaration names; one with no slot known may be at any.
    RestsOn(&'n str, &'n Failure),
    Absent,
}

/// What a module holds at a slot: the instance, and the names of its
/// instances whose type failed.
pub type InModule<'a> = (Option<&'a (Arc<Block>, Member)>, &'a [FailedInstance]);

/// An instance whose definition failed: the slot its declared type is at,
/// where its type stood, and its name and where it failed. It keeps its
/// slot, so a binder that looks there rests on it; one with no slot may be
/// at any (`language/tokens.md`, The table of instances).
pub type FailedInstance = (Option<Slot>, String, Failure);

/// What elaborating a block gives.
pub struct Elaborated {
    /// The block proposed; none where no member has a type.
    pub block: Option<Arc<Block>>,
    /// Whether every statement was elaborated, so that the kernel is
    /// asked. A block that is not whole still gives its names, with the
    /// types they kept, to what mentions them.
    pub whole: bool,
    pub exports: Vec<Export>,
    /// The constructors of each `type` of the block, by the block and the
    /// member of its former: one a name exports, one a block binds, and
    /// one nothing binds, which is in a block of its own.
    pub types: Vec<(Arc<Block>, Member, Vec<Constructor>)>,
    /// The blocks a `type` that nothing binds was set apart in, each the
    /// block of its shape in the run.
    pub shapes: Vec<Arc<Block>>,
    /// The place of each member of the block, for what the kernel says of
    /// it.
    pub places: Vec<Place>,
    pub diagnostics: Vec<Diagnostic<Place>>,
    pub not_checked: Vec<NotChecked>,
    /// What the rules read of other blocks, each part once, in the order
    /// first read.
    pub reads: Vec<ReadOf>,
    /// The names looked up in other modules, each once, in the order
    /// first looked up. With `reads`, this is all the block depended on
    /// outside its file: a name at a module, and a part of a member.
    pub names_read: Vec<NameRead>,
    /// The rules of computation its lemmas state, each asked what
    /// LUS2051 asks: they are in force in the blocks after this one.
    pub rules: Vec<luminus_kernel::Stood>,
    /// The roles its members play (`roles.rs`).
    pub roles: Vec<(Role, Member)>,
    /// The roles it read of other modules, each once: with `reads` and
    /// `names_read`, what it depended on outside its file.
    pub roles_read: Vec<Role>,
    /// The instances its members are, each by its slot
    /// (`luminus_elaborator`, `operators.rs`, The table of instances), a
    /// former of the block itself at the address zero.
    pub instances: Vec<(Slot, Member)>,
    /// The instances of the block that failed, each with the slot its
    /// type is at where it stood, else the slot its declaration names
    /// where the names it writes say one (`luminus_elaboration`,
    /// `said.rs`), a former of the block itself at the address zero, and
    /// its name and statement: a hole that looks at its slot, or at any
    /// where it has none, rests on it.
    pub instances_failed: Vec<(Option<Slot>, String, u32)>,
    /// The externals that cross to C, in the order they are written.
    pub symbols: Vec<ExternalSymbol>,
    /// What was found wrong that no diagnostic of the language says yet,
    /// each at its place. A block with one is not whole.
    pub unsaid: Vec<Unsaid<Place>>,
}

/// What the elaborator's core found wrong with a block and cannot say as a
/// diagnostic of the language yet (`language/errors.md`): a fault no one
/// code says, a form it has no rule for, or a run that ended with no
/// verdict. Today's elaborator says none.
#[derive(Clone, Debug, OnDisk)]
pub struct Unsaid<P> {
    pub place: P,
    pub why: Unsayable,
}

impl<P> Unsaid<P> {
    /// The same, at the place `at` maps its place to.
    pub fn map_place<Q>(self, at: impl FnOnce(P) -> Q) -> Unsaid<Q> {
        Unsaid {
            place: at(self.place),
            why: self.why,
        }
    }
}

/// Why no diagnostic says what was found, with the name of what it is.
#[derive(Clone, PartialEq, Eq, Hash, Debug, OnDisk)]
pub enum Unsayable {
    /// A fault of a kind no one code of the language is settled for.
    Uncoded(String),
    /// A form the elaborator has no rule for yet.
    Unwritten(String),
    /// A form the checker has no rule for yet, or a rule of a feature it
    /// does not have.
    Unread(String),
    /// The run gave no verdict the core can say: it reached its bound of
    /// steps, the engine faulted or refused with no fault, it froze no
    /// block, or it panicked.
    Stopped(String),
}

impl Unsayable {
    /// The name of its kind.
    #[must_use]
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Uncoded(_) => "uncoded",
            Self::Unwritten(_) => "unwritten",
            Self::Unread(_) => "unread",
            Self::Stopped(_) => "stopped",
        }
    }

    /// What it names.
    #[must_use]
    pub fn what(&self) -> &str {
        match self {
            Self::Uncoded(what)
            | Self::Unwritten(what)
            | Self::Unread(what)
            | Self::Stopped(what) => what,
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
    pub prototype: Option<luminus_terms::crossing::Prototype>,
    /// The declared function, where this is its declaration: its member,
    /// of the block in work while it is elaborated and of the frozen
    /// block after. None for a call at a copy.
    pub member: Option<Member>,
    pub place: Place,
}

pub struct Named {
    pub statement: u32,
    pub public: bool,
    pub stands: Stands,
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
    /// play roles (`roles.rs`), and its declared functions are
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
}

impl Below {
    /// What is below a file that reaches these modules. O(the modules,
    /// and the modules of roles of the run over 64 for each).
    #[must_use]
    pub fn of(reached: &[Arc<Module>]) -> Self {
        let mut below = Self::default();
        for module in reached {
            let header = &module.names.header;
            below.rules |= header.below.rules || !module.names.rules.is_empty();
            if below.roles.len() < header.below.roles.len() {
                below.roles.resize(header.below.roles.len(), 0);
            }
            for (word, theirs) in below.roles.iter_mut().zip(&header.below.roles) {
                *word |= theirs;
            }
            if let Some(number) = header.role_module {
                let word = number as usize / 64;
                if below.roles.len() <= word {
                    below.roles.resize(word + 1, 0);
                }
                below.roles[word] |= 1 << (number % 64);
            }
        }
        below
    }

    /// Whether the module of roles of this number is below.
    pub fn reaches_roles_of(&self, module: u32) -> bool {
        self.roles
            .get(module as usize / 64)
            .is_some_and(|word| word & (1 << (module % 64)) != 0)
    }
}

/// The names of a file that the blocks elaborated so far give. A lookup
/// and an addition are O(1) expected.
pub struct Names {
    pub header: Header,
    pub entries: Map<String, Named>,
    /// The constructors of each `type`, by the address of its block and
    /// its member.
    pub types: Map<(usize, Member), Vec<Constructor>>,
    /// The rules of computation in force after the blocks added: those
    /// of the lemmas of each block that stands before, in the order
    /// `blocks` gives the blocks of the file. So the rules a block is
    /// elaborated under are a fact of the file, whatever order a run
    /// takes its blocks in: whoever elaborates a block gives it the
    /// names of exactly the blocks before it. A rule is stated in the
    /// file of the head of its left side, so these are every rule on a
    /// head of the file, and no rule on any other.
    pub rules: Rules,
    /// The roles the blocks added play, each with its block and member.
    pub roles: Map<Role, (Arc<Block>, Member)>,
    /// The role each member that plays one plays, by the address of its
    /// block: the other way of `roles`, for what prints a member.
    played: Map<(usize, Member), Role>,
    /// The role of each member that plays one a rule asks for by the
    /// member it names (`Known::stating`), by that kind and the address
    /// of the block and the member named: how the run answers
    /// `Run::stated` (`luminus_elaborator`, `elaboration.rs`).
    pub stated: Map<(Stating, Option<(usize, Member)>), Role>,
    /// The symbol of each declared function of the blocks added, by the
    /// address of its block and its member, for a copy that calls it
    /// (`luminus_elaborator`, `copies.rs`).
    pub external_symbols: Map<(usize, Member), Vec<u8>>,
    /// The instances the blocks added declare, by their slot: the table of
    /// instances of the file (`luminus_elaborator`, `operators.rs`).
    pub instances: Map<Slot, (Arc<Block>, Member)>,
    /// The instances that failed, each at its slot where its type stood.
    pub instances_failed: Vec<FailedInstance>,
    /// The place of each block added among them, by its address: a
    /// definition is above those of the blocks before its own in the
    /// order of the rules.
    pub order: Map<usize, u32>,
    /// The blocks added, which keeps each address one block's.
    pub blocks: Vec<Arc<Block>>,
    /// The blocks of the shapes of the `type`s that nothing binds the file
    /// writes, which belong to no module: their constructors are read
    /// through any module that writes them (`Program::add`).
    shapes: Map<usize, Arc<Block>>,
    /// How the file writes each member a name of it reaches, offered
    /// each name as it comes (`offer`): the bare modules' when the names
    /// are made, and each name a block adds, with the names of a module
    /// it binds.
    written: Written,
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

impl Stands {
    /// The module, where it stands for one.
    pub fn module(&self) -> &Arc<Module> {
        match self {
            Self::Module(module) => module,
            _ => unreachable!("asked of what stands for a module"),
        }
    }
}

impl Names {
    #[must_use]
    pub fn new(header: Header) -> Self {
        let mut names = Self {
            header,
            entries: Map::default(),
            types: Map::default(),
            rules: Rules::new(),
            roles: Map::default(),
            played: Map::default(),
            stated: Map::default(),
            external_symbols: Map::default(),
            instances: Map::default(),
            instances_failed: Vec::new(),
            order: Map::default(),
            blocks: Vec::new(),
            shapes: Map::default(),
            written: Written::default(),
        };
        let bare: Vec<Arc<Module>> = names.header.bare.clone();
        for module in &bare {
            for (address, member, name) in public_members(&module.names) {
                names.offer((address, member), Reach::Bare, name);
            }
        }
        names
    }

    /// `text` offered as how the file writes the member `key`, as near
    /// as `reach`: kept where no name reaches it nearer, or as near and
    /// shorter, or as near, as short and first in order.
    fn offer(&mut self, key: (usize, Member), reach: Reach, text: String) {
        let better =
            |kept: &(Reach, String)| (reach, text.len(), &text) < (kept.0, kept.1.len(), &kept.1);
        match self.written.get(&key) {
            Some(kept) if !better(kept) => {}
            _ => {
                self.written.insert(key, (reach, text));
            }
        }
    }

    /// How the file writes a member of a block, and how near the name
    /// is: one of its own names bare, a `public` name of a module bare in
    /// it, or one of a module it binds as `module.name`. Where two names
    /// reach it as near, the shorter is taken, then the first in order,
    /// so the same file writes it the same way. The table grows with the
    /// names, each offered once (`offer`), and each lookup is O(1)
    /// expected.
    pub fn written(&self, block: &Arc<Block>, member: Member) -> Option<(Reach, &str)> {
        self.written
            .get(&(Arc::as_ptr(block) as usize, member))
            .map(|(reach, text)| (*reach, text.as_str()))
    }

    /// The constructors of a `type` of another block, by its block and
    /// its member, as the file reads them. O(1) expected.
    #[must_use]
    pub fn constructors(&self, block: &Arc<Block>, member: Member) -> &[Constructor] {
        self.types
            .get(&(Arc::as_ptr(block) as usize, member))
            .map_or(&[], Vec::as_slice)
    }

    /// What a name of the file stands for where the statement `before`
    /// stands: a name a statement before it gives. O(1) expected.
    #[must_use]
    pub fn named_before(&self, written: &str, before: u32) -> Option<&Stands> {
        self.entries
            .get(written)
            .filter(|named| named.statement < before)
            .map(|named| &named.stands)
    }

    /// What a `public` name of a module bare in the file stands for, in
    /// the first that has it. O(the modules bare in it) expected.
    #[must_use]
    pub fn bare(&self, written: &str) -> Option<&Stands> {
        self.header
            .bare
            .iter()
            .find_map(|module| module.field(written).1)
    }

    /// The name errors print the module of the file by.
    #[must_use]
    pub fn module_name(&self) -> &str {
        &self.header.name
    }

    /// Adds the names a block gives. A name the file has already keeps
    /// what it stood for.
    pub fn add(&mut self, elaborated: &Elaborated) {
        if let Some(block) = &elaborated.block {
            let place = self.order.len() as u32;
            self.order.insert(Arc::as_ptr(block) as usize, place);
            self.blocks.push(Arc::clone(block));
        }
        for (block, former, constructors) in &elaborated.types {
            let address = Arc::as_ptr(block) as usize;
            self.types.insert((address, *former), constructors.clone());
        }
        for shape in &elaborated.shapes {
            self.shapes
                .insert(Arc::as_ptr(shape) as usize, Arc::clone(shape));
        }
        for stood in &elaborated.rules {
            self.rules = self.rules.with(Arc::clone(&stood.rule));
            if let Some(order) = &stood.order {
                self.rules = self.rules.ordered(Arc::clone(order));
            }
        }
        if let Some(block) = &elaborated.block {
            for symbol in &elaborated.symbols {
                if let Some(member) = symbol.member {
                    self.external_symbols
                        .insert((Arc::as_ptr(block) as usize, member), symbol.symbol.clone());
                }
            }
            for (role, member) in &elaborated.roles {
                self.roles.insert(*role, (Arc::clone(block), *member));
                self.played
                    .insert((Arc::as_ptr(block) as usize, *member), *role);
                if let Some((stating, named)) = block.known(*member).and_then(Known::stating) {
                    let named = named.map(|named| {
                        let (of, named) = match named {
                            Target::Own(named) => (block, named),
                            Target::Imported(import) => block.imported(import),
                        };
                        (Arc::as_ptr(of) as usize, named)
                    });
                    self.stated.insert((stating, named), *role);
                }
            }
        }
        if let Some(block) = &elaborated.block {
            let address = Arc::as_ptr(block) as usize;
            for ((trait_, former), member) in &elaborated.instances {
                let own = |(at, member): Key| (if at == 0 { address } else { at }, member);
                self.instances
                    .insert((own(*trait_), own(*former)), (Arc::clone(block), *member));
            }
        }
        for (slot, name, statement) in &elaborated.instances_failed {
            let failure = Failure {
                module: Arc::from(self.header.name.as_str()),
                statement: *statement,
            };
            self.instances_failed.push((*slot, name.clone(), failure));
        }
        for export in &elaborated.exports {
            let stands = match (&export.gives, &elaborated.block) {
                (Gives::Own(Some(member)), Some(block)) => {
                    Stands::Member(Arc::clone(block), *member)
                }
                (Gives::Own(_), _) => Stands::Failed(Failure {
                    module: Arc::from(self.header.name.as_str()),
                    statement: export.statement,
                }),
                (Gives::Alias(stands), _) => stands.clone(),
            };
            if self.entries.contains_key(&export.name) {
                continue;
            }
            match &stands {
                Stands::Member(block, member) => {
                    let key = (Arc::as_ptr(block) as usize, *member);
                    self.offer(key, Reach::Own, export.name.clone());
                }
                Stands::Module(module) => {
                    for (address, member, name) in public_members(&module.names) {
                        let text = format!("{}.{name}", export.name);
                        self.offer((address, member), Reach::Behind, text);
                    }
                }
                Stands::Failed(_) => {}
            }
            self.entries.insert(
                export.name.clone(),
                Named {
                    statement: export.statement,
                    public: export.public,
                    stands,
                },
            );
        }
    }

    /// The block of a shape the file wrote, by its address.
    pub fn shape(&self, address: usize) -> Option<&Arc<Block>> {
        self.shapes.get(&address)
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

    /// Whether a block is of this file.
    pub fn holds(&self, block: usize) -> bool {
        self.order.contains_key(&block)
    }

    /// What the table of instances holds at a slot, of the blocks before
    /// the one in work (`language/tokens.md`, The table of instances).
    /// Only the module of the trait or of the former may declare it, and
    /// the one of the two that reaches the other is the only one that can
    /// name both, so the slot is read in the file and in the modules of the
    /// two: no other module may hold it. An instance that failed keeps
    /// the slot it was filed at, and one filed with none may be the one:
    /// what reads the slot rests on either. One lookup, shared
    /// by the elaborator of today and the core. O(1) expected: three
    /// lookups, and a walk of the instances that failed in the modules
    /// looked at.
    pub fn instance_at<'n>(&'n self, program: &'n Program, slot: Slot) -> InstanceAt<'n> {
        if let Some((block, member)) = self.instances.get(&slot) {
            return InstanceAt::Declared(block, *member);
        }
        let own = |address: usize| address == 0 || self.holds(address);
        let first = |failed: &'n [FailedInstance]| {
            failed
                .iter()
                .find(|(at, _, _)| at.is_none_or(|at| at == slot))
                .map(|(_, name, failure)| (name.as_str(), failure))
        };
        let mut rests = None;
        if own(slot.0.0) || own(slot.1.0) {
            rests = first(&self.instances_failed);
        }
        for address in [slot.0.0, slot.1.0] {
            if own(address) {
                continue;
            }
            if let Some((found, failed)) = program.instance(address, slot) {
                if let Some((block, member)) = found {
                    return InstanceAt::Declared(block, *member);
                }
                rests = rests.or(first(failed));
            }
        }
        match rests {
            Some((name, failure)) => InstanceAt::RestsOn(name, failure),
            None => InstanceAt::Absent,
        }
    }

    /// The role a member of a block of the file plays, where it plays one.
    /// O(1) expected.
    pub fn role_of(&self, block: &Arc<Block>, member: Member) -> Option<Role> {
        self.played
            .get(&(Arc::as_ptr(block) as usize, member))
            .copied()
    }

    /// The role a member of a block before the one in work plays: from
    /// the roles of the file, or of the module that holds its block. O(1)
    /// expected.
    pub fn played(&self, program: &Program, block: &Arc<Block>, member: Member) -> Option<Role> {
        self.role_of(block, member).or_else(|| {
            program
                .home(Arc::as_ptr(block) as usize)
                .and_then(|module| module.names.role_of(block, member))
        })
    }

    /// Whether the file may write `constructor` of a `type` of `block`: one
    /// of a block another module holds is written only where that module
    /// exports it. O(1) expected.
    pub fn may_write(
        &self,
        program: &Program,
        block: &Arc<Block>,
        constructor: &Constructor,
    ) -> bool {
        constructor.public || program.home(Arc::as_ptr(block) as usize).is_none()
    }

    /// The constructors of `member`, a `type` of `block`, as the module
    /// that holds the block knows them: this file, another module of the
    /// run, or the shape of one. O(1) expected.
    pub fn constructors_of<'n>(
        &'n self,
        program: &'n Program,
        block: &Arc<Block>,
        member: Member,
    ) -> &'n [Constructor] {
        let address = Arc::as_ptr(block) as usize;
        let names = match program.home(address) {
            Some(module) => &module.names,
            None => self,
        };
        let key = (address, member);
        names
            .types
            .get(&key)
            .or_else(|| program.shape(address)?.names.types.get(&key))
            .map_or(&[], Vec::as_slice)
    }

    /// The block and the member that play `role` for the file: of a block
    /// of the file before the one in work, or of the module of roles that
    /// declares it where that module is below the file. None where the run
    /// has no declaration of it the file sees. O(1) expected.
    pub fn role_played<'n>(
        &'n self,
        program: &'n Program,
        role: Role,
    ) -> Option<(&'n Arc<Block>, Member)> {
        self.role_looked_up(program, role).0
    }

    /// What `role_played` finds, and whether it read the module of roles
    /// that declares it, which the file then reads.
    pub fn role_looked_up<'n>(
        &'n self,
        program: &'n Program,
        role: Role,
    ) -> (Option<(&'n Arc<Block>, Member)>, bool) {
        if let Some((block, member)) = self.roles.get(&role) {
            return (Some((block, *member)), false);
        }
        let Some((module, _)) = program.roles.declaration(role) else {
            return (None, false);
        };
        if !self.header.below.reaches_roles_of(module) {
            return (None, false);
        }
        let found = match program.module(program.roles.file(module)) {
            Some(Stands::Module(module)) => module
                .names
                .roles
                .get(&role)
                .map(|(block, member)| (block, *member)),
            _ => None,
        };
        (found, true)
    }

    /// Whether a module below the file states a rule of computation.
    pub fn rules_below(&self) -> bool {
        self.header.below.rules
    }

    /// The lemma of each rule of computation conversion reads in force on
    /// `member` of `block`, a block before the one in work: on a head of
    /// the file, the rules of the lemmas of the blocks before; on any
    /// other, those of its module, which are all the rules on it. O(1)
    /// expected to find the head, then O(its rules).
    pub fn rules_on<'n>(
        &'n self,
        program: &'n Program,
        block: &'n Arc<Block>,
        member: Member,
    ) -> impl Iterator<Item = (&'n Arc<Block>, Member)> + 'n {
        let address = Arc::as_ptr(block) as usize;
        let rules = match self.holds(address) {
            true => Some(&self.rules),
            false => program.home(address).map(|module| &module.names.rules),
        };
        rules
            .into_iter()
            .flat_map(move |rules| rules.lemmas_on(block, member))
    }

    /// The member a block reads in the role `stating` of `named`
    /// (`Known::stating`): the instance of a judgment or of `View` at a
    /// former, from the table of instances; any other, the member of the
    /// role a declaration states it plays of `named`, from the file and
    /// the modules of roles below it. The lemma of a rule names itself,
    /// and is no read of a role. None where the names give none.
    #[must_use]
    pub fn stated_member<'n>(
        &'n self,
        program: &'n Program,
        stating: luminus_terms::Stating,
        named: Option<(&Arc<Block>, Member)>,
    ) -> Option<(&'n Arc<Block>, Member)> {
        use luminus_terms::Stating;
        let at_former = |role: Role, (block, former): (&Arc<Block>, Member)| {
            let (trait_block, trait_member) = self.role_played(program, role)?;
            let slot = (
                (Arc::as_ptr(trait_block) as usize, trait_member),
                (Arc::as_ptr(block) as usize, former),
            );
            match self.instance_at(program, slot) {
                InstanceAt::Declared(block, member) => Some((block, member)),
                InstanceAt::RestsOn(..) | InstanceAt::Absent => None,
            }
        };
        match (stating, named) {
            (Stating::Rule, _) => None,
            (Stating::Instance(judgment), Some(named)) => {
                at_former(Role::of_judgment(judgment)?, named)
            }
            (Stating::View, Some(named)) => at_former(Role::View, named),
            _ => {
                let key = (
                    stating,
                    named.map(|(block, member)| (Arc::as_ptr(block) as usize, member)),
                );
                let role = self.stated.get(&key).copied().or_else(|| {
                    (0..program.roles.count()).find_map(|module| {
                        if !self.header.below.reaches_roles_of(module) {
                            return None;
                        }
                        match program.module(program.roles.file(module))? {
                            Stands::Module(found) => found.names.stated.get(&key).copied(),
                            _ => None,
                        }
                    })
                })?;
                self.role_played(program, role)
            }
        }
    }
}

/// The members the `public` names of `names` stand for, each with its
/// name and the address of its block.
fn public_members(names: &Names) -> Vec<(usize, Member, String)> {
    names
        .entries
        .iter()
        .filter_map(|(name, named)| match &named.stands {
            Stands::Member(block, member) if named.public => {
                Some((Arc::as_ptr(block) as usize, *member, name.clone()))
            }
            _ => None,
        })
        .collect()
}

/// A file that is checked: its names, frozen.
pub struct Module {
    pub names: Names,
}

impl Drop for Module {
    /// A module holds the modules its names stand for and those that
    /// are bare in it, so a chain of modules that were each dropped by
    /// the one before would nest once for each link. The modules this
    /// one was the last to hold are taken apart in a loop. O(its names).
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
    roots: Arc<Set<String>>,
    paths: Arc<Map<String, Reached>>,
    /// Each module as a path that ends in its file holds it.
    modules: PersistentMap<u32, Stands>,
    /// The module of each block, by the address of the block.
    homes: PersistentMap<usize, Arc<Module>>,
    /// A module that writes each shape, by the address of its block: one
    /// that holds the names of its constructors, the same in each.
    shapes: PersistentMap<usize, Arc<Module>>,
    /// The one declaration of each role (`roles.rs`).
    pub roles: Arc<Roles>,
}

impl Program {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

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
        for block in module.blocks() {
            self.homes = self
                .homes
                .with(Arc::as_ptr(block) as usize, Arc::clone(&module));
        }
        for address in module.names.shapes.keys() {
            self.shapes = self.shapes.with(*address, Arc::clone(&module));
        }
        self.modules = self.modules.with(file, Stands::Module(module));
    }

    /// A module that writes the shape a block is, which holds the names
    /// of its constructors.
    pub fn shape(&self, block: usize) -> Option<&Arc<Module>> {
        self.shapes.get(&block)
    }

    #[must_use]
    pub fn is_root(&self, name: &str) -> bool {
        self.roots.contains(name)
    }

    #[must_use]
    pub fn reached(&self, path: &str) -> Option<Reached> {
        self.paths.get(path).copied()
    }

    #[must_use]
    pub fn module(&self, file: u32) -> Option<&Stands> {
        self.modules.get(&file)
    }

    /// The module of a block of another file, by the block's address.
    #[must_use]
    pub fn home(&self, block: usize) -> Option<&Arc<Module>> {
        self.homes.get(&block)
    }

    /// A member of a block as the file of `names` writes it, or as its
    /// module's name and its own name there: the same in every run.
    /// O(1) expected.
    #[must_use]
    pub fn member_written(
        &self,
        names: &Names,
        block: &Arc<Block>,
        member: Member,
    ) -> Option<String> {
        if let Some((_, written)) = names.written(block, member) {
            return Some(written.to_owned());
        }
        let module = self.home(Arc::as_ptr(block) as usize)?;
        match module.names.written(block, member) {
            Some((Reach::Own, name)) => Some(format!("{}.{name}", module.name())),
            _ => None,
        }
    }

    /// The instance a module of the run declares at a slot, and the names
    /// of its instances whose type failed: the module of a block, by its
    /// address. O(1) expected.
    pub fn instance(&self, address: usize, slot: Slot) -> Option<InModule<'_>> {
        let module = self.home(address)?;
        Some((
            module.names.instances.get(&slot),
            &module.names.instances_failed,
        ))
    }

    /// The rules on a head of another module.
    pub fn rules(&self, head: Symbol) -> Option<&Rules> {
        self.home(head.block())
            .map(|module| &module.names.rules)
            .filter(|rules| !rules.is_empty())
    }
}
