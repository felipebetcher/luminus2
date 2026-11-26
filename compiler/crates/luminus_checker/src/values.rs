//! The store of values (`scratchpad/kernel-on-machine/design.md`, The
//! store of values): what evaluation makes, interned by shape and shared
//! by every rule.
//!
//! A value is a handle, and two equal values are one handle, whichever
//! rule made them and in what order: so a value is compared in O(1), and
//! a value found once serves every rule that makes it again. Nothing
//! changes once made but what reading gives: the value of a closure and
//! the weak head of a value, each by all it was read under (`ReadUnder`),
//! a cell filled once with what computing it gives, the same whoever
//! fills it (`luminus_structures::Filled`). So every rule that evaluates
//! a term or opens a value where another did reads what that one found.
//!
//! A variable is its de Bruijn level, so a value holds nothing of the
//! context it is read in. A closure is a term with its block and the
//! environment it was read under; a function type and a tuple type are
//! the closure of their whole form, and each binder is read by
//! instantiating it.
//!
//! A `cast` that waits is the head of a value, as a variable is, and its
//! rules open it where the head is read (`equality.rs`). A type an
//! `Equal` stands for that no term writes is a closure of a term the
//! checker writes, read under functions applied by computing
//! (`Family`).
//!
//! What a branch of a `match` learned of a variable is no part of a
//! value: it is a list of refinements the context holds, read where the
//! head of a value is read (`evaluate.rs`, `weak_head`). So one value
//! serves every branch, and a branch that solved a variable reads it
//! solved.
//!
//! Whether a value mentions a hole is kept beside each structure of the
//! store when the store keeps it, from its parts and from the terms of
//! the store that grows its closures read (`Noted`): read in O(1)
//! (`Store::mentions_hole`).
//!
//! A handle of the store has no order, as its number follows the order
//! of the steps. What is ordered is ordered by structure
//! (`ContentOrder`): a level's atoms by their blocks, instances and
//! sites, each site in the store of its block.
//!
//! Time: O(1) expected to make a value, O(1) to read one, O(the
//! variables solved) to read a refinement; to compare two atoms, what
//! the two share as a prefix, up to the first difference. Space: each
//! distinct value once.

use std::convert::Infallible;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;
use std::sync::Arc;

use luminus_rules::{ContentOrder, Datum, Identity};
use luminus_structures::{Filled, Handle, Interned, Queue, Set};
use luminus_terms::{Block, Class, Kind, Member, Site, Term};

use crate::World;
use crate::holes::Holes;
use crate::waiting::{Answered, Reads};
use crate::world::{Clock, Context};

/// A value: a handle into the store.
///
/// It has identity and no equality (`luminus_structures`, `identity.rs`):
/// a value may wait on a hole, and two that differ as they stand may be
/// one once it is told. Whether it is a variable, a constructor or a
/// number is read off its weak head (`Reader::is_variable`, `weak_head`);
/// whether two values are one is conversion's to say. So comparing two
/// with `==` does not compile:
///
/// ```compile_fail,E0369
/// fn one(a: luminus_checker::Value, b: luminus_checker::Value) -> bool {
///     a == b
/// }
/// ```
#[derive(Clone, Copy, Debug, Datum, ContentOrder)]
pub struct Value(pub(crate) Handle<Noted<Node>>);

impl luminus_structures::Identity for Value {
    fn identical(&self, other: &Self) -> bool {
        self.0 == other.0
    }
    fn hash_identity<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

/// A value at its head, every hole there read through: what it is
/// (`Store::node`) does not follow whether a hole was told when it was
/// read. Only the reader makes one, `Read` saying how far it opened it.
#[derive(Debug, luminus_rules::ContentOrder)]
pub struct AtItsHead<Read>(Value, PhantomData<fn() -> Read>);

impl<Read> Clone for AtItsHead<Read> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<Read> Copy for AtItsHead<Read> {}

impl<Read> luminus_structures::Identity for AtItsHead<Read> {
    fn identical(&self, other: &Self) -> bool {
        luminus_structures::Identity::identical(&self.0, &other.0)
    }
    fn hash_identity<H: Hasher>(&self, state: &mut H) {
        luminus_structures::Identity::hash_identity(&self.0, state);
    }
}

/// A value read at its weak head: what waits at its head opened, as far
/// as the clock lets it, and a hole there read through once told
/// (`Reader::weak_head`).
pub type WeakHead = AtItsHead<Opened>;

/// A value with each hole at its head read through and no definition
/// opened (`Reader::holes_read`).
pub type HolesThrough = AtItsHead<HolesRead>;

/// What waits at the head is opened: `WeakHead`.
#[derive(Clone, Copy, Debug, luminus_rules::ContentOrder)]
pub enum Opened {}

/// Only the holes at the head are read through: `HolesThrough`.
#[derive(Clone, Copy, Debug)]
pub enum HolesRead {}

impl<Read> AtItsHead<Read> {
    /// `value`, read at its head by the reader.
    pub(crate) fn read(value: Value) -> Self {
        AtItsHead(value, PhantomData)
    }

    /// The value.
    pub fn value(self) -> Value {
        self.0
    }
}

/// A structure of the store, and whether it mentions a hole, which the
/// structure determines.
#[derive(Debug, Identity, ContentOrder)]
pub struct Noted<T> {
    item: T,
    mentions_hole: bool,
}

/// A list of values of the store, and whether it mentions a hole, as
/// `Noted`: its items have identity and no equality, so it is a structure
/// of its own.
#[derive(Debug, Identity, ContentOrder)]
pub struct NotedValues {
    item: Box<[Value]>,
    mentions_hole: bool,
}

/// Where the terms a value reads are: the block in work, one it
/// imports, at any depth, or the store of terms that grows, whose terms
/// name the members of the block in work (`sources.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub enum Source {
    Work,
    Imported(Handle<Held>),
    Written,
}

/// The store of terms a source names: the block in work, the store that
/// grows, or the imported block, by its handle.
impl luminus_structures::NamesLocalStore for Source {
    fn store<'a>(
        &self,
        contents: &luminus_structures::Contents<'a>,
    ) -> &'a dyn luminus_structures::LocalStore {
        match *self {
            Source::Work => contents.local::<crate::sources::InWork>(),
            Source::Written => contents.local::<crate::sources::Grown>(),
            Source::Imported(held) => &*contents.get(held).0,
        }
    }
}

impl Source {
    /// The source whose members and sites the terms of this one name:
    /// the block in work for the store of terms that grows.
    pub(crate) fn members(self) -> Source {
        match self {
            Source::Written => Source::Work,
            source => source,
        }
    }
}

/// A block another imports, compared by its address: one block is one
/// source however it was reached.
pub struct Held(pub Arc<Block>);

impl PartialEq for Held {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for Held {}
impl Hash for Held {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Arc::as_ptr(&self.0).hash(state);
    }
}

/// Two imported blocks by what they are written of, never by where they
/// are held.
impl luminus_structures::ContentOrder for Held {
    fn content_cmp(
        &self,
        other: &Self,
        _: &luminus_structures::Contents<'_>,
    ) -> std::cmp::Ordering {
        Block::content_order(&self.0, &other.0)
    }
}

/// A member of a block.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Global {
    pub source: Source,
    pub member: Member,
}

/// Under which mentions a term of another block is read: its levels are
/// those paths (`luminus_terms`, `levels.rs`). The block in work reads
/// its own terms under none.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Instance(pub(crate) Option<Handle<InstanceNode>>);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct InstanceNode {
    pub(crate) parent: Instance,
    /// The block whose store holds `site`: the block in work, or the
    /// imported block the mention is in.
    #[store]
    pub(crate) sites: Source,
    /// The site of the mention, in the block of the parent.
    pub(crate) site: Option<Site>,
}

impl Instance {
    pub const OWN: Instance = Instance(None);
}

/// An environment: the value of each variable, by level.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Environment(pub(crate) Option<Handle<EnvironmentNode>>);

#[derive(Clone, Copy, Debug, Identity, ContentOrder)]
pub struct EnvironmentNode {
    pub(crate) value: Value,
    pub(crate) parent: Environment,
    pub(crate) length: u32,
    mentions_hole: bool,
}

impl Environment {
    pub const EMPTY: Environment = Environment(None);
}

/// A term read under an environment.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Closure {
    /// The store `term` is a node of.
    #[store]
    pub source: Source,
    pub instance: Instance,
    pub term: Term,
    pub environment: Environment,
}

/// A statement of a sequence read under the environment of the names
/// before it: the join point the statement binds, or the rest of a
/// sequence that stopped at a statement that takes apart a value that
/// waits.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Statement(pub(crate) Handle<Noted<StatementClosure>>);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct StatementClosure {
    /// The sequence, under the environment of the names before the
    /// statement.
    pub closure: Closure,
    /// Where the statement starts among the statements.
    pub cursor: u32,
    /// How many names the statements before it bind.
    pub before: u32,
}

/// A list of values, interned: the arguments of a call, the fields of a
/// tuple.
///
/// It has identity and no equality, as a value has.
#[derive(Clone, Copy, Debug, Datum, ContentOrder)]
pub struct Values(pub(crate) Option<Handle<NotedValues>>);

impl luminus_structures::Identity for Values {
    fn identical(&self, other: &Self) -> bool {
        self.0 == other.0
    }
    fn hash_identity<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl Values {
    pub const NONE: Values = Values(None);
}

/// The two sides of a comparison.
#[derive(Clone, Copy, Debug, Identity, ContentOrder)]
pub struct Sides(pub Value, pub Value);

impl Sides {
    pub fn pair(self) -> (Value, Value) {
        (self.0, self.1)
    }
}

/// A universe level: the `max` of atoms, each a level of a block read
/// under an instance, or the lowest level, with how far above it. A sort
/// a block defines as a `max` is read as that `max`, and a site that is a
/// path as the site it names (`universes.rs`): an atom is a level of its own.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Level(pub(crate) Handle<Box<[LevelAtom]>>);

/// The atoms of a level are in the order by structure (`level`),
/// so a level has one form whatever order the rules that made its handles
/// ran in.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct LevelAtom {
    /// The level of the site, read under the instance; none for the
    /// lowest level.
    pub(crate) at: Option<At>,
    pub(crate) steps: u32,
}

/// A level of a block read under an instance: a sort of the block at a
/// site.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub(crate) struct At {
    /// The block whose store holds `site`.
    #[store]
    pub(crate) source: Source,
    pub(crate) instance: Instance,
    pub(crate) site: Site,
}

/// The least way to an imported block through the imports from the
/// block in work, as the slots of the tables of imports on the way
/// (`World::import_way`).
pub(crate) type ImportWay = Handle<ImportSlots>;

/// The slots of the tables of imports on a way to a block: a store of its
/// own kind, as a world names each (`contents!`).
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) struct ImportSlots(pub(crate) Box<[u32]>);

/// What a value read at its head waits on: never a hole, which the reader
/// has read through.
#[derive(Clone, Copy, Debug, Identity, ContentOrder)]
pub enum Head {
    /// A variable, by its level.
    Variable(u32),
    /// A definition, a declared function or a member declared ahead,
    /// under an instance.
    Global(Global, Instance),
    /// A join point: its function opens where it is called
    /// (`evaluate.rs`, `join_opened`).
    Join(Statement),
    /// A `cast` its rules do not open yet (`equality.rs`).
    Cast(Cast),
    /// An array of one item repeated as many times as a count that is no
    /// closed number says, a key: nothing opens it (`cells.rs`).
    Repeated(Closure),
    /// A cut or a mend (`features/memory/cut.rs`): it gives new tokens, which
    /// nothing opens, of the type its term states.
    Moved(Closure),
    /// A `decided` term, closed, read by a reader that reads folded
    /// (`evaluate.rs`, `Reading::Folded`): it keeps the term, which the
    /// walk that writes a value back writes as it is
    /// (`luminus_elaboration`, `rename.rs`). It opens to the proof of its
    /// goal (`Node::Proof`), which is what the opened reading makes of it.
    Decided(Closure),
}

/// What a value as it stands waits on: a head, or a hole the reader reads
/// through (`holes.rs`).
#[derive(Clone, Copy, Debug, Identity, luminus_rules::ContentOrder)]
pub enum Waiting {
    Head(Head),
    /// A hole of the engine where it is mentioned, with the values of its
    /// scope there, as a move waits on its closure: it opens to the term
    /// the hole stands for, read under them.
    Hole {
        hole: luminus_rules::Hole,
        scope: Environment,
    },
    /// A function type or a function, the closure of its whole form,
    /// whose kind waits on a hole: it opens to the function type or the
    /// function of the kind the hole stands for.
    KindHole {
        hole: luminus_rules::Hole,
        closure: Closure,
    },
}

impl From<Head> for Waiting {
    fn from(head: Head) -> Waiting {
        Waiting::Head(head)
    }
}

/// A value kept for every rule, with the answers computing it read
/// (`waiting.rs`, `Reads`).
#[derive(Clone, Copy, Debug, Identity)]
pub(crate) struct Kept {
    pub(crate) value: Value,
    pub(crate) reads: Reads,
}

/// A value of the type `from` seen at the type `to`. The proof that the
/// two are equal is no part of it: no rule reads it
/// (`language/theory.md`, Cast).
#[derive(Clone, Copy, Debug, Identity, ContentOrder)]
pub struct Cast {
    pub(crate) from: Value,
    pub(crate) to: Value,
    pub(crate) value: Value,
}

/// A function no term writes, applied by computing (`equality.rs`): what
/// the binders and the results of the types an `Equal` stands for are
/// read from.
#[derive(Clone, Copy, Debug, Identity, ContentOrder)]
pub enum Family {
    /// The type of the binder `index` of the form of `closure`, a
    /// function type, a tuple type or the type of a constructor, the
    /// binders before it being `given` and then the arguments.
    Binder {
        closure: Closure,
        given: Values,
        index: u32,
    },
    /// At the arguments, `Equal(result, left(arguments),
    /// right(arguments))`, `result` that of the function type of
    /// `closure`: the equality of two functions at a point.
    Pointwise {
        equal: (Global, Instance),
        closure: Closure,
        left: Value,
        right: Value,
    },
    /// The equality of the part `index` of two types of one shape, at
    /// the arguments as the binders of the left one before it, the right
    /// one read at them cast: `Equal(sort, left part, right part)`. A
    /// part past the binders is the result.
    Part {
        equal: (Global, Instance),
        sort: Value,
        left: (Closure, Values),
        right: (Closure, Values),
        index: u32,
    },
}

/// What is done to a value that waits.
#[derive(Clone, Copy, Debug, Identity, ContentOrder)]
pub enum Elimination {
    Apply(Values),
    Project(u32),
    /// A `match`: the closure of its whole form, its scrutinee the value
    /// that waits.
    Match(Closure),
    /// A statement that takes the value apart: the rest of its sequence,
    /// its scrutinee the value that waits.
    Take(Statement),
    /// The address of the field `field` of the record in the cell at the
    /// address that waits, of the type `type_` states, `Pointer` of the
    /// cell of the field (`language/memory.md`, A record in a cell). Two
    /// are one address where their fields are: the type is the cell's.
    Field {
        type_: Value,
        field: u32,
    },
}

/// The eliminations of a value that waits, innermost first, interned.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Spine(pub(crate) Option<Handle<SpineNode>>);

#[derive(Clone, Copy, Debug, Identity, ContentOrder)]
pub struct SpineNode {
    pub(crate) elimination: Elimination,
    pub(crate) rest: Spine,
    mentions_hole: bool,
}

impl Spine {
    pub const NONE: Spine = Spine(None);
}

/// The kind of a function type or of a function: written, or at a site
/// of the block, which the block whole decides (`KindAt`). Nothing that
/// opens a value reads it: a reader that needs it asks
/// (`Reader::kind`), and a comparison inside a member needs it of the
/// block's end (`convert.rs`, `Need::KindIs`).
#[derive(Clone, Copy, Debug, Identity, ContentOrder)]
pub enum FunctionKind {
    Is(Kind),
    Site(luminus_rules::Name),
}

impl FunctionKind {
    /// The kind as a term writes it.
    pub fn written(self) -> luminus_terms::Kinded<luminus_rules::Hole> {
        match self {
            FunctionKind::Is(kind) => luminus_terms::Kinded::Is(kind),
            FunctionKind::Site(site) => luminus_terms::Kinded::Waits(site.hole()),
        }
    }

    /// The kind a term writes that waits on no hole: a kind, or a site,
    /// which is a name.
    pub(crate) fn of(kind: luminus_terms::Kinded<luminus_rules::Hole>) -> FunctionKind {
        match kind {
            luminus_terms::Kinded::Is(kind) => FunctionKind::Is(kind),
            luminus_terms::Kinded::Waits(site) => FunctionKind::Site(
                site.named()
                    .expect("a kind that waits on no hole is at a site"),
            ),
        }
    }
}

/// A value at its head, `WaitsOn` what it waits on: `Waiting` as the
/// store holds it, `Head` as a reader reads it (`Store::node`).
#[derive(Clone, Copy, Debug, Identity, ContentOrder)]
pub enum Node<WaitsOn = Waiting> {
    Sort {
        class: Option<Class>,
        level: Level,
    },
    /// A function type: the closure of its whole form.
    FunctionType {
        kind: FunctionKind,
        closure: Closure,
    },
    /// A function: the closure of its whole form.
    Function {
        kind: FunctionKind,
        closure: Closure,
    },
    /// A tuple type: the closure of its whole form.
    TupleType(Closure),
    Tuple(Values),
    /// A `type` or a constructor applied to its arguments: a value of
    /// its own head that never unfolds.
    Rigid {
        global: Global,
        instance: Instance,
        arguments: Values,
    },
    /// A value that waits on a variable, on a definition or, as it
    /// stands, on a hole.
    Waits {
        head: WaitsOn,
        spine: Spine,
    },
    /// A proof of `proposition` the checker is not shown: a hypothesis of
    /// a branch a `match` took by computation. Two proofs of one
    /// proposition are one value.
    Proof {
        proposition: Value,
    },
    /// A proof `ap` writes, that `family` gives equal types at `left` and
    /// `right` (`language/theory.md`, Ap). No rule reads it.
    Ap {
        family: Value,
        left: Value,
        right: Value,
    },
    /// A function no term writes (`Family`).
    Family(Handle<Noted<Family>>),
    /// A closed number of the `Natural` that `natural` is, in binary
    /// (`number_values.rs`): `.Zero` and `.Successor` of a closed number are
    /// made as one.
    Natural {
        natural: Global,
        magnitude: Magnitude,
    },
    /// A closed number above zero more than `rest`, which is no number
    /// of the `Natural`: `.Successor` of a value that is no closed
    /// number is made as one.
    Offset {
        natural: Global,
        by: Magnitude,
        rest: Value,
    },
    /// A part of what an allocation in the checker's memory made: the
    /// state of the heap after it, the address, its access and its
    /// allocation, by `part` (`declared.rs`, The checker's memory). The
    /// call is the allocation's, so two allocations make two of each.
    Allocated {
        call: Value,
        part: u32,
    },
    /// A number of an integer type, `type_`.
    Word {
        type_: Value,
        negative: bool,
        magnitude: Magnitude,
    },
}

impl<WaitsOn> Node<WaitsOn> {
    /// The node with what it waits on taken by `head`, every other case
    /// as it is.
    fn with_head<Then>(self, head: impl FnOnce(WaitsOn) -> Then) -> Node<Then> {
        match self {
            Node::Waits { head: waits, spine } => Node::Waits {
                head: head(waits),
                spine,
            },
            Node::Sort { class, level } => Node::Sort { class, level },
            Node::FunctionType { kind, closure } => Node::FunctionType { kind, closure },
            Node::Function { kind, closure } => Node::Function { kind, closure },
            Node::TupleType(closure) => Node::TupleType(closure),
            Node::Tuple(values) => Node::Tuple(values),
            Node::Rigid {
                global,
                instance,
                arguments,
            } => Node::Rigid {
                global,
                instance,
                arguments,
            },
            Node::Proof { proposition } => Node::Proof { proposition },
            Node::Ap {
                family,
                left,
                right,
            } => Node::Ap {
                family,
                left,
                right,
            },
            Node::Family(family) => Node::Family(family),
            Node::Natural { natural, magnitude } => Node::Natural { natural, magnitude },
            Node::Offset { natural, by, rest } => Node::Offset { natural, by, rest },
            Node::Allocated { call, part } => Node::Allocated { call, part },
            Node::Word {
                type_,
                negative,
                magnitude,
            } => Node::Word {
                type_,
                negative,
                magnitude,
            },
        }
    }
}

impl From<Node<Head>> for Node {
    fn from(node: Node<Head>) -> Node {
        node.with_head(Waiting::Head)
    }
}

/// The words of a natural number, 32 bits each, the lowest first, with
/// no zero word at the high end (`luminus_structures::natural`),
/// interned: zero is no words.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Magnitude(pub(crate) Option<Handle<Box<[u32]>>>);

/// What is known around a term of its variables: each variable a
/// unification of a branch solved, with its value (`language/syntax.md`,
/// `match`, Refinement), and each a binding defines, with its definition
/// beside it (`Learned`). A variable is read through what a branch taught
/// wherever the head of a value is read, so a value holds nothing of the
/// branch it is read in; a definition is opened only where conversion
/// needs what it stands for (`convert.rs`, `heads`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Refinements(pub(crate) Option<Handle<RefinementNode>>);

#[derive(Clone, Copy, Debug, Identity, ContentOrder)]
pub struct RefinementNode {
    pub(crate) level: u32,
    pub(crate) value: Value,
    pub(crate) learned: Learned,
    pub(crate) rest: Refinements,
}

/// How a variable came to stand for a value.
#[derive(Clone, Copy, Debug, Identity, ContentOrder)]
pub enum Learned {
    /// A branch taught it: the variable is its value there, read through
    /// at every weak head.
    Taught,
    /// A binding defines it: the variable stays a variable, its
    /// definition beside it, as Lean keeps a let-declaration in its local
    /// context (`scratchpad/kernel-on-machine/engine.md`, form C).
    Defined,
}

impl Refinements {
    pub const NONE: Refinements = Refinements(None);
}

/// What is read, a closure evaluated or a value opened to its weak head,
/// with all that reading it reads (`evaluate.rs`, `Reader`): the clock,
/// which says what unfolds; the refinements in force; the context, which
/// gives the type a variable's `match` is taken by; and the depth past
/// which a comparison binds.
#[derive(Clone, Copy, Debug, Identity, ContentOrder)]
pub struct ReadUnder<T> {
    pub(crate) subject: T,
    pub(crate) clock: Clock,
    pub(crate) refinements: Refinements,
    pub(crate) context: Context,
    pub(crate) depth: u32,
}

impl<T> ReadUnder<T> {
    /// What is read.
    pub fn subject(&self) -> &T {
        &self.subject
    }

    /// `subject`, which reads no variable and nothing of the block in
    /// work.
    pub(crate) fn closed(subject: T) -> ReadUnder<T> {
        ReadUnder {
            subject,
            clock: Clock::FINISHED,
            refinements: Refinements::NONE,
            context: Context::EMPTY,
            depth: 0,
        }
    }
}

/// The store.
pub struct Store {
    /// The store of terms that grows, read as `Source::Written`
    /// (`sources.rs`).
    pub(crate) written: luminus_terms::GrowingTerms<luminus_rules::Hole>,
    pub(crate) nodes: Interned<Noted<Node>>,
    pub(crate) environments: Interned<EnvironmentNode>,
    pub(crate) lists: Interned<NotedValues>,
    pub(crate) spines: Interned<SpineNode>,
    pub(crate) levels: Interned<Box<[LevelAtom]>>,
    pub(crate) instances: Interned<InstanceNode>,
    pub(crate) held: Interned<Held>,
    pub(crate) refinements: Interned<RefinementNode>,
    pub(crate) statements: Interned<Noted<StatementClosure>>,
    pub(crate) magnitudes: Interned<Box<[u32]>>,
    pub(crate) families: Interned<Noted<Family>>,
    /// The value of each closure evaluated so far whose form computes,
    /// by what it was read under (`evaluate.rs`, `evaluate`), with the
    /// answers it read.
    pub(crate) evaluations: Filled<ReadUnder<Closure>, Kept>,
    /// The weak head of each value opened so far, by what it was read
    /// under and how a hole at its head is read, with the answers it
    /// read.
    pub(crate) heads: Filled<(ReadUnder<Value>, Holes), Kept>,
    pub(crate) reads: Interned<Box<[Answered]>>,
}

impl Store {
    pub fn new() -> Store {
        Store {
            written: luminus_terms::GrowingTerms::new(),
            nodes: Interned::new(),
            environments: Interned::new(),
            lists: Interned::new(),
            spines: Interned::new(),
            levels: Interned::new(),
            instances: Interned::new(),
            held: Interned::new(),
            refinements: Interned::new(),
            statements: Interned::new(),
            magnitudes: Interned::new(),
            families: Interned::new(),
            evaluations: Filled::new(),
            heads: Filled::new(),
            reads: Interned::new(),
        }
    }

    pub fn value(&self, node: Node) -> Value {
        let mentions_hole = self.node_mentions_hole(node);
        Value(self.nodes.intern(Noted {
            item: node,
            mentions_hole,
        }))
    }

    /// What `read`, a value at its head, is: no hole stands at its head,
    /// which the reader has read through. O(1).
    pub fn node<Read>(&self, read: AtItsHead<Read>) -> Node<Head> {
        let node = self.node_as_it_stands(read.0);
        node.with_head(|waiting| match waiting {
            Waiting::Head(head) => head,
            Waiting::Hole { .. } | Waiting::KindHole { .. } => {
                unreachable!("the reader reads a hole at a head through")
            }
        })
    }

    /// The node of `value` as it stands: a hole at its head unread, so a
    /// value that waits on a hole reads as the hole whether it was told or
    /// not. What a value is is read at its head (`Store::node`). This is
    /// for the reader, the store, the walk that writes a value again,
    /// conversion that requires and the unifier, which decide nothing by
    /// a hole they meet: the structure test lists their files
    /// (`luminus_cli/tests/structure.rs`).
    pub fn node_as_it_stands(&self, value: Value) -> Node {
        self.nodes.get(value.0).item
    }

    /// Whether `value` mentions a hole: at a head, in a value it holds,
    /// or in a term of the store that grows it reads. O(1).
    pub fn mentions_hole(&self, value: Value) -> bool {
        self.nodes.get(value.0).mentions_hole
    }

    /// Whether a node mentions a hole, from its parts. O(its parts).
    fn node_mentions_hole(&self, node: Node) -> bool {
        match node {
            Node::Sort { .. } | Node::Natural { .. } => false,
            Node::FunctionType { closure, .. }
            | Node::Function { closure, .. }
            | Node::TupleType(closure) => self.closure_mentions_hole(closure),
            Node::Tuple(parts)
            | Node::Rigid {
                arguments: parts, ..
            } => self.values_mention_hole(parts),
            Node::Proof { proposition: value }
            | Node::Offset { rest: value, .. }
            | Node::Allocated { call: value, .. }
            | Node::Word { type_: value, .. } => self.mentions_hole(value),
            Node::Ap {
                family,
                left,
                right,
            } => [family, left, right]
                .into_iter()
                .any(|value| self.mentions_hole(value)),
            Node::Family(family) => self.families.get(family).mentions_hole,
            Node::Waits { head, spine } => {
                let head = match head {
                    Waiting::Hole { .. } | Waiting::KindHole { .. } => true,
                    Waiting::Head(Head::Variable(_) | Head::Global(..)) => false,
                    Waiting::Head(Head::Join(statement)) => self.statement_mentions_hole(statement),
                    Waiting::Head(Head::Cast(cast)) => [cast.from, cast.to, cast.value]
                        .into_iter()
                        .any(|value| self.mentions_hole(value)),
                    Waiting::Head(
                        Head::Repeated(closure) | Head::Moved(closure) | Head::Decided(closure),
                    ) => self.closure_mentions_hole(closure),
                };
                head || self.spine_mentions_hole(spine)
            }
        }
    }

    /// Whether a closure mentions a hole: in its environment, or in its
    /// term where it is one of the store that grows. O(1).
    pub(crate) fn closure_mentions_hole(&self, closure: Closure) -> bool {
        self.environment_mentions_hole(closure.environment)
            || (closure.source == Source::Written && self.written.mentions_unknown(closure.term))
    }

    fn environment_mentions_hole(&self, environment: Environment) -> bool {
        environment
            .0
            .is_some_and(|id| self.environments.get(id).mentions_hole)
    }

    fn values_mention_hole(&self, values: Values) -> bool {
        values.0.is_some_and(|id| self.lists.get(id).mentions_hole)
    }

    fn spine_mentions_hole(&self, spine: Spine) -> bool {
        spine.0.is_some_and(|id| self.spines.get(id).mentions_hole)
    }

    fn statement_mentions_hole(&self, statement: Statement) -> bool {
        self.statements.get(statement.0).mentions_hole
    }

    fn elimination_mentions_hole(&self, elimination: Elimination) -> bool {
        match elimination {
            Elimination::Apply(arguments) => self.values_mention_hole(arguments),
            Elimination::Project(_) => false,
            Elimination::Field { type_, .. } => self.mentions_hole(type_),
            Elimination::Match(closure) => self.closure_mentions_hole(closure),
            Elimination::Take(statement) => self.statement_mentions_hole(statement),
        }
    }

    fn family_mentions_hole(&self, family: Family) -> bool {
        match family {
            Family::Binder { closure, given, .. } => {
                self.closure_mentions_hole(closure) || self.values_mention_hole(given)
            }
            Family::Pointwise {
                closure,
                left,
                right,
                ..
            } => {
                self.closure_mentions_hole(closure)
                    || self.mentions_hole(left)
                    || self.mentions_hole(right)
            }
            Family::Part {
                sort, left, right, ..
            } => {
                self.mentions_hole(sort)
                    || [left, right].into_iter().any(|(closure, given)| {
                        self.closure_mentions_hole(closure) || self.values_mention_hole(given)
                    })
            }
        }
    }

    pub fn variable(&self, level: u32) -> Value {
        self.value(Node::Waits {
            head: Head::Variable(level).into(),
            spine: Spine::NONE,
        })
    }

    /// The level of `value` where it is a variable as it stands, with no
    /// elimination: what the unifier, which reads a value as it stands,
    /// reads of a value of a scope or a spine. O(1).
    pub fn level_as_it_stands(&self, value: Value) -> Option<u32> {
        match self.node_as_it_stands(value) {
            Node::Waits {
                head: Waiting::Head(Head::Variable(level)),
                spine: Spine::NONE,
            } => Some(level),
            _ => None,
        }
    }

    /// The hole `value` waits on at its head as it stands, where it waits
    /// on one: what the search for tokens reads of an argument of a
    /// request, which is open where that hole settles at no value
    /// (`luminus_elaboration`, `tokens.rs`). O(1).
    pub fn hole_as_it_stands(&self, value: Value) -> Option<luminus_rules::Hole> {
        match self.node_as_it_stands(value) {
            Node::Waits {
                head: Waiting::Hole { hole, .. },
                ..
            } => Some(hole),
            _ => None,
        }
    }

    /// The level of the variable `read` is, with nothing applied.
    pub fn variable_level<Read>(&self, read: AtItsHead<Read>) -> Option<u32> {
        match self.node(read) {
            Node::Waits {
                head: Head::Variable(level),
                spine: Spine::NONE,
            } => Some(level),
            _ => None,
        }
    }

    pub fn values(&self, values: &[Value]) -> Values {
        if values.is_empty() {
            return Values::NONE;
        }
        let mentions_hole = values.iter().any(|&value| self.mentions_hole(value));
        Values(Some(self.lists.intern(NotedValues {
            item: values.into(),
            mentions_hole,
        })))
    }

    pub fn list(&self, values: Values) -> &[Value] {
        values.0.map_or(&[], |id| &self.lists.get(id).item)
    }

    pub fn magnitude(&self, words: &[u32]) -> Magnitude {
        if words.is_empty() {
            return Magnitude(None);
        }
        Magnitude(Some(self.magnitudes.intern(words.into())))
    }

    pub fn words(&self, magnitude: Magnitude) -> &[u32] {
        magnitude.0.map_or(&[], |id| self.magnitudes.get(id))
    }

    pub fn push(&self, environment: Environment, value: Value) -> Environment {
        let length = self.length(environment) + 1;
        let mentions_hole =
            self.mentions_hole(value) || self.environment_mentions_hole(environment);
        Environment(Some(self.environments.intern(EnvironmentNode {
            value,
            parent: environment,
            length,
            mentions_hole,
        })))
    }

    pub fn length(&self, environment: Environment) -> u32 {
        environment
            .0
            .map_or(0, |id| self.environments.get(id).length)
    }

    /// The value of the variable `index`, counted from the innermost.
    /// O(index).
    pub fn lookup(&self, environment: Environment, index: u32) -> Option<Value> {
        let mut at = environment;
        for _ in 0..index {
            at = self.environments.get(at.0?).parent;
        }
        at.0.map(|id| self.environments.get(id).value)
    }

    /// Whether each value of `environment` is the variable at its own
    /// place, the outermost at level 0, as it stands: the scope of a hole
    /// mentioned with each variable in place. O(its length).
    pub(crate) fn in_place(&self, environment: Environment) -> bool {
        let mut at = environment;
        let mut level = self.length(environment);
        while let Some(id) = at.0 {
            let node = self.environments.get(id);
            level -= 1;
            if self.level_as_it_stands(node.value) != Some(level) {
                return false;
            }
            at = node.parent;
        }
        true
    }

    /// `environment` with the variable `index`, counted from the innermost,
    /// holding `value`; none where it has no such variable. O(index).
    pub fn replaced(
        &self,
        environment: Environment,
        index: u32,
        value: Value,
    ) -> Option<Environment> {
        let mut inner = Vec::with_capacity(index as usize);
        let mut at = environment;
        for _ in 0..index {
            let node = self.environments.get(at.0?);
            inner.push(node.value);
            at = node.parent;
        }
        let parent = self.environments.get(at.0?).parent;
        let mut replaced = self.push(parent, value);
        for &kept in inner.iter().rev() {
            replaced = self.push(replaced, kept);
        }
        Some(replaced)
    }

    /// Whether `value` holds `target`, as it stands: as a part, in the
    /// environment of a closure, the scope of a hole or a spine. A part
    /// the walk does not open, a family, a statement or a closure of the
    /// store that grows that mentions an unknown, is taken to hold it.
    /// The level of each variable met is given to `variables`, once. Each
    /// node and environment is read once. O(the nodes and the
    /// environments reached).
    pub fn holds(&self, value: Value, target: Value, variables: &mut Vec<u32>) -> bool {
        let mut seen: Set<Handle<Noted<Node>>> = Set::new();
        let mut environments: Set<Environment> = Set::new();
        let mut stack = vec![value];
        while let Some(value) = stack.pop() {
            if value.0 == target.0 {
                return true;
            }
            if !seen.insert(value.0) {
                continue;
            }
            let mut enclosed = |closure: Closure, stack: &mut Vec<Value>| {
                if closure.source == Source::Written && self.written.mentions_unknown(closure.term)
                {
                    return false;
                }
                let mut at = closure.environment;
                while let Some(id) = at.0 {
                    if !environments.insert(at) {
                        break;
                    }
                    let node = self.environments.get(id);
                    stack.push(node.value);
                    at = node.parent;
                }
                true
            };
            let opened = match self.node_as_it_stands(value) {
                Node::Sort { .. } | Node::Natural { .. } => true,
                Node::FunctionType { closure, .. }
                | Node::Function { closure, .. }
                | Node::TupleType(closure) => enclosed(closure, &mut stack),
                Node::Tuple(parts)
                | Node::Rigid {
                    arguments: parts, ..
                } => {
                    stack.extend_from_slice(self.list(parts));
                    true
                }
                Node::Proof { proposition: part }
                | Node::Offset { rest: part, .. }
                | Node::Allocated { call: part, .. }
                | Node::Word { type_: part, .. } => {
                    stack.push(part);
                    true
                }
                Node::Ap {
                    family,
                    left,
                    right,
                } => {
                    stack.extend([family, left, right]);
                    true
                }
                Node::Family(_) => false,
                Node::Waits { head, spine } => {
                    let head = match head {
                        Waiting::Hole { scope, .. } => {
                            stack.extend(self.environment_values(scope));
                            true
                        }
                        Waiting::KindHole { closure: held, .. }
                        | Waiting::Head(
                            Head::Repeated(held) | Head::Moved(held) | Head::Decided(held),
                        ) => enclosed(held, &mut stack),
                        Waiting::Head(Head::Variable(level)) => {
                            if !variables.contains(&level) {
                                variables.push(level);
                            }
                            true
                        }
                        Waiting::Head(Head::Global(..)) => true,
                        Waiting::Head(Head::Cast(cast)) => {
                            stack.extend([cast.from, cast.to, cast.value]);
                            true
                        }
                        Waiting::Head(Head::Join(_)) => false,
                    };
                    let mut parts = head;
                    for elimination in self.eliminations(spine) {
                        parts &= match elimination {
                            Elimination::Apply(arguments) => {
                                stack.extend_from_slice(self.list(arguments));
                                true
                            }
                            Elimination::Project(_) => true,
                            Elimination::Field { type_, .. } => {
                                stack.push(type_);
                                true
                            }
                            Elimination::Match(held) => enclosed(held, &mut stack),
                            Elimination::Take(_) => false,
                        };
                    }
                    parts
                }
            };
            if !opened {
                return true;
            }
        }
        false
    }

    /// The values of `environment`, outermost first. O(its length).
    pub fn environment_values(&self, environment: Environment) -> Vec<Value> {
        let mut values = Vec::new();
        let mut at = environment;
        while let Some(id) = at.0 {
            let node = self.environments.get(id);
            values.push(node.value);
            at = node.parent;
        }
        values.reverse();
        values
    }

    /// `environment` without its `count` innermost values. O(count).
    pub fn outside(&self, environment: Environment, count: u32) -> Option<Environment> {
        let mut at = environment;
        for _ in 0..count {
            at = self.environments.get(at.0?).parent;
        }
        Some(at)
    }

    pub fn extend(&self, spine: Spine, elimination: Elimination) -> Spine {
        let mentions_hole =
            self.elimination_mentions_hole(elimination) || self.spine_mentions_hole(spine);
        Spine(Some(self.spines.intern(SpineNode {
            elimination,
            rest: spine,
            mentions_hole,
        })))
    }

    /// The eliminations of a spine, outermost first.
    pub fn eliminations(&self, spine: Spine) -> Vec<Elimination> {
        let mut all = Vec::new();
        let mut at = spine;
        while let Some(id) = at.0 {
            let node = self.spines.get(id);
            all.push(node.elimination);
            at = node.rest;
        }
        all.reverse();
        all
    }

    /// `refinements` with the variable at `level` solved as `value`, as a
    /// branch taught it.
    pub fn refine(&self, refinements: Refinements, level: u32, value: Value) -> Refinements {
        self.learn(refinements, (level, value, Learned::Taught))
    }

    /// `refinements` with the variable at `level` defined as `value`.
    pub fn define(&self, refinements: Refinements, level: u32, value: Value) -> Refinements {
        self.learn(refinements, (level, value, Learned::Defined))
    }

    /// `refinements` with what `learned` says of the variable at `level`.
    pub fn learn(
        &self,
        refinements: Refinements,
        (level, value, learned): (u32, Value, Learned),
    ) -> Refinements {
        Refinements(Some(self.refinements.intern(RefinementNode {
            level,
            value,
            learned,
            rest: refinements,
        })))
    }

    /// Each variable solved or defined, by its level, with its value and
    /// how it was learned, outermost first. O(the refinements).
    pub fn refinement_values(&self, refinements: Refinements) -> Vec<(u32, Value, Learned)> {
        let mut known = Vec::new();
        let mut at = refinements;
        while let Some(id) = at.0 {
            let node = self.refinements.get(id);
            known.push((node.level, node.value, node.learned));
            at = node.rest;
        }
        known.reverse();
        known
    }

    /// The value a branch solved a variable as, where one did: what a weak
    /// head reads. O(the refinements).
    pub fn refined(&self, refinements: Refinements, level: u32) -> Option<Value> {
        self.learned(refinements, level, Learned::Taught)
    }

    /// The definition a binding gives a variable, where one does.
    /// O(the refinements).
    pub fn defined(&self, refinements: Refinements, level: u32) -> Option<Value> {
        self.learned(refinements, level, Learned::Defined)
    }

    /// The innermost value `refinements` gives the variable at `level` as
    /// `learned` says.
    fn learned(&self, refinements: Refinements, level: u32, learned: Learned) -> Option<Value> {
        let mut at = refinements;
        while let Some(id) = at.0 {
            let node = self.refinements.get(id);
            if node.level == level && node.learned == learned {
                return Some(node.value);
            }
            at = node.rest;
        }
        None
    }

    /// What the branches taught of `refinements`, the definitions left
    /// out: the same handle wherever the same was taught. O(the
    /// refinements).
    pub fn taught(&self, refinements: Refinements) -> Refinements {
        self.refinement_values(refinements)
            .into_iter()
            .filter(|&(_, _, learned)| learned == Learned::Taught)
            .fold(Refinements::NONE, |taught, (level, value, _)| {
                self.refine(taught, level, value)
            })
    }

    pub fn family(&self, family: Family) -> Value {
        let mentions_hole = self.family_mentions_hole(family);
        self.value(Node::Family(self.families.intern(Noted {
            item: family,
            mentions_hole,
        })))
    }

    pub fn family_of(&self, id: Handle<Noted<Family>>) -> Family {
        self.families.get(id).item
    }

    pub(crate) fn reads(&self, reads: Vec<Answered>) -> Reads {
        if reads.is_empty() {
            return Reads(None);
        }
        Reads(Some(self.reads.intern(reads.into())))
    }

    pub(crate) fn reads_of(&self, reads: Reads) -> &[Answered] {
        reads.0.map_or(&[], |id| self.reads.get(id))
    }

    pub fn statement(&self, statement: StatementClosure) -> Statement {
        let mentions_hole = self.closure_mentions_hole(statement.closure);
        Statement(self.statements.intern(Noted {
            item: statement,
            mentions_hole,
        }))
    }

    pub fn statement_closure(&self, statement: Statement) -> StatementClosure {
        self.statements.get(statement.0).item
    }

    /// The level that is the `max` of `atoms`, sorted as `level` sorts
    /// them: each level of a block once, at the most steps any
    /// atom gives it, and the lowest level only where no other atom
    /// stands as far above it. The lowest level itself is no atoms. So a
    /// level has one form, and two equal levels are one handle.
    fn level_of_sorted(&self, mut atoms: Vec<LevelAtom>) -> Level {
        atoms.dedup_by(|later, first| later.at == first.at);
        if let Some(LevelAtom { at: None, steps }) = atoms.first().copied()
            && (steps == 0 || atoms[1..].iter().any(|atom| atom.steps >= steps))
        {
            atoms.remove(0);
        }
        Level(self.levels.intern(atoms.into()))
    }

    /// `level` raised by `steps`: its atoms stay in their order.
    pub fn raised(&self, level: Level, steps: u32) -> Level {
        let atoms = self.atoms(level);
        if atoms.is_empty() {
            return self.level_of_sorted(vec![LevelAtom { at: None, steps }]);
        }
        self.level_of_sorted(
            atoms
                .iter()
                .map(|atom| LevelAtom {
                    at: atom.at,
                    steps: atom.steps + steps,
                })
                .collect(),
        )
    }

    pub fn atoms(&self, level: Level) -> &[LevelAtom] {
        self.levels.get(level.0)
    }

    pub fn lowest(&self) -> Level {
        self.level_of_sorted(Vec::new())
    }

    pub fn instance(&self, parent: Instance, sites: Source, site: Option<Site>) -> Instance {
        Instance(Some(self.instances.intern(InstanceNode {
            parent,
            sites,
            site,
        })))
    }

    pub fn source(&self, block: &Arc<Block>) -> Source {
        Source::Imported(self.held.intern(Held(Arc::clone(block))))
    }

    pub fn held(&self, id: Handle<Held>) -> &Arc<Block> {
        &self.held.get(id).0
    }
}

/// The level that is the `max` of `atoms` (`Store::level_of_sorted`):
/// each level of a block once, at the most steps any atom gives it, read
/// in the order by structure through the engine, since a site the store
/// that grows made for a told unknown compares by that hole (`in_order`).
/// O(n) for n atoms, besides the engine's O(n log n) comparisons.
#[luminus_rules::waits]
pub(crate) fn level<'w, 'b>(atoms: luminus_rules::Array<LevelAtom>, world: &'w World<'b>) -> Level {
    let set = {
        let mut most: luminus_structures::Map<Option<At>, u32> = luminus_structures::Map::default();
        for atom in atoms.read(world) {
            let steps = most.entry(atom.at).or_insert(atom.steps);
            *steps = (*steps).max(atom.steps);
        }
        world
            .level_atoms
            .of(most.into_iter().map(|(at, steps)| LevelAtom { at, steps }))
    };
    let sorted = luminus_rules::in_order(set).await;
    world.store.level_of_sorted(sorted.read(world).to_vec())
}

/// The `max` of `levels`; the lowest level for none.
#[luminus_rules::waits]
pub(crate) fn max<'w, 'b>(levels: luminus_rules::Array<Level>, world: &'w World<'b>) -> Level {
    let atoms = luminus_rules::Array::of(
        levels
            .read(world)
            .iter()
            .flat_map(|level| world.store.atoms(*level).iter().copied()),
        world,
    );
    level(atoms, world).await
}

impl World<'_> {
    /// The least way to a block through the imports from the block in
    /// work, as the slots of the tables of imports on the way: the
    /// fewest steps, then the least slots. None for a block no import
    /// reaches. A search breadth first, each block read once, the slots
    /// of each in order, so the first way found is the least; kept for
    /// each block (`World::import_way_of`). O(the imports of the blocks
    /// nearer than it) once for each block.
    pub(crate) fn import_way(&self, held: Handle<Held>) -> Option<ImportWay> {
        let found = self.import_way_of.get_or_compute(held, &mut (), |_| {
            let target = self.store.held(held);
            let mut seen: Set<*const Block> = Set::default();
            let mut queue = Queue::new();
            queue.push((self.block, Vec::new()));
            while let Some((block, way)) = queue.pop() {
                for (slot, import) in block.imports().enumerate() {
                    let mut further: Vec<u32> = way.clone();
                    further.push(slot as u32);
                    if Arc::ptr_eq(import, target) {
                        return Ok::<_, Infallible>(Some(
                            self.import_ways.intern(ImportSlots(further.into())),
                        ));
                    }
                    if seen.insert(Arc::as_ptr(import)) {
                        queue.push((crate::sources::Frozen::of(import), further));
                    }
                }
            }
            Ok(None)
        });
        let Ok(found) = found;
        found
    }
}

impl Default for Store {
    fn default() -> Self {
        Store::new()
    }
}

#[cfg(test)]
pub(crate) mod tests {
    //! Whether a value mentions a hole is kept with it, from its parts
    //! and from the terms of the store that grows its closures read.

    use luminus_rules::Hole;
    use luminus_terms::{Binder, Default, Kind};

    use super::{
        Closure, Elimination, Environment, Head, Instance, Node, Source, Spine, Store, Waiting,
    };

    /// A hole no engine made, for a test that reads values with holes and
    /// runs no rule.
    pub(crate) fn cell(number: u32) -> Hole {
        Hole::raw(number, false)
    }

    fn closure(term: luminus_terms::Term, environment: Environment) -> Closure {
        Closure {
            source: Source::Written,
            instance: Instance::OWN,
            term,
            environment,
        }
    }

    #[test]
    fn a_value_mentions_a_hole_through_its_parts_and_its_terms() {
        let store = Store::new();
        let written = &store.written;
        let cell = cell(7);
        let sort = written.sort_at(None, None);
        let binder = Binder {
            type_: sort,
            name: None,
            mark: None,
            constant: false,
            default: Default::Written,
        };
        let mention = written.unknown(1, cell, &[0]).expect("under its binder");
        let variable = written.variable(1, 0).expect("under its binder");
        let open = written.function(Kind::Runs, &[binder], mention);
        let closed = written.function(Kind::Runs, &[binder], variable);
        let function = |term| {
            store.value(Node::Function {
                kind: super::FunctionKind::Is(Kind::Runs),
                closure: closure(term, Environment::EMPTY),
            })
        };
        // A closure whose term mentions a hole, and one whose does not.
        assert!(store.mentions_hole(function(open)));
        assert!(!store.mentions_hole(function(closed)));
        // A value that waits on a hole, and what holds it: an
        // environment, a list, a spine.
        let hole = store.value(Node::Waits {
            head: Waiting::Hole {
                hole: cell,
                scope: Environment::EMPTY,
            },
            spine: Spine::NONE,
        });
        assert!(store.mentions_hole(hole));
        let around = store.push(Environment::EMPTY, hole);
        assert!(store.mentions_hole(store.value(Node::Function {
            kind: super::FunctionKind::Is(Kind::Runs),
            closure: closure(closed, around),
        })));
        assert!(store.mentions_hole(store.value(Node::Tuple(store.values(&[hole])))));
        let applied = store.extend(Spine::NONE, Elimination::Apply(store.values(&[hole])));
        assert!(store.mentions_hole(store.value(Node::Waits {
            head: Head::Variable(0).into(),
            spine: applied,
        })));
        assert!(!store.mentions_hole(store.variable(0)));
    }
}
