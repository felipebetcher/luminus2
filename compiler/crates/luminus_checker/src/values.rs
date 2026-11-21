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
//! rules open it where the head is read (`equality.rs`). So is the answer
//! of a question no rule has given yet, where evaluation stopped for it
//! (`Waiting`, `evaluate.rs`). A type an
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
//! A handle of the store has no order, as its number follows the order
//! of the steps. What is ordered is ordered by what it is: a level's
//! atoms by their blocks, instances and sites (`World::at_order`), a
//! block another imports by the least way to it through the imports.
//!
//! Time: O(1) expected to make a value, O(1) to read one, O(the
//! variables solved) to read a refinement; O(the depth of the two
//! instances) to compare two atoms, and once for each block compared,
//! O(the imports of the blocks nearer than it). Space: each distinct
//! value once.

use std::cmp::Ordering;
use std::convert::Infallible;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use luminus_structures::{Filled, Handle, Interned, Queue, Set};
use luminus_terms::{Block, Class, Kind, Member, Site, Term};

use crate::World;
use crate::waiting::{Reads, Wanted};
use crate::world::{Clock, Context};

/// A value: a handle into the store.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Value(pub(crate) Handle<Node>);

/// A block whose terms a value reads: the block in work, or one it
/// imports, at any depth.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Source {
    Work,
    Imported(Handle<Held>),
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

/// A member of a block.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Global {
    pub source: Source,
    pub member: Member,
}

/// Under which mentions a term of another block is read: its levels are
/// those paths (`luminus_terms`, `levels.rs`). The block in work reads
/// its own terms under none.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Instance(pub(crate) Option<Handle<InstanceNode>>);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct InstanceNode {
    pub(crate) parent: Instance,
    /// The site of the mention, in the block of the parent.
    pub(crate) site: Option<Site>,
}

impl Instance {
    pub const OWN: Instance = Instance(None);
}

/// An environment: the value of each variable, by level.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Environment(pub(crate) Option<Handle<EnvironmentNode>>);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct EnvironmentNode {
    pub(crate) value: Value,
    pub(crate) parent: Environment,
    pub(crate) length: u32,
}

impl Environment {
    pub const EMPTY: Environment = Environment(None);
}

/// A term read under an environment.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Closure {
    pub source: Source,
    pub instance: Instance,
    pub term: Term,
    pub environment: Environment,
}

/// A statement of a sequence read under the environment of the names
/// before it: the join point the statement binds, or the rest of a
/// sequence that stopped at a statement that takes apart a value that
/// waits.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Statement(pub(crate) Handle<StatementClosure>);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Values(pub(crate) Option<Handle<Box<[Value]>>>);

impl Values {
    pub const NONE: Values = Values(None);
}

/// A universe level: the `max` of atoms, each a level of a block read
/// under an instance, or the lowest level, with how far above it. A sort
/// a block defines as a `max` is read as that `max`, and a site that is a
/// path as the site it names (`universes.rs`): an atom is a level of its own.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Level(pub(crate) Handle<Box<[LevelAtom]>>);

/// The atoms of a level are in the order of what they are
/// (`World::at_order`), so a level has one form whatever order the rules
/// that made its handles ran in.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct LevelAtom {
    /// The level of the site, read under the instance; none for the
    /// lowest level.
    pub(crate) at: Option<At>,
    pub(crate) steps: u32,
}

/// A level of a block read under an instance: a sort of the block at a
/// site.
pub(crate) type At = (Source, Instance, Site);

/// The least way to an imported block through the imports from the
/// block in work, as the slots of the tables of imports on the way
/// (`World::import_way`).
pub(crate) type ImportWay = Handle<Box<[u32]>>;

/// What a value waits on.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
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
    /// The answer of a question no rule has given yet (`waiting.rs`): a
    /// step of evaluation read it and stopped there. It opens to what it
    /// stands for once the answer is given.
    Unanswered(Handle<Waiting>),
}

/// A value kept for every rule, with the answers computing it read
/// (`waiting.rs`, `Reads`): a computation that wanted none gave it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Kept {
    pub(crate) value: Value,
    pub(crate) reads: Reads,
}

/// Where evaluation stopped for an answer: the question, and what the
/// value stands for, which is read again once the question is answered.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Waiting {
    pub(crate) question: Wanted,
    pub(crate) resume: Resume,
}

/// What a value that waits stands for: a value to open, or a closure to
/// evaluate.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Resume {
    Value(Value),
    Closure(Closure),
}

/// A value of the type `from` seen at the type `to`. The proof that the
/// two are equal is no part of it: no rule reads it
/// (`language/theory.md`, Cast).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Cast {
    pub(crate) from: Value,
    pub(crate) to: Value,
    pub(crate) value: Value,
}

/// A function no term writes, applied by computing (`equality.rs`): what
/// the binders and the results of the types an `Equal` stands for are
/// read from.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Spine(pub(crate) Option<Handle<SpineNode>>);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SpineNode {
    pub(crate) elimination: Elimination,
    pub(crate) rest: Spine,
}

impl Spine {
    pub const NONE: Spine = Spine(None);
}

/// A value at its head.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Node {
    Sort {
        class: Option<Class>,
        level: Level,
    },
    /// A function type: the closure of its whole form.
    FunctionType {
        kind: Kind,
        closure: Closure,
    },
    /// A function: the closure of its whole form.
    Function {
        kind: Kind,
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
    /// A value that waits on a variable or on a definition.
    Waits {
        head: Head,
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
    Family(Handle<Family>),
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

/// The words of a natural number, 32 bits each, the lowest first, with
/// no zero word at the high end (`luminus_structures::natural`),
/// interned: zero is no words.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Magnitude(pub(crate) Option<Handle<Box<[u32]>>>);

/// What the branches around a term learned of its variables: each
/// variable a unification solved, with its value (`language/syntax.md`,
/// `match`, Refinement). A variable is read through it wherever the head
/// of a value is read, so a value holds nothing of the branch it is
/// read in.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Refinements(pub(crate) Option<Handle<RefinementNode>>);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct RefinementNode {
    pub(crate) level: u32,
    pub(crate) value: Value,
    pub(crate) rest: Refinements,
}

impl Refinements {
    pub const NONE: Refinements = Refinements(None);
}

/// What is read, a closure evaluated or a value opened to its weak head,
/// with all that reading it reads (`evaluate.rs`, `Reader`): the clock,
/// which says what unfolds; the refinements in force; the context, which
/// gives the type a variable's `match` is taken by; and the depth past
/// which a comparison binds.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ReadUnder<T> {
    pub(crate) subject: T,
    pub(crate) clock: Clock,
    pub(crate) refinements: Refinements,
    pub(crate) context: Context,
    pub(crate) depth: u32,
}

impl<T> ReadUnder<T> {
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
    pub(crate) nodes: Interned<Node>,
    pub(crate) environments: Interned<EnvironmentNode>,
    pub(crate) lists: Interned<Box<[Value]>>,
    pub(crate) spines: Interned<SpineNode>,
    pub(crate) levels: Interned<Box<[LevelAtom]>>,
    pub(crate) instances: Interned<InstanceNode>,
    pub(crate) held: Interned<Held>,
    pub(crate) refinements: Interned<RefinementNode>,
    pub(crate) statements: Interned<StatementClosure>,
    pub(crate) magnitudes: Interned<Box<[u32]>>,
    pub(crate) families: Interned<Family>,
    pub(crate) waitings: Interned<Waiting>,
    /// The value of each closure evaluated so far whose form computes,
    /// by what it was read under (`evaluate.rs`, `evaluate`), with the
    /// answers it read.
    pub(crate) evaluations: Filled<ReadUnder<Closure>, Kept>,
    /// The weak head of each value opened so far, by what it was read
    /// under, with the answers it read.
    pub(crate) heads: Filled<ReadUnder<Value>, Kept>,
    reads: Interned<Box<[Wanted]>>,
}

impl Store {
    pub fn new() -> Store {
        Store {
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
            waitings: Interned::new(),
            evaluations: Filled::new(),
            heads: Filled::new(),
            reads: Interned::new(),
        }
    }

    pub fn value(&self, node: Node) -> Value {
        Value(self.nodes.intern(node))
    }

    pub fn node(&self, value: Value) -> Node {
        *self.nodes.get(value.0)
    }

    pub fn variable(&self, level: u32) -> Value {
        self.value(Node::Waits {
            head: Head::Variable(level),
            spine: Spine::NONE,
        })
    }

    pub fn values(&self, values: &[Value]) -> Values {
        if values.is_empty() {
            return Values::NONE;
        }
        Values(Some(self.lists.intern(values.into())))
    }

    pub fn list(&self, values: Values) -> &[Value] {
        values.0.map_or(&[], |id| self.lists.get(id))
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
        Environment(Some(self.environments.intern(EnvironmentNode {
            value,
            parent: environment,
            length,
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

    pub fn extend(&self, spine: Spine, elimination: Elimination) -> Spine {
        Spine(Some(self.spines.intern(SpineNode {
            elimination,
            rest: spine,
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

    /// `refinements` with the variable at `level` solved as `value`.
    pub fn refine(&self, refinements: Refinements, level: u32, value: Value) -> Refinements {
        Refinements(Some(self.refinements.intern(RefinementNode {
            level,
            value,
            rest: refinements,
        })))
    }

    /// The value a variable is solved as, where it is. O(the variables
    /// solved).
    pub fn refined(&self, refinements: Refinements, level: u32) -> Option<Value> {
        let mut at = refinements;
        while let Some(id) = at.0 {
            let node = self.refinements.get(id);
            if node.level == level {
                return Some(node.value);
            }
            at = node.rest;
        }
        None
    }

    pub fn family(&self, family: Family) -> Value {
        self.value(Node::Family(self.families.intern(family)))
    }

    pub fn family_of(&self, id: Handle<Family>) -> Family {
        *self.families.get(id)
    }

    /// A value that waits on `question` for what `resume` stands for,
    /// with `spine` done to it.
    pub(crate) fn waiting(&self, question: Wanted, resume: Resume, spine: Spine) -> Value {
        self.value(Node::Waits {
            head: Head::Unanswered(self.waitings.intern(Waiting { question, resume })),
            spine,
        })
    }

    pub(crate) fn waiting_of(&self, id: Handle<Waiting>) -> Waiting {
        *self.waitings.get(id)
    }

    /// The question a value waits on, where it waits on one.
    pub(crate) fn unanswered(&self, value: Value) -> Option<Wanted> {
        match self.node(value) {
            Node::Waits {
                head: Head::Unanswered(id),
                ..
            } => Some(self.waiting_of(id).question),
            _ => None,
        }
    }

    pub(crate) fn reads(&self, reads: Vec<Wanted>) -> Reads {
        if reads.is_empty() {
            return Reads(None);
        }
        Reads(Some(self.reads.intern(reads.into())))
    }

    pub(crate) fn reads_of(&self, reads: Reads) -> &[Wanted] {
        reads.0.map_or(&[], |id| self.reads.get(id))
    }

    pub fn statement(&self, statement: StatementClosure) -> Statement {
        Statement(self.statements.intern(statement))
    }

    pub fn statement_closure(&self, statement: Statement) -> StatementClosure {
        *self.statements.get(statement.0)
    }

    /// The level that is the `max` of `atoms`, sorted as `World::level`
    /// sorts them: each level of a block once, at the most steps any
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

    pub fn instance(&self, parent: Instance, site: Option<Site>) -> Instance {
        Instance(Some(self.instances.intern(InstanceNode { parent, site })))
    }

    pub fn source(&self, block: &Arc<Block>) -> Source {
        Source::Imported(self.held.intern(Held(Arc::clone(block))))
    }

    pub fn held(&self, id: Handle<Held>) -> &Arc<Block> {
        &self.held.get(id).0
    }
}

impl World<'_> {
    /// The level that is the `max` of `atoms` (`Store::level_of_sorted`).
    /// O(n log n) comparisons of `at_order` for n atoms.
    pub(crate) fn level(&self, mut atoms: Vec<LevelAtom>) -> Level {
        atoms.sort_unstable_by(|first, second| {
            self.at_order(first.at, second.at)
                .then(second.steps.cmp(&first.steps))
        });
        debug_assert!(
            atoms
                .windows(2)
                .all(|pair| pair[0].at == pair[1].at
                    || self.at_order(pair[0].at, pair[1].at).is_ne()),
            "an order of atoms that ties two levels"
        );
        self.store.level_of_sorted(atoms)
    }

    /// The `max` of levels; the lowest level for none.
    pub(crate) fn max(&self, levels: &[Level]) -> Level {
        self.level(
            levels
                .iter()
                .flat_map(|level| self.store.atoms(*level).iter().copied())
                .collect(),
        )
    }

    /// Atoms by what they are: the lowest level first, then by the
    /// block, the instance and the site.
    pub(crate) fn at_order(&self, first: Option<At>, second: Option<At>) -> Ordering {
        match (first, second) {
            (None, None) => Ordering::Equal,
            (None, Some(_)) => Ordering::Less,
            (Some(_), None) => Ordering::Greater,
            (Some((source, instance, site)), Some((other_source, other_instance, other_site))) => {
                self.source_order(source, other_source)
                    .then_with(|| self.instance_order(instance, other_instance))
                    .then(site.cmp(&other_site))
            }
        }
    }

    /// Levels by what they are: their atoms, one after the other.
    pub(crate) fn level_order(&self, first: Level, second: Level) -> Ordering {
        let (first, second) = (self.store.atoms(first), self.store.atoms(second));
        for (one, other) in first.iter().zip(second) {
            let order = self
                .at_order(one.at, other.at)
                .then(one.steps.cmp(&other.steps));
            if order.is_ne() {
                return order;
            }
        }
        first.len().cmp(&second.len())
    }

    /// Instances by what they are: the sites of their mentions from the
    /// block in work, a mention that writes no site before any that
    /// writes one. O(the depth of the two).
    pub(crate) fn instance_order(&self, first: Instance, second: Instance) -> Ordering {
        if first == second {
            return Ordering::Equal;
        }
        let sites = |mut instance: Instance| {
            let mut sites = Vec::new();
            while let Some(handle) = instance.0 {
                let node = self.store.instances.get(handle);
                sites.push(node.site);
                instance = node.parent;
            }
            sites.reverse();
            sites
        };
        sites(first).cmp(&sites(second))
    }

    /// Sources by what they are: the block in work first, then each block
    /// by the least way to it through the imports from the block in work
    /// (`import_way`), then a block no import reaches.
    pub(crate) fn source_order(&self, first: Source, second: Source) -> Ordering {
        match (first, second) {
            (Source::Work, Source::Work) => Ordering::Equal,
            (Source::Work, Source::Imported(_)) => Ordering::Less,
            (Source::Imported(_), Source::Work) => Ordering::Greater,
            (Source::Imported(first), Source::Imported(second)) if first == second => {
                Ordering::Equal
            }
            (Source::Imported(first), Source::Imported(second)) => {
                match (self.import_way(first), self.import_way(second)) {
                    (Some(first), Some(second)) => {
                        let (first, second) =
                            (self.import_ways.get(first), self.import_ways.get(second));
                        first
                            .len()
                            .cmp(&second.len())
                            .then_with(|| first.cmp(second))
                    }
                    (Some(_), None) => Ordering::Less,
                    (None, Some(_)) => Ordering::Greater,
                    (None, None) => Ordering::Equal,
                }
            }
        }
    }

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
                        return Ok::<_, Infallible>(Some(self.import_ways.intern(further.into())));
                    }
                    if seen.insert(Arc::as_ptr(import)) {
                        queue.push((&**import, further));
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
