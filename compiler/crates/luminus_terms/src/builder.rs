//! The constructors of terms, and the store of the block being written.
//!
//! Every constructor interns: a term that has the structure, the names and
//! the sites of one made before is that one, so two terms of a builder are
//! compared by one comparison. Making a term is O(its words) expected.
//!
//! A variable is never written as a number. `bind` opens a binder and gives
//! its `Variable`; the constructor of a function, of a function type or of
//! a branch closes the binders it is given, which are the innermost ones. A
//! term is used at the depth it was made at, so no term is ever shifted.
//!
//! An unknown belongs to the binders open when it was made, and is applied
//! to nothing: a mention of it under more binders says how many, and its
//! solution is a term under the binders it was made under. So making one
//! and mentioning one are O(1) whatever is open. `detach` sets the open
//! binders aside in O(1) and stands at a depth of binders no `Variable`
//! names, which is how a solution is written after its binders closed.

use std::collections::BTreeMap;
use std::sync::Arc;

use luminus_structures::{Id, InternTable, Name, hash_words};

use crate::block::Block;
use crate::declaration::{
    Acts, Binder, Class, Declaration, Default, Ending, Kind, Kinded, Polarities, Stated,
    Termination, Written,
};
use crate::form::{BranchForm, Form};
use crate::handles::{Branch, ConstructorNumber, Import, Member, Site, Target, Term, Unknown};
use crate::inferable::{Checkable, Inferable, sealed::TOKEN};
use crate::known::{Known, WrittenPrimitive};
use crate::read::{Imports, Read};
use crate::scope::{BinderLevel, Depth};
use crate::store::{
    CASE, Entry, Node, OPEN, Store, Tag, WAITS, pack_class, pack_kind, pack_mark,
    pack_mark_and_default, pack_target, read_store,
};
use luminus_structures::Map;

/// A binder that `bind` opened, until a constructor closes it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Variable {
    /// How many binders were open when this one opened.
    level: u32,
    /// Which `bind` made it, so that a closed binder is not taken for the
    /// one opened later at its level.
    serial: u32,
}

impl Variable {
    /// The binder, by the binders outside it.
    #[must_use]
    pub fn level(self) -> BinderLevel {
        BinderLevel(self.level)
    }
}

/// A statement of a sequence being written. Its names are given beside
/// it, with the binders they close.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Bound {
    /// Binds one name to a value of a type.
    Bind {
        name: (Variable, Option<Name>),
        type_: Term,
        mark: Option<Class>,
        /// Whether its type is written `constant T`.
        constant: bool,
        value: Term,
    },
    /// Binds one name for each field of a value, which the rules infer.
    Open {
        value: Inferable,
        names: Vec<(Variable, Option<Name>)>,
    },
    /// A case whose rest is the rest of the sequence (`statements.rs`,
    /// `Take`): it binds the names of its rest. A case with no rest is a
    /// `match` (`TermBuilder::case`).
    Case(TakeBound),
    /// Binds one name to a join point: `value` is a function that stands
    /// under that name too, and calls itself through it. A label binds
    /// its parameters after its name, and its `value` is the entry, the
    /// code that runs where it stands and calls it.
    Join {
        name: (Variable, Option<Name>),
        type_: Term,
        value: Term,
        ends: JoinEnds,
    },
}

impl Bound {
    /// The binders of the names the statement binds, in order.
    fn variables(&self) -> impl Iterator<Item = Variable> + '_ {
        let (first, names, hypotheses): (Option<_>, &[_], &[_]) = match self {
            Self::Bind { name, .. } => (Some(name), &[], &[]),
            Self::Open { names, .. } => (None, names, &[]),
            Self::Case(take) => (None, &take.rest.fields, &take.rest.hypotheses),
            Self::Join { name, ends, .. } => match ends {
                JoinEnds::Rest(parameters) => (Some(name), parameters, &[]),
                JoinEnds::Order(_) | JoinEnds::Unbounded => (Some(name), &[], &[]),
            },
        };
        first
            .into_iter()
            .chain(names)
            .map(|(variable, _)| *variable)
            .chain(hypotheses.iter().map(|((variable, _), _)| *variable))
    }
}

/// A `match` being written: its scrutinee, which the rules infer, its
/// motive, and what takes each constructor (`statements.rs`, `Case`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CaseBound {
    pub scrutinee: Inferable,
    pub motive: Branch,
    pub arms: ArmsBound,
}

/// What takes each constructor of a `match` being written (`statements.rs`,
/// `Arms`): a map holds one branch for each constructor.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ArmsBound {
    Constructors {
        branches: BTreeMap<ConstructorNumber, Branch>,
        default: Option<Branch>,
    },
    /// The branch of the one constructor of a class of a quotient, and
    /// the proof that it gives one value for related values.
    Quotient { class: Branch, respects: Branch },
}

/// A statement that takes a value apart being written (`statements.rs`,
/// `Take`): its scrutinee, its motive, the branch of each constructor
/// that has one, the default branch, and the rest. Only `TakeBound::new`
/// makes one, so no branch stands for the rest's constructor.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TakeBound {
    scrutinee: Inferable,
    motive: Branch,
    branches: BTreeMap<ConstructorNumber, Branch>,
    default: Option<Branch>,
    rest: RestBound,
}

impl TakeBound {
    /// A statement that takes a value apart.
    ///
    /// # Errors
    ///
    /// The branch given for the rest's constructor, which the rest of the
    /// sequence takes.
    pub fn new(
        scrutinee: Inferable,
        motive: Branch,
        branches: BTreeMap<ConstructorNumber, Branch>,
        default: Option<Branch>,
        rest: RestBound,
    ) -> Result<Self, Branch> {
        if let Some(&shadowed) = branches.get(&rest.constructor) {
            return Err(shadowed);
        }
        Ok(Self {
            scrutinee,
            motive,
            branches,
            default,
            rest,
        })
    }

    /// How many names the statement binds: its rest's.
    #[must_use]
    fn names(&self) -> usize {
        self.rest.fields.len() + self.rest.hypotheses.len()
    }
}

/// The rest of a case being written: the constructor whose branch it is,
/// and the names it binds, those of the fields of the constructor, then
/// each hypothesis's with its type, under the names before it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RestBound {
    pub constructor: ConstructorNumber,
    pub fields: Vec<(Variable, Option<Name>)>,
    pub hypotheses: Vec<((Variable, Option<Name>), Term)>,
}

/// How a join point a sequence binds ends, and what its body is.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum JoinEnds {
    /// Its function: each call of it inside it goes down by the
    /// binders of these positions, in lexicographic order.
    Order(Vec<u32>),
    /// Its function, whose calls inside it are not shown to go down.
    Unbounded,
    /// A label, whose parameters are these names after its own: its
    /// body is the rest of its sequence, which never calls it.
    Rest(Vec<(Variable, Option<Name>)>),
}

/// `'s` is how long the blocks it imports are held: its table of
/// imports holds each as the program shares it, and freezing gives the
/// block a hold of its own.
pub struct TermBuilder<'s> {
    pub(crate) store: Store,
    table: InternTable<Node>,
    /// The serial of each open binder, outermost first.
    scope: Vec<u32>,
    /// How many binders stand outside those of `scope`, set aside by
    /// `detach`.
    base: u32,
    /// The innermost of the binders the writer stands under that
    /// `detach` set aside, 0 for none: the binder at level `base - 1`.
    beneath: u32,
    serials: u32,
    /// The binder each binder was opened inside, by its serial (the
    /// binder of serial `s` at `s - 1`), 0 for one opened at the
    /// outermost: the binders around a scope are found from its
    /// innermost, whatever is open now (`binder_serial`).
    parents: Vec<u32>,
    /// The innermost binder open where each unknown was made, 0 at the
    /// outermost: what its scope is (`detach_into`).
    unknown_binders: Vec<u32>,
    /// The solution of each unknown, once it has one.
    pub(crate) solutions: Vec<Option<Term>>,
    /// The kind each unknown that stands for one was found to be.
    pub(crate) kinds: Vec<Option<Kind>>,
    /// The block and the member each slot of the imports names, the one
    /// table of them: whoever reads the block in work reads it here.
    pub(crate) imports: Vec<(&'s Arc<Block>, Member)>,
    slots: Map<(usize, Member), Import>,
    paths: Map<(u32, u32), Site>,
    /// The clock of the block: it advances at each declaration, at each
    /// body and at each cycle closed, so that each is written at a
    /// position of its own.
    clock: u32,
    /// The mention of the lemma of each rule of computation stated.
    pub(crate) rules: Vec<Term>,
    /// Whether a node was made with a field past what a node holds.
    pub(crate) too_large: bool,
    /// Whether each member, by its number, was stated whether it is an
    /// action: until then the block in work has not decided it.
    acts_stated: Vec<bool>,
}

/// The binders that were open when `detach` set them aside.
pub struct Detached {
    scope: Vec<u32>,
    base: u32,
    beneath: u32,
}

impl<'s> TermBuilder<'s> {
    #[must_use]
    pub fn new() -> Self {
        Self {
            store: Store::new(),
            table: InternTable::new(),
            scope: Vec::new(),
            base: 0,
            beneath: 0,
            serials: 0,
            parents: Vec::new(),
            unknown_binders: Vec::new(),
            solutions: Vec::new(),
            kinds: Vec::new(),
            imports: Vec::new(),
            slots: Map::default(),
            paths: Map::default(),
            clock: 0,
            rules: Vec::new(),
            too_large: false,
            acts_stated: Vec::new(),
        }
    }

    pub fn name(&mut self, text: &str) -> Name {
        self.store.names.name(text)
    }

    /// A site no mention and no sort of the block has yet.
    pub fn site(&mut self) -> Site {
        let site = Site(Id::from_index(self.store.sites as usize));
        self.store.sites += 1;
        site
    }

    /// The site of a mention read under another: `inner` is a site of the
    /// block mentioned at `parent`, a site of this block. One pair is one
    /// site.
    pub fn path(&mut self, parent: Site, inner: Site) -> Site {
        let key = (parent.0.word(), inner.0.word());
        if let Some(site) = self.paths.get(&key) {
            return *site;
        }
        let site = self.site();
        self.store.paths.push((site.0.word(), key.0, key.1));
        self.paths.insert(key, site);
        site
    }

    /// A member of the block, to declare before the block is frozen.
    pub fn reserve(&mut self) -> Member {
        let member = Member(u32::try_from(self.store.members.len()).expect("too many members"));
        self.store.members.push(None);
        member
    }

    /// How many members the block has, declared or reserved: a mark for
    /// `forget_reserved_since`. O(1).
    #[must_use]
    pub fn members_made(&self) -> usize {
        self.store.members.len()
    }

    /// Forgets the members reserved since `made` (`members_made`) that
    /// no rule declared, last first, as an attempt that reserved them is
    /// given up: none is left for the block to freeze without. A member
    /// declared since stays, with those before it. O(those forgotten).
    pub fn forget_reserved_since(&mut self, made: usize) {
        while self.store.members.len() > made
            && self.store.members.last().is_some_and(Option::is_none)
        {
            self.store.members.pop();
        }
    }

    /// What a mention of a member of another block names.
    pub fn import(&mut self, block: &'s Arc<Block>, member: Member) -> Target {
        let key = (Arc::as_ptr(block) as usize, member);
        let imports = &mut self.imports;
        let import = *self.slots.entry(key).or_insert_with(|| {
            imports.push((block, member));
            Import(u32::try_from(imports.len() - 1).expect("too many imports"))
        });
        Target::Imported(import)
    }

    /// The slot a member of another block was imported at, where it was.
    /// O(1) expected.
    #[must_use]
    pub fn slot(&self, block: &Arc<Block>, member: Member) -> Option<Target> {
        let key = (Arc::as_ptr(block) as usize, member);
        self.slots.get(&key).map(|import| Target::Imported(*import))
    }

    /// The block of each slot of the table of imports, in their order.
    pub fn imports(&self) -> impl Iterator<Item = &'s Arc<Block>> + '_ {
        self.imports.iter().map(|(block, _)| *block)
    }

    /// The block and the member a slot of the table of imports names.
    #[must_use]
    pub fn imported(&self, import: Import) -> (&'s Arc<Block>, Member) {
        self.imports[import.index()]
    }

    /// The members reserved so far, in their order.
    pub fn members(&self) -> impl Iterator<Item = Member> + use<> {
        (0..self.store.members.len() as u32).map(Member)
    }

    /// Declares a definition by its type, ahead of its body: until
    /// `define` gives the body, a mention of it does not unfold.
    ///
    /// # Panics
    ///
    /// When the member is declared already, here and in the declarations
    /// below.
    pub fn declare_ahead(&mut self, member: Member, type_: impl Into<Term>) {
        let type_ = type_.into();
        self.declare(member, Declaration::Declared { type_ });
    }

    /// Declares a definition, or gives the body of one declared ahead.
    pub fn define(&mut self, member: Member, type_: impl Into<Term>, body: impl Into<Term>) {
        let type_ = type_.into();
        let body = body.into();
        self.declare(member, Declaration::Definition { type_, body });
    }

    /// Declares a cell of static memory, or gives one declared ahead its
    /// call: of a type `Pointer(A)`, made by `call`, the call of the
    /// static cell at `A` and the content it starts with.
    pub fn define_static_cell(
        &mut self,
        member: Member,
        type_: impl Into<Term>,
        call: impl Into<Term>,
    ) {
        let type_ = type_.into();
        let call = call.into();
        self.declare(member, Declaration::StaticCell { type_, call });
    }

    /// Gives a definition a new body, at the same type: the body its
    /// checker rewrote before its cycle closed (`luminus_checker`,
    /// `measure.rs`). It is defined now, on the clock of the block, since
    /// the new body may mention members declared since. What was stated
    /// of it stays.
    ///
    /// # Panics
    ///
    /// When the member is no definition.
    pub fn rewrite_body(&mut self, member: Member, body: impl Into<Term>) {
        let body = body.into();
        self.clock += 1;
        let clock = self.clock;
        let Some(entry) = &mut self.store.members[member.index()] else {
            panic!("a body is rewritten of a definition");
        };
        let Some((type_, _)) = entry.declaration.definition() else {
            panic!("a body is rewritten of a definition");
        };
        entry.declaration = Declaration::Definition { type_, body };
        entry.written.defined = clock;
    }

    /// Declares a member with a type and no body. One declared ahead keeps
    /// its type and is assumed.
    pub fn external(&mut self, member: Member, type_: impl Into<Term>) {
        let type_ = type_.into();
        self.external_held(member, type_, None, None, (Polarities::MIXED, None, false));
    }

    /// A declared member whose name holds its value as a mark says, with
    /// how many binders stand before `...` where it writes one, and the
    /// polarity of each binder and the binder of its depth where it is a
    /// former, and whether it is a machine operation on values.
    pub fn external_held(
        &mut self,
        member: Member,
        type_: impl Into<Term>,
        mark: Option<Class>,
        variadic: Option<u32>,
        (polarities, depth, on_values): (Polarities, Option<u8>, bool),
    ) {
        let type_ = type_.into();
        self.declare(
            member,
            Declaration::External {
                type_,
                mark,
                variadic,
                polarities,
                depth,
                on_values,
                failed: None,
            },
        );
    }

    /// Leaves a member whose statement failed, its error said, assumed at
    /// `type_`: it keeps no body and never unfolds, and it holds the
    /// evidence that it failed (`Failed`). One declared ahead or written
    /// as a definition is declared again, which ends what it stated of
    /// its calls.
    pub fn fail(&mut self, member: Member, type_: impl Into<Term>) {
        let declaration = Declaration::External {
            type_: type_.into(),
            mark: None,
            variadic: None,
            polarities: Polarities::MIXED,
            depth: None,
            on_values: false,
            failed: Some(crate::declaration::Failed(())),
        };
        match self.store.members[member.index()].as_mut() {
            // A definition written is assumed in place.
            Some(entry) if entry.declaration.declared().is_none() => {
                entry.declaration = declaration;
                entry.stated.termination = None;
            }
            Some(_) | None => self.declare(member, declaration),
        }
    }

    /// Declares a type or a type former, whose first `parameters`
    /// binders are its parameters and the rest its indices, with the
    /// width of the tag an attribute fixes.
    pub fn former(
        &mut self,
        member: Member,
        type_: impl Into<Term>,
        parameters: u32,
        tag: Option<crate::known::TagWidth>,
    ) {
        let type_ = type_.into();
        self.declare(
            member,
            Declaration::Former {
                type_,
                parameters,
                tag,
            },
        );
    }

    /// Declares the next constructor of a former.
    ///
    /// # Panics
    ///
    /// When `former` is not declared a former.
    pub fn constructor(
        &mut self,
        member: Member,
        former: Member,
        type_: impl Into<Term>,
        name: Option<&str>,
    ) {
        let type_ = type_.into();
        let name = name.map(|name| self.store.names.name(name));
        let constructors = match &mut self.store.members[former.index()] {
            Some(Entry {
                declaration: Declaration::Former { .. },
                constructors,
                ..
            }) => constructors,
            _ => panic!("a constructor is of a member declared a former"),
        };
        let number =
            ConstructorNumber(u32::try_from(constructors.len()).expect("too many constructors"));
        constructors.push(member);
        self.declare(
            member,
            Declaration::Constructor {
                type_,
                former,
                number,
                name,
            },
        );
    }

    fn declare(&mut self, member: Member, declaration: Declaration) {
        let entry = &mut self.store.members[member.index()];
        let ahead = entry
            .as_ref()
            .and_then(|entry| entry.declaration.declared())
            .is_some();
        let finishes = match declaration {
            Declaration::Definition { .. }
            | Declaration::External { .. }
            | Declaration::StaticCell { .. }
            | Declaration::Former { .. } => true,
            Declaration::Declared { .. } | Declaration::Constructor { .. } => false,
        };
        assert!(
            entry.is_none() || ahead && finishes,
            "a member is declared once"
        );
        // What was stated of a member declared ahead stays, but how it
        // ends, which its body states.
        let stated = entry.as_ref().map_or_else(Stated::default, |entry| Stated {
            termination: None,
            ..entry.stated.clone()
        });
        self.clock += 1;
        let declared = entry
            .as_ref()
            .map_or(self.clock, |entry| entry.written.declared);
        *entry = Some(Entry {
            declaration,
            constructors: Vec::new(),
            height: u32::MAX,
            written: Written {
                declared,
                defined: self.clock,
            },
            stated,
        });
    }

    /// States that a member gives a proof at any arguments. The rules
    /// check that the result of its type is a proposition.
    ///
    /// # Panics
    ///
    /// When the member is not declared.
    pub fn state_gives_proof(&mut self, member: Member, gives_proof: bool) {
        self.store.members[member.index()]
            .as_mut()
            .expect("a member is declared before it is stated to give a proof")
            .stated
            .gives_proof = gives_proof;
    }

    /// States the `n` of `budget(n)` a member is checked within: each
    /// budget of the run `n` times (`language/syntax.md`, Definitions).
    ///
    /// # Panics
    ///
    /// When the member is not declared.
    pub fn state_budget(&mut self, member: Member, budget: std::num::NonZeroU64) {
        self.store.members[member.index()]
            .as_mut()
            .expect("a member is declared before it is stated a budget")
            .stated
            .budget = Some(budget);
    }

    /// States that a former declares a log at a binder, with the member
    /// that is its monoid (`Stated::logs`).
    ///
    /// # Panics
    ///
    /// When the member is not declared.
    pub fn state_log(&mut self, former: Member, log: crate::declaration::Log) {
        let stated = &mut self.store.members[former.index()]
            .as_mut()
            .expect("a former is declared before it is stated a log")
            .stated;
        stated.logs = stated.logs.iter().copied().chain([log]).collect();
    }

    /// States that a definition unfolds only where its arguments are
    /// closed (`#[unfolds_only_when_closed]`).
    ///
    /// # Panics
    ///
    /// When the member is not declared.
    pub fn state_only_when_closed(&mut self, member: Member) {
        self.store.members[member.index()]
            .as_mut()
            .expect("a member is declared before it is stated to unfold only when closed")
            .stated
            .only_when_closed = true;
    }

    /// States that a declared member's result names no value at any
    /// arguments. The rules find it from its type (`Read::names_no_value`).
    ///
    /// # Panics
    ///
    /// When the member is not declared.
    pub fn state_names_no_value(&mut self, member: Member) {
        self.store.members[member.index()]
            .as_mut()
            .expect("a member is declared before it is stated to name no value")
            .stated
            .names_no_value = true;
    }

    /// States that a member is a name the rules know, or none. The
    /// rules check its shape.
    ///
    /// # Panics
    ///
    /// When the member is not declared.
    pub fn state_known(&mut self, member: Member, known: Option<Known>) {
        self.store.members[member.index()]
            .as_mut()
            .expect("a member is declared before it is stated a known name")
            .stated
            .known = known;
    }

    /// States that the check of the block reads a member no term of it
    /// need mention: the lemma of a rule of computation, or the member
    /// that reads the number of an integer of a fixed type, by which two
    /// such integers are equal. `lemma` is a mention of it, at a site of
    /// its own where its block has levels. The rules read those
    /// stated and no other.
    pub fn state_rule(&mut self, lemma: impl Into<Term>) {
        let lemma = lemma.into();
        self.rules.push(lemma);
    }

    /// States that a cycle of calls is whole and how each of its
    /// definitions ends: from the next declaration on, each unfolds
    /// inside the block. The rules check each list against the calls
    /// of the bodies.
    ///
    /// # Panics
    ///
    /// When a member is not a definition with its body.
    pub fn close_cycle(&mut self, cycle: &[Ending<'_>]) {
        self.clock += 1;
        for (member, order, holds) in cycle {
            let (member, order) = (*member, *order);
            let entry = self.store.members[member.index()].as_mut();
            let entry = entry.expect("a definition is declared before its cycle is closed");
            assert!(
                entry.declaration.definition().is_some(),
                "a cycle that is closed holds definitions with their bodies"
            );
            entry.stated.termination = Some(Termination {
                closed: self.clock,
                order: order.into(),
                holds: holds.clone(),
            });
        }
    }

    /// The position a declaration made now would be written at.
    #[must_use]
    pub(crate) fn clock(&self) -> u32 {
        self.clock
    }

    /// States whether a definition is an action. The rules check it
    /// against what the body mentions.
    ///
    /// # Panics
    ///
    /// When the member is not declared.
    pub fn set_acts(&mut self, member: Member, acts: Acts) {
        self.store.members[member.index()]
            .as_mut()
            .expect("a member is declared before it is stated an action")
            .stated
            .acts = acts;
        if self.acts_stated.len() <= member.index() {
            self.acts_stated.resize(member.index() + 1, false);
        }
        self.acts_stated[member.index()] = true;
    }

    /// The binders that stand around a term made now.
    #[must_use]
    pub fn depth(&self) -> Depth {
        Depth(self.base + u32::try_from(self.scope.len()).expect("too many binders"))
    }

    /// The serial of the binder at `level`, counted from the outermost,
    /// in the scope the writer stands in: an open binder, or one of
    /// those it stands under that `detach` set aside, found from the
    /// innermost of them by the binder each was opened inside. None for a
    /// level past those. Binders nest, so the binder at a level is the
    /// one a term written under it read there only where it has the same
    /// serial. O(1) for an open binder, O(the levels between) for one set
    /// aside.
    #[must_use]
    pub fn binder_serial(&self, level: BinderLevel) -> Option<u32> {
        match level.0.checked_sub(self.base) {
            Some(at) => self.scope.get(at as usize).copied(),
            None => {
                let mut serial = self.beneath;
                for _ in level.0..self.base - 1 {
                    serial = *self.parents.get(serial.checked_sub(1)? as usize)?;
                }
                (serial != 0).then_some(serial)
            }
        }
    }

    /// The innermost binder of the scope the writer stands in, 0 at the
    /// outermost. O(1).
    fn innermost_serial(&self) -> u32 {
        self.scope.last().copied().unwrap_or(self.beneath)
    }

    /// Sets the open binders aside and stands under `depth` binders that
    /// no `Variable` names, which `at` mentions: the binders around the
    /// writer at that depth, so a term written under them is read there
    /// as it was (`binder_serial`). O(the levels set aside past `depth`).
    /// Dropping what it gives abandons the binders set aside.
    pub fn detach(&mut self, depth: Depth) -> Detached {
        let beneath = match depth.innermost() {
            Some(level) => self.binder_serial(level).unwrap_or(0),
            None => 0,
        };
        self.detach_under(depth, beneath)
    }

    /// Sets the open binders aside and stands under the binders the scope
    /// of an unknown was made under, as `detach` does: a walk taken up
    /// where the unknown stands. O(1).
    pub fn detach_into(&mut self, unknown: Unknown) -> Detached {
        let depth = self.unknown_depth(unknown);
        let beneath = self.unknown_binders[unknown.index()];
        self.detach_under(depth, beneath)
    }

    fn detach_under(&mut self, depth: Depth, beneath: u32) -> Detached {
        Detached {
            scope: std::mem::take(&mut self.scope),
            base: std::mem::replace(&mut self.base, depth.0),
            beneath: std::mem::replace(&mut self.beneath, beneath),
        }
    }

    /// Brings back the binders `detach` set aside. A binder opened since
    /// and still open, as a walk that failed leaves one, is closed with
    /// no term: what was being written under it is given up. O(1).
    pub fn attach(&mut self, detached: Detached) {
        self.scope = detached.scope;
        self.base = detached.base;
        self.beneath = detached.beneath;
    }

    /// Closes, with no term, every binder opened past `depth`: what was
    /// being written under them is given up.
    ///
    /// # Panics
    ///
    /// When `depth` is inside the binders set aside.
    pub fn abandon(&mut self, depth: Depth) {
        let kept = depth
            .0
            .checked_sub(self.base)
            .expect("the binders set aside are not closed");
        self.scope.truncate(kept as usize);
    }

    /// Opens a binder inside every binder open now.
    pub fn bind(&mut self) -> Variable {
        self.parents.push(self.innermost_serial());
        self.serials += 1;
        self.scope.push(self.serials);
        Variable {
            level: self.depth().0 - 1,
            serial: self.serials,
        }
    }

    /// A mention of the binder at `level`, counted from the outermost, for
    /// whoever writes a value back as a term and knows where each of its
    /// variables was bound.
    ///
    /// # Panics
    ///
    /// When fewer binders stand around.
    pub fn at(&mut self, level: BinderLevel) -> Inferable {
        let index = self
            .depth()
            .variable_of(level)
            .expect("a variable is mentioned under its binder")
            .0;
        let node = self.node(Tag::Variable, index + 1, index);
        Inferable::known(self.small(node))
    }

    /// A mention of an open binder.
    ///
    /// # Panics
    ///
    /// When the binder is closed.
    pub fn variable(&mut self, variable: Variable) -> Inferable {
        assert!(
            variable
                .level
                .checked_sub(self.base)
                .and_then(|level| self.scope.get(level as usize))
                == Some(&variable.serial),
            "a variable is mentioned while its binder is open"
        );
        self.at(BinderLevel(variable.level))
    }

    /// States that a site of the block mentions a member of another
    /// block, where a mention is read at the site with no term written
    /// for it: a value a proposer offers (`luminus_rules`,
    /// `Check::applied`), which may be written back through the site.
    pub fn mention_read_at(&mut self, site: Site, import: Import) {
        self.store.mention_at(site.0.word(), import);
    }

    pub fn mention(&mut self, target: Target, site: Option<Site>) -> Inferable {
        let site = site.map_or(0, |site| site.0.word());
        if let (Target::Imported(import), true) = (target, site != 0) {
            self.store.mention_at(site, import);
        }
        let node = self.node(Tag::Mention, pack_target(target), site);
        Inferable::known(self.small(node))
    }

    /// A sort of a class at the level of `site`, or at the lowest level
    /// where it has none.
    pub fn sort(&mut self, class: Option<Class>, site: Option<Site>) -> Inferable {
        let node = self.node(
            Tag::Sort,
            pack_class(class),
            site.map_or(0, |site| site.0.word()),
        );
        Inferable::known(self.small(node))
    }

    /// A term written at `written`, as it stands at the depth now: itself
    /// where it names no binder or no binder was opened since, and
    /// otherwise the mention here of a new unknown of `written`'s
    /// binders, solved to the term as it is made, so the mention is of
    /// the term's class (`inferable.rs`). Freezing writes the solution
    /// raised by the binders opened between (`block.rs`). O(1).
    pub fn standing_here<C: Checkable>(&mut self, term: C, written: Depth) -> (C, Option<Unknown>) {
        let whole: Term = term.into();
        if self.depth() == written || self.store.free_range(whole.0) == 0 {
            return (term, None);
        }
        let detached = self.detach(written);
        let (unknown, _) = self.unknown();
        self.solutions[unknown.index()] = Some(whole);
        self.attach(detached);
        let mention = self.unknown_mention(unknown).term();
        (C::of_same_form(mention, TOKEN), Some(unknown))
    }

    /// A term written at `written`, as it stands at `at`, which stands
    /// between `written` and the depth now (`standing_here`); none where
    /// it does not. O(1).
    pub fn standing_at<C: Checkable>(
        &mut self,
        term: C,
        written: Depth,
        at: Depth,
    ) -> Option<(C, Option<Unknown>)> {
        if !at.encloses(written) || !self.depth().encloses(at) {
            return None;
        }
        let outer = self.detach(at);
        let standing = self.standing_here(term, written);
        self.attach(outer);
        Some(standing)
    }

    /// A new unknown of the binders open now, and the term that mentions
    /// it here.
    pub fn unknown(&mut self) -> (Unknown, Inferable) {
        let unknown = Unknown(u32::try_from(self.solutions.len()).expect("too many unknowns"));
        self.store.unknowns.push(self.depth().0);
        self.unknown_binders.push(self.innermost_serial());
        self.solutions.push(None);
        (unknown, self.unknown_mention(unknown))
    }

    /// The unknowns with no solution, in the order made. O(the unknowns).
    pub fn unsolved(&self) -> impl Iterator<Item = Unknown> + '_ {
        self.solutions
            .iter()
            .enumerate()
            .filter(|(_, solution)| solution.is_none())
            .map(|(index, _)| Unknown(index as u32))
    }

    /// A mention of an unknown under the binders open now, which are those
    /// it was made under and any opened since.
    ///
    /// # Panics
    ///
    /// When fewer binders are open than when it was made.
    pub fn unknown_mention(&mut self, unknown: Unknown) -> Inferable {
        let depth = self.depth();
        assert!(
            depth.encloses(self.unknown_depth(unknown)),
            "an unknown is mentioned under the binders it was made under"
        );
        let node = self.node(Tag::Unknown, depth.0, unknown.0);
        Inferable::known(self.small(node))
    }

    /// The binders that were open when an unknown was made: those it
    /// may see.
    #[must_use]
    pub fn unknown_depth(&self, unknown: Unknown) -> Depth {
        Depth(self.store.unknowns[unknown.index()])
    }

    /// Solves an unknown to a term under the binders it was made under.
    /// An unknown stands wherever a term does, where the rules infer too,
    /// so its solution is a term that infers (`inferable.rs`).
    ///
    /// # Panics
    ///
    /// When the term mentions a binder opened after the unknown was made.
    pub fn solve(&mut self, unknown: Unknown, solution: Inferable) {
        let solution = solution.term();
        assert!(
            self.store.free_range(solution.0) <= self.unknown_depth(unknown).0,
            "a solution stands under the binders of its unknown"
        );
        self.solutions[unknown.index()] = Some(solution);
    }

    /// Takes the solution of an unknown back.
    pub fn unsolve(&mut self, unknown: Unknown) {
        self.solutions[unknown.index()] = None;
    }

    /// Whether a term reaches an unknown with no solution, or the kind of
    /// a function type not found (`unsolved_reached`). O(the nodes it
    /// reaches), each read once.
    #[must_use]
    pub fn reaches_unsolved(&self, term: Term) -> bool {
        self.unsolved_reached(term).is_some()
    }

    /// Whether an unknown has neither a solution nor, where it stands for
    /// the kind of a function type, a kind found. O(1).
    #[must_use]
    pub fn is_unsolved(&self, unknown: Unknown) -> bool {
        solution_of(&self.solutions, unknown).is_err()
            && self.kinds.get(unknown.index()).copied().flatten().is_none()
    }

    /// The first unknown a term reaches that has no solution, or that
    /// stands for the kind of a function type not found, through the
    /// solutions of the unknowns it reaches: what `freeze` refuses
    /// (`FreezeError::Unsolved`), asked of each node by the two readings
    /// the freeze asks (`solution_of`, `kind_of_head`). It stays unsolved
    /// until it is solved, so whoever waits on the term asks again only
    /// then. The walk is not the freeze's, which copies each node into
    /// tables the size of the builder, but the children of each node as
    /// the store holds them (`share::children`). O(the nodes it reaches),
    /// each read once.
    #[must_use]
    pub fn unsolved_reached(&self, term: Term) -> Option<Unknown> {
        let mut seen = luminus_structures::Set::default();
        let mut stack = vec![term.0];
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            let node = self.store.nodes[id];
            let extra = self.store.words(node);
            match node.tag() {
                Tag::Unknown => match solution_of(&self.solutions, Unknown(node.payload)) {
                    Ok(solution) => stack.push(solution.0),
                    Err(unknown) => return Some(unknown),
                },
                Tag::FunctionType | Tag::Function | Tag::TupleType => {
                    if let Err(unknown) = kind_of_head(&self.kinds, extra) {
                        return Some(unknown);
                    }
                }
                Tag::Variable
                | Tag::Mention
                | Tag::Sort
                | Tag::Application
                | Tag::Branch
                | Tag::Sequence
                | Tag::Tuple
                | Tag::Projection
                | Tag::Match
                | Tag::Number
                | Tag::List
                | Tag::Primitive
                | Tag::Cast
                | Tag::Ap
                | Tag::Decided
                | Tag::Offset => {}
            }
            let (children, _) = crate::share::children(node, extra);
            for child in children {
                let word = extra[child.at as usize];
                let word = match child.packed {
                    true => crate::store::default_word(word) - 1,
                    false => word,
                };
                stack.extend(Id::from_word(word));
            }
        }
        None
    }

    /// A call of `function`, whose type the rules find, that gives every
    /// argument.
    pub fn application(&mut self, function: Inferable, arguments: &[Term]) -> Inferable {
        let function = function.term();
        let start = self.store.extra.len();
        let mut range = self.store.free_range(function.0);
        self.store.extra.push(function.0.word());
        self.store.extra.push(count(arguments.len()));
        for argument in arguments {
            range = range.max(self.store.free_range(argument.0));
            self.store.extra.push(argument.0.word());
        }
        Inferable::known(Term(self.large(Tag::Application, range, start), 0))
    }

    /// A function type, which closes its binders.
    ///
    /// # Panics
    ///
    /// When the binders are not the innermost open ones, in their order,
    /// here and in `function` and `branch`.
    pub fn function_type(
        &mut self,
        kind: impl Into<Kinded<Unknown>>,
        binders: &[(Variable, Binder)],
        result: impl Into<Term>,
    ) -> Inferable {
        let result = result.into();
        Inferable::known(Term(
            self.binding(Tag::FunctionType, kind.into(), binders, Some(result)),
            0,
        ))
    }

    /// A function, which closes its binders. It only checks
    /// (`inferable.rs`).
    pub fn function(
        &mut self,
        kind: impl Into<Kinded<Unknown>>,
        binders: &[(Variable, Binder)],
        body: impl Into<Term>,
    ) -> Term {
        let body = body.into();
        Term(
            self.binding(Tag::Function, kind.into(), binders, Some(body)),
            0,
        )
    }

    /// An unknown that stands for the kind of a function type until it
    /// is found. No term mentions it.
    pub fn kind_unknown(&mut self) -> Unknown {
        self.unknown().0
    }

    /// Says the kind an unknown stands for; none takes it back.
    pub fn find_kind(&mut self, unknown: Unknown, kind: Option<Kind>) {
        if self.kinds.len() <= unknown.index() {
            self.kinds.resize(unknown.index() + 1, None);
        }
        self.kinds[unknown.index()] = kind;
    }

    /// The kind an unknown stands for, once it is found.
    #[must_use]
    pub fn kind_found(&self, unknown: Unknown) -> Option<Kind> {
        self.kinds.get(unknown.index()).copied().flatten()
    }

    /// A tuple type, which closes its binders: they are its fields.
    pub fn tuple_type(&mut self, binders: &[(Variable, Binder)]) -> Inferable {
        Inferable::known(Term(
            self.binding(Tag::TupleType, Kinded::Is(Kind::Runs), binders, None),
            0,
        ))
    }

    /// A value of a tuple type, one term for each field. It only checks
    /// (`inferable.rs`).
    pub fn tuple(&mut self, fields: &[Term]) -> Term {
        let start = self.store.extra.len();
        let mut range = 0;
        self.store.extra.push(count(fields.len()));
        for field in fields {
            range = range.max(self.store.free_range(field.0));
            self.store.extra.push(field.0.word());
        }
        Term(self.large(Tag::Tuple, range, start), 0)
    }

    /// A number of a type: a magnitude with no zero word at its high
    /// end, and whether it is below zero.
    ///
    /// # Panics
    ///
    /// Where the magnitude ends in a zero word, or zero is negative.
    pub fn number(
        &mut self,
        type_: impl Into<Term>,
        negative: bool,
        magnitude: &[u32],
    ) -> Inferable {
        let type_ = type_.into();
        assert!(magnitude.last() != Some(&0), "a number has one spelling");
        assert!(!negative || !magnitude.is_empty(), "zero has no sign");
        let start = self.store.extra.len();
        let range = self.store.free_range(type_.0);
        self.store
            .extra
            .extend([type_.0.word(), u32::from(negative), count(magnitude.len())]);
        self.store.extra.extend_from_slice(magnitude);
        Inferable::known(Term(self.large(Tag::Number, range, start), 0))
    }

    /// A closed number above zero more than a value, at the type of
    /// both.
    ///
    /// # Panics
    ///
    /// Where the number is zero or ends in a zero word.
    pub fn offset(
        &mut self,
        type_: impl Into<Term>,
        by: &[u32],
        rest: impl Into<Term>,
    ) -> Inferable {
        let type_ = type_.into();
        let rest = rest.into();
        assert!(
            by.last().is_some_and(|&high| high != 0),
            "a number above zero, in its one spelling"
        );
        let start = self.store.extra.len();
        let range = self
            .store
            .free_range(type_.0)
            .max(self.store.free_range(rest.0));
        self.store
            .extra
            .extend([type_.0.word(), rest.0.word(), count(by.len())]);
        self.store.extra.extend_from_slice(by);
        Inferable::known(Term(self.large(Tag::Offset, range, start), 0))
    }

    /// The list of some values, at a type.
    pub fn list(&mut self, type_: impl Into<Term>, items: &[Term]) -> Inferable {
        let type_ = type_.into();
        let start = self.store.extra.len();
        let mut range = self.store.free_range(type_.0);
        self.store
            .extra
            .extend([type_.0.word(), count(items.len())]);
        for item in items {
            range = range.max(self.store.free_range(item.0));
            self.store.extra.push(item.0.word());
        }
        Inferable::known(Term(self.large(Tag::List, range, start), 0))
    }

    /// An operation only the checker writes, of the type it states, with
    /// its parts by name (`Primitive`).
    pub fn primitive(
        &mut self,
        type_: impl Into<Term>,
        primitive: WrittenPrimitive<'_>,
    ) -> Inferable {
        let type_ = type_.into();
        let start = self.store.extra.len();
        let mut range = self.store.free_range(type_.0);
        // A constructor past what the word holds makes the builder too
        // large, which `freeze` refuses; the word written is of none.
        let [word, second] = crate::store::pack_primitive(&primitive).unwrap_or_else(|_| {
            self.too_large = true;
            [0, 0]
        });
        // The count of the parts, written once they are.
        self.store.extra.extend([type_.0.word(), word, second, 0]);
        primitive.parts(|part| {
            range = range.max(self.store.free_range(part.0));
            self.store.extra.push(part.0.word());
        });
        self.store.extra[start + 3] = count(self.store.extra.len() - start - 4);
        Inferable::known(Term(self.large(Tag::Primitive, range, start), 0))
    }

    /// The field `field`, counted from zero, of a value whose type the
    /// rules find.
    pub fn projection(&mut self, value: Inferable, field: u32) -> Inferable {
        let value = value.term();
        let start = self.store.extra.len();
        let range = self.store.free_range(value.0);
        self.store.extra.extend([value.0.word(), field]);
        Inferable::known(Term(self.large(Tag::Projection, range, start), 0))
    }

    /// A value of the type `from` seen at the type `to`, along a proof,
    /// whose type the rules find, that the two are equal.
    pub fn cast(
        &mut self,
        from: impl Into<Term>,
        to: impl Into<Term>,
        proof: Inferable,
        value: impl Into<Term>,
    ) -> Inferable {
        let from = from.into();
        let to = to.into();
        let value = value.into();
        Inferable::known(Term(
            self.four(Tag::Cast, [from, to, proof.term(), value]),
            0,
        ))
    }

    /// The proof that a family, whose type the rules find, gives equal
    /// types at two equal values, along a proof whose type they find.
    pub fn ap(
        &mut self,
        family: Inferable,
        left: impl Into<Term>,
        right: impl Into<Term>,
        proof: Inferable,
    ) -> Inferable {
        let left = left.into();
        let right = right.into();
        Inferable::known(Term(
            self.four(Tag::Ap, [family.term(), left, right, proof.term()]),
            0,
        ))
    }

    /// The one way from a term that only checks to one that infers
    /// (`inferable.rs`): the name of a sequence that binds `value` with
    /// `type_`, `{ x: type_ = value; x }`, written where the builder
    /// stands. O(1).
    pub fn bound_with_type(&mut self, value: impl Into<Term>, type_: impl Into<Term>) -> Inferable {
        let value = value.into();
        let type_ = type_.into();
        let variable = self.bind();
        let name = self.variable(variable).term();
        let statement = Bound::Bind {
            name: (variable, None),
            type_,
            mark: None,
            constant: false,
            value,
        };
        Inferable::known(self.sequence(&[statement], name))
    }

    /// A hole the checker decided (`language/proofs.md`, Proofs): its
    /// closed goal, the function type over the `locals` it reads and its
    /// hypotheses, and the words of the certificate (`arithmetic.rs`).
    pub fn decided(
        &mut self,
        goal: impl Into<Term>,
        locals: u32,
        certificate: &[u32],
    ) -> Inferable {
        let goal = goal.into();
        let start = self.store.extra.len();
        let range = self.store.free_range(goal.0);
        self.store.extra.extend([goal.0.word(), locals]);
        self.store.extra.push(count(certificate.len()));
        self.store.extra.extend_from_slice(certificate);
        Inferable::known(Term(self.large(Tag::Decided, range, start), 0))
    }

    fn four(&mut self, tag: Tag, parts: [Term; 4]) -> Id<Node> {
        let start = self.store.extra.len();
        let mut range = 0;
        for part in parts {
            range = range.max(self.store.free_range(part.0));
            self.store.extra.push(part.0.word());
        }
        self.large(tag, range, start)
    }

    /// A sequence, which closes the binders of the names its statements
    /// bind, each statement its own. Each statement stands under the
    /// names before it, and the result under all. O(the statements and
    /// the names).
    pub fn sequence(&mut self, statements: &[Bound], result: impl Into<Term>) -> Term {
        let result = result.into();
        let variables: Vec<Variable> = statements.iter().flat_map(Bound::variables).collect();
        self.close(variables.iter().copied());
        let start = self.store.extra.len();
        let mut range = self.under(result, variables.len());
        self.store.extra.extend([
            count(variables.len()),
            result.0.word(),
            count(statements.len()),
            0,
        ]);
        let name_word = |name: &(Variable, Option<Name>)| name.1.map_or(0, Id::word);
        let mut before = 0;
        for statement in statements {
            match *statement {
                Bound::Case(ref take) => {
                    let rest = &take.rest;
                    let at = self.store.extra.len();
                    let scrutinee = take.scrutinee.term();
                    range = range
                        .max(self.under(scrutinee, before))
                        .max(self.branch_under(take.motive, before));
                    self.store.extra.extend([
                        crate::store::head_word(count(take.names()), CASE),
                        count(rest.hypotheses.len()),
                        0,
                        scrutinee.0.word(),
                        take.motive.0.word(),
                    ]);
                    let arms = (&take.branches, take.default, Some(rest.constructor));
                    let (arms_range, pair) = self.arms_record(arms, before);
                    range = range.max(arms_range);
                    self.store.extra[at + 2] = count(pair.unwrap_or_default());
                    let names = rest
                        .fields
                        .iter()
                        .chain(rest.hypotheses.iter().map(|(name, _)| name));
                    self.store.extra.extend(names.map(name_word));
                    let first = before + rest.fields.len();
                    for (position, (_, type_)) in rest.hypotheses.iter().enumerate() {
                        range = range.max(self.under(*type_, first + position));
                        self.store.extra.push(type_.0.word());
                    }
                    before += take.names();
                }
                Bound::Bind {
                    ref name,
                    type_,
                    mark,
                    constant,
                    value,
                } => {
                    range = range
                        .max(self.under(type_, before))
                        .max(self.under(value, before));
                    self.store.extra.extend([
                        crate::store::head_word(0, crate::store::BIND),
                        type_.0.word(),
                        name_word(name),
                        pack_mark(mark, constant),
                        value.0.word(),
                    ]);
                    before += 1;
                }
                Bound::Join {
                    ref name,
                    type_,
                    value,
                    ref ends,
                } => {
                    range = range
                        .max(self.under(type_, before))
                        .max(self.under(value, before + 1));
                    let (flag, words): (u32, Vec<u32>) = match ends {
                        JoinEnds::Order(order) => (crate::store::ORDERED, order.clone()),
                        JoinEnds::Unbounded => (crate::store::UNBOUNDED, Vec::new()),
                        // The names of its parameters, which follow its
                        // own.
                        JoinEnds::Rest(parameters) => (
                            crate::store::LABEL,
                            parameters.iter().map(name_word).collect(),
                        ),
                    };
                    self.store.extra.extend([
                        crate::store::head_word(count(words.len()), crate::store::JOIN),
                        type_.0.word(),
                        name_word(name),
                        flag,
                        value.0.word(),
                    ]);
                    self.store.extra.extend(words);
                    before += 1;
                    if let JoinEnds::Rest(parameters) = ends {
                        before += parameters.len();
                    }
                }
                Bound::Open { value, ref names } => {
                    let value = value.term();
                    range = range.max(self.under(value, before));
                    self.store.extra.extend([
                        crate::store::head_word(count(names.len()), OPEN),
                        value.0.word(),
                    ]);
                    self.store.extra.extend(names.iter().map(name_word));
                    before += names.len();
                }
            }
        }
        self.store.extra[start + 3] = count(self.store.extra.len() - start - 4);
        Term(self.large(Tag::Sequence, range, start), 0)
    }

    /// A `match`: a case with no rest. O(the branches).
    pub fn case(&mut self, case: CaseBound) -> Inferable {
        let start = self.store.extra.len();
        let scrutinee = case.scrutinee.term();
        let mut range = self
            .under(scrutinee, 0)
            .max(self.branch_under(case.motive, 0));
        let (branches, default, respects) = match case.arms {
            ArmsBound::Constructors { branches, default } => (branches, default, None),
            ArmsBound::Quotient { class, respects } => (
                BTreeMap::from([(ConstructorNumber::ONLY, class)]),
                None,
                Some(respects),
            ),
        };
        if let Some(respects) = respects {
            range = range.max(self.branch_under(respects, 0));
        }
        self.store.extra.extend([
            scrutinee.0.word(),
            case.motive.0.word(),
            respects.map_or(0, |branch| branch.0.word()),
        ]);
        range = range.max(self.arms_record((&branches, default, None), 0).0);
        Inferable::known(Term(self.large(Tag::Match, range, start), 0))
    }

    /// Writes the record of the arms of a case standing under `before`
    /// names of its sequence (`read_arms`): its default, then each
    /// branch with the number of its constructor, and the rest's pair
    /// among them where it has one. The answer is their free range seen
    /// from outside the sequence, and which pair is the rest's.
    fn arms_record(
        &mut self,
        (branches, default, rest): (
            &BTreeMap<ConstructorNumber, Branch>,
            Option<Branch>,
            Option<ConstructorNumber>,
        ),
        before: usize,
    ) -> (u32, Option<usize>) {
        let mut range = default.map_or(0, |branch| self.branch_under(branch, before));
        self.store.extra.extend([
            default.map_or(0, |branch| branch.0.word()),
            count(branches.len() + usize::from(rest.is_some())),
        ]);
        let mut pair = None;
        for (index, (&number, &branch)) in branches.iter().enumerate() {
            if let Some(rest) = rest.filter(|rest| pair.is_none() && *rest < number) {
                self.store.extra.extend([rest.0, 0]);
                pair = Some(index);
            }
            range = range.max(self.branch_under(branch, before));
            self.store.extra.extend([number.0, branch.0.word()]);
        }
        if let Some(rest) = rest.filter(|_| pair.is_none()) {
            self.store.extra.extend([rest.0, 0]);
            pair = Some(branches.len());
        }
        (range, pair)
    }

    fn binding(
        &mut self,
        tag: Tag,
        kind: Kinded<Unknown>,
        binders: &[(Variable, Binder)],
        inside: Option<Term>,
    ) -> Id<Node> {
        self.close(binders.iter().map(|(variable, _)| *variable));
        let start = self.store.extra.len();
        let mut range = inside.map_or(0, |inside| self.under(inside, binders.len()));
        let stated = match kind {
            Kinded::Is(kind) => pack_kind(kind),
            Kinded::Waits(_) => WAITS,
        };
        self.store
            .extra
            .push(crate::store::head_word(count(binders.len()), stated));
        self.store
            .extra
            .push(inside.map_or(0, |inside| inside.0.word()));
        for (position, (_, binder)) in binders.iter().enumerate() {
            range = range.max(self.under(binder.type_, position));
            if let Default::Given(default) = binder.default {
                range = range.max(self.under(default, position));
            }
            self.store.extra.push(binder.type_.0.word());
            self.store.extra.push(binder.name.map_or(0, Id::word));
            self.store.extra.push(pack_mark_and_default(
                binder.mark,
                binder.constant,
                binder.default,
            ));
        }
        if let Kinded::Waits(unknown) = kind {
            self.store.extra.push(unknown.0);
        }
        self.large(tag, range, start)
    }

    /// A branch of a case or its motive, which closes the binders of its
    /// names.
    pub fn branch(&mut self, names: &[(Variable, Option<Name>)], body: impl Into<Term>) -> Branch {
        let body = body.into();
        self.branch_with(names, &[], body)
    }

    /// A branch whose last names are hypotheses: `hypotheses` holds the
    /// type of each, under the names before it.
    ///
    /// # Panics
    ///
    /// When there are more hypotheses than names.
    pub fn branch_with(
        &mut self,
        names: &[(Variable, Option<Name>)],
        hypotheses: &[Term],
        body: impl Into<Term>,
    ) -> Branch {
        let body = body.into();
        self.close(names.iter().map(|(variable, _)| *variable));
        let start = self.store.extra.len();
        let mut range = self.under(body, names.len());
        let fields = names
            .len()
            .checked_sub(hypotheses.len())
            .expect("the hypotheses are among the names");
        self.store
            .extra
            .extend([count(names.len()), count(hypotheses.len()), body.0.word()]);
        for (_, name) in names {
            self.store.extra.push(name.map_or(0, Id::word));
        }
        for (position, type_) in hypotheses.iter().enumerate() {
            range = range.max(self.under(*type_, fields + position));
            self.store.extra.push(type_.0.word());
        }
        Branch(self.large(Tag::Branch, range, start), 0)
    }

    /// The free range of a branch seen from outside `binders` binders.
    fn branch_under(&self, branch: Branch, binders: usize) -> u32 {
        self.store
            .free_range(branch.0)
            .saturating_sub(count(binders))
    }

    /// The free range of a term seen from outside `binders` binders.
    fn under(&self, term: Term, binders: usize) -> u32 {
        self.store.free_range(term.0).saturating_sub(count(binders))
    }

    fn close(&mut self, variables: impl ExactSizeIterator<Item = Variable>) {
        let outside = self
            .scope
            .len()
            .checked_sub(variables.len())
            .expect("a constructor closes binders that are open");
        for (position, variable) in variables.enumerate() {
            assert!(
                (variable.level - self.base) as usize == outside + position
                    && self.scope[outside + position] == variable.serial,
                "a constructor closes the innermost binders, in their order"
            );
        }
        self.scope.truncate(outside);
    }

    /// A node, or one with no field where its field is past what a node
    /// holds: the builder is then too large, and `freeze` refuses it.
    fn node(&mut self, tag: Tag, field: u32, payload: u32) -> Node {
        Node::new(tag, field, payload).unwrap_or_else(|_| {
            self.too_large = true;
            Node::new(tag, 0, payload).expect("a field of zero fits")
        })
    }

    fn small(&mut self, node: Node) -> Term {
        let hash = hash_words(&[node.head, node.payload]);
        let nodes = &self.store.nodes;
        if let Some(found) = self.table.find(hash, |id| nodes[id] == node) {
            return Term(found, 0);
        }
        let id = self.store.nodes.push(node);
        self.table.insert(hash, id);
        Term(id, 0)
    }

    /// Interns the node whose words are the tail of `extra` from `start`.
    /// The words of a form say how many they are, so two nodes of one tag
    /// that agree over the length of one are equal.
    fn large(&mut self, tag: Tag, range: u32, start: usize) -> Id<Node> {
        let node = self.node(
            tag,
            range,
            u32::try_from(start).expect("the terms of a block fit in 2^32 words"),
        );
        let (extra, nodes) = (&self.store.extra, &self.store.nodes);
        let words = &extra[start..];
        let hash = hash_words(words) ^ u64::from(node.head).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let found = self.table.find(hash, |id| {
            let other = nodes[id];
            let at = other.payload as usize;
            other.head == node.head && extra[at..at + words.len()] == *words
        });
        if let Some(found) = found {
            self.store.extra.truncate(start);
            return found;
        }
        let id = self.store.nodes.push(node);
        self.table.insert(hash, id);
        id
    }
}

impl std::default::Default for TermBuilder<'_> {
    fn default() -> Self {
        Self::new()
    }
}

fn count(length: usize) -> u32 {
    u32::try_from(length)
        .ok()
        .filter(|length| *length < 1 << 24)
        .expect("a form holds fewer than 2^24 parts")
}

impl Read for TermBuilder<'_> {
    type Unknown = Unknown;

    fn solution(&self, unknown: Unknown) -> Option<Term> {
        self.solutions[unknown.index()]
    }

    fn form(&self, term: Term) -> Form<'_, Unknown> {
        self.store.form(term)
    }

    read_store!();

    /// A definition of the block being written is above every other: its
    /// height is known when the block is frozen.
    fn height(&self, _member: Member) -> u32 {
        u32::MAX
    }

    /// None until whoever writes the block states it (`set_acts`).
    fn acts(&self, member: Member) -> Option<Acts> {
        match self.acts_stated.get(member.index()) {
            Some(true) => self.stated(member).map(|stated| stated.acts),
            _ => None,
        }
    }

    fn defined(&self, _site: Site) -> Option<&[crate::levels::Atom]> {
        None
    }
}

impl<'s> Imports<'s> for crate::TermBuilder<'s> {
    fn imported(&self, import: crate::Import) -> (&'s std::sync::Arc<crate::Block>, Member) {
        crate::TermBuilder::imported(self, import)
    }
}

/// What an unknown stands for in a term: its solution, or the unknown
/// where it has none, which `freeze` refuses (`FreezeError::Unsolved`).
/// The one reading of an unknown that the freeze and `unsolved_reached`
/// share. O(1).
pub(crate) fn solution_of(solutions: &[Option<Term>], unknown: Unknown) -> Result<Term, Unknown> {
    solutions
        .get(unknown.index())
        .copied()
        .flatten()
        .ok_or(unknown)
}

/// The kind the head of a function type, a function or a tuple type
/// states, given the words of its node: its own, or the kind found for
/// the unknown it waits on; that unknown where none is found, which
/// `freeze` refuses (`FreezeError::Unsolved`). The one reading of a
/// kind that waits that the freeze and `unsolved_reached` share. O(1).
pub(crate) fn kind_of_head(kinds: &[Option<Kind>], words: &[u32]) -> Result<Kind, Unknown> {
    let head = words[0];
    match crate::store::head_kind(head) {
        WAITS => {
            let count = crate::store::head_count(head) as usize;
            let unknown = Unknown(words[2 + 3 * count]);
            kinds.get(unknown.index()).copied().flatten().ok_or(unknown)
        }
        packed => Ok(crate::store::unpack_kind(packed)),
    }
}
