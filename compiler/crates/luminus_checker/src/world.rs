//! What every rule of a check shares (`scratchpad/kernel-on-machine/design.md`):
//! the block in work, which does not change, and what only grows: the
//! store of values, the contexts, the questions asked and their answers.
//! A rule is given it by `&`, and nothing in it can be changed in a way
//! another rule sees but by adding what an equal addition would give.
//!
//! Time: O(1) expected for each handle made or read.

use luminus_rules::{ContentOrder, Datum, InRun as _, Refusal};
use luminus_structures::{Contents, Filled, Handle, Interned, InternedSets, Kept, Shareable};
use luminus_terms::{Block, Class, Declaration, Form, Member, Read as _, Term};

use crate::computation::Rules;
use crate::evaluate::Reader;
use crate::features::actions::{Acting, Reason};
use crate::features::termination::held::{Held, HeldNode};
use crate::features::termination::{Ends, ReachedNode};
use crate::features::uses::{Path, PathNode, Usage, UsesNode};
use crate::values::{
    Closure, Environment, Global, Head, Instance, Node, Refinements, Spine, Store, Value,
};

/// Where a kind nobody wrote is: the function type written at `place`,
/// read in `scope`. One node read under one scope is one function type,
/// so these two make one site. Interned in the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, luminus_rules::ContentOrder)]
pub struct KindSiteMade {
    pub place: luminus_terms::SourcePlace,
    pub scope: crate::holes::Scope,
}

/// What the maker of a kind site says: its hole is a name, which no rule
/// tells and `KindAt` answers.
#[derive(
    Clone, Copy, PartialEq, Eq, Hash, Debug, luminus_rules::Datum, luminus_rules::ContentOrder,
)]
pub struct KindSiteDescribed(pub luminus_structures::Handle<KindSiteMade>);

/// A kind site: where it was made, and the function type it is the kind
/// of.
pub type KindSite = (
    luminus_structures::Handle<KindSiteMade>,
    luminus_terms::Term,
);

/// What the try of a block is for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Role {
    /// A block handed in, its terms and its table of levels written: the
    /// try checks them (`AdmitBlock`).
    Checks,
    /// A block written by hand, with no table: the try checks its terms
    /// and finds the least ranks (`AdmitBlock`).
    Proposes,
    /// The block the elaborator writes as its try runs (`ElaborateBlock`).
    Elaborates,
}

/// The block in work, and what the rules share.
pub struct World<'b> {
    /// The members of the block in work, their names, sites and imports.
    pub(crate) block: crate::sources::Frozen<'b>,
    /// The block in work and the store that grows as a source names them
    /// for the order by structure (`sources.rs`).
    pub(crate) in_work: crate::sources::InWork,
    pub(crate) grown: crate::sources::Grown,
    /// The declaration of each member of the block in work, with the
    /// source its terms are in, filled from a block whose terms are all
    /// written; the elaborator's facts of its members give its own
    /// (`member_facts.rs`).
    pub(crate) declarations: Filled<Member, (Declaration, crate::values::Source)>,
    /// What the facts of the members of the block in work hold
    /// (`member_facts.rs`).
    pub(crate) told_members: Interned<(Declaration, crate::values::Source)>,
    /// The last constructor of the block in work, where it has one, and
    /// where it is written: a clock that does not declare it reads the
    /// declarations of a `type` that lacks constructors
    /// (`World::declaring`).
    last_constructor: Option<(Member, luminus_terms::Written)>,
    /// What the block's try is for: the block's facts are its question's.
    role: Role,
    pub(crate) store: Store,
    pub(crate) contexts: Interned<ContextNode>,
    pub(crate) asked: Interned<Asked>,
    /// The nodes of the source questions stand for (`Asked::node`).
    nodes: Interned<luminus_terms::SourcePlace>,
    /// What each comparison compares (`features/conversion.rs`, `Converts`).
    pub(crate) compared: Interned<crate::features::conversion::Compared>,
    /// The pairs conversion met at a hole (`features/conversion.rs`, `Unify`).
    pub(crate) unifies: Interned<crate::features::conversion::Unifying>,
    /// What holes are told, and the scopes they are told at (`holes.rs`).
    pub(crate) solutions: Interned<crate::holes::SolutionNode>,
    /// The names of binders a node's questions say (`holes.rs`,
    /// `BinderNames`).
    pub(crate) binder_names: Interned<Box<[crate::holes::NamedBinder]>>,
    /// The heads of solutions (`holes.rs`, `SolvedHead`).
    pub(crate) heads: Interned<crate::holes::HeadOfSolution>,
    /// Where the parts of values under binders stand (`holes.rs`,
    /// `Binding`).
    pub(crate) bindings: Interned<(crate::holes::Solved, u32, u32)>,
    pub(crate) scopes: Interned<(crate::values::ReadUnder<()>, Member)>,
    pub(crate) typed: Interned<TypedNode>,
    /// What each answer of typing placed and told (`features/answers.rs`,
    /// `Log`), each event and placement by its shape, the binders it bound
    /// together, and the order a join point goes down by.
    pub(crate) logs: Interned<Box<[crate::features::answers::Step]>>,
    /// What each count asks of (`questions.rs`, `Count`).
    pub(crate) counts: Interned<crate::questions::CountAsked>,
    pub(crate) events: Interned<crate::features::answers::Event>,
    pub(crate) placements: Interned<crate::features::answers::Stands>,
    pub(crate) binders: Interned<Box<[crate::features::answers::Binder]>>,
    pub(crate) orders: Interned<crate::features::answers::Positions>,
    /// The variables an answer of typing mentions (`features/uses.rs`,
    /// `Mentions`).
    pub(crate) mentions: Interned<Box<[crate::features::uses::Mention]>>,
    /// The members a block's ends are asked over (`features/block.rs`).
    pub(crate) stood: Interned<Box<[Member]>>,
    /// The members with the declarations their questions check
    /// (`features/block.rs`, `Declare` and `Define`).
    pub(crate) declarings: Interned<crate::features::block::Declaring>,
    /// What the elaborator's blocks answer (`features/block.rs`).
    pub(crate) elaborations: Interned<crate::features::block::ElaboratedBlock>,
    pub(crate) members_said: Interned<Box<[Option<Refusal>]>>,
    /// What answers carry of the cycles around them
    /// (`features/termination/`).
    pub(crate) reached: Interned<ReachedNode>,
    /// What values hold that may not end (`features/termination/held.rs`).
    pub(crate) held: Interned<HeldNode>,
    /// What answers used and what flows out of them
    /// (`features/uses.rs`).
    pub(crate) uses: Interned<UsesNode>,
    pub(crate) paths: Interned<PathNode>,
    pub(crate) faults: Interned<Fault>,
    /// The least way to each imported block through the imports, by
    /// which sources are ordered (`values.rs`, `World::source_order`).
    pub(crate) import_ways: Interned<crate::values::ImportSlots>,
    pub(crate) import_way_of: Filled<Handle<crate::values::Held>, Option<crate::values::ImportWay>>,
    /// The sets of what rules tell of the block's levels, the values of
    /// the block's fact (`table.rs`).
    pub(crate) told_sets: InternedSets<crate::table::Told>,
    /// The sets of members of the block in work an answer mentions where
    /// it runs, unseen (`features/actions.rs`, `Acting`).
    pub(crate) member_sets: InternedSets<Member>,
    /// The atoms of each level made, as a set the engine reads in order
    /// (`values.rs`, `level`).
    pub(crate) level_atoms: InternedSets<crate::values::LevelAtom>,
    /// The sets of what members' attempts told of actions
    /// (`features/actions.rs`, `ActionsTold`).
    pub(crate) action_sets: InternedSets<crate::features::actions::ActionTold>,
    /// The sets of the calls members' attempts told where the block in
    /// work states no lists (`features/termination/mod.rs`, `CallsTold`).
    pub(crate) call_sets: InternedSets<crate::features::termination::CallTold>,
    /// The sets of what calls of a join point pass, where the block in
    /// work states no order (`JoinCallsTold`).
    pub(crate) join_call_sets: InternedSets<Box<[crate::features::termination::ArgumentRead]>>,
    /// The sets of the places members' attempts told where the block in
    /// work states none (`HoldsTold`).
    pub(crate) hold_sets: InternedSets<crate::features::termination::HoldTold>,
    /// Which members of the block in work are actions, as its try states
    /// them (`features/actions.rs`, `ActionsStated`).
    pub(crate) statements: Interned<Box<[luminus_terms::Acts]>>,
    /// The table of the block's levels, once found (`table.rs`).
    pub(crate) tables: Interned<crate::table::Table>,
    /// The C type of each declared function of the block in work that has
    /// one of its own (`features/copies.rs`, `Crossed`).
    pub(crate) prototypes: Interned<luminus_terms::crossing::Prototype>,
    /// The layouts asked and found (`layout.rs`).
    pub(crate) layouts: crate::layout::Tables,
    /// The properties of types asked (`features/properties`).
    pub(crate) properties: crate::features::properties::Tables,
    /// The rules of computation the block states (`computation.rs`).
    pub(crate) rules: Result<Rules, Wrong>,
    /// What each rule keeps of its own across its steps.
    pub(crate) kept: Kept,
    /// The rows of equalities no term writes (`equality.rs`).
    pub(crate) rows: crate::equality::Rows,
    /// The rows of the table of known names (`features/known.rs`).
    pub(crate) known_rows: crate::features::known::Rows,
    /// Where each site of a kind nobody wrote was made.
    pub kind_sites_made: Interned<KindSiteMade>,
    /// Of each site of a kind nobody wrote (`KindAt`), where it was made
    /// and the function type it is the kind of: filled where the
    /// elaborator makes the name, before any term holds it.
    pub kind_sites: Filled<luminus_rules::Name, KindSite>,
    /// Who says what the block in work reads in a role where its block
    /// states none: the elaborator, from its names (`Statings`); none for
    /// a block whose terms are all written, which states all it reads.
    statings: Option<&'b (dyn Statings + Sync + luminus_rules::HoldsNoRegion)>,
    /// What `statings` said of each role read, the member and the mention
    /// it wrote: the block frozen states each (`stated_mentions`).
    stated_reads: Filled<RoleRead, Option<(Global, Instance, Term)>>,
    /// What `statings` said of the rules in force on each head read, a
    /// member of another block: the block frozen states each mention.
    rules_read: Filled<Global, Handle<RulesOn>>,
    rules_on: Interned<RulesOn>,
}

/// The rules in force on one head, each with the mention of its lemma
/// written into the store that grows.
#[derive(PartialEq, Eq, Hash, Debug)]
pub(crate) struct RulesOn {
    pub(crate) rules: Box<[crate::computation::Rule]>,
    mentions: Box<[Term]>,
}

/// A role read: its kind, and the member it is of.
type RoleRead = (luminus_terms::Stating, Option<Global>);

/// Who says what a block in work reads in a role (`Known::stating`), where
/// its block states none: a pure function of the names, so a role read is
/// the same in every order. It writes the mention of the member into the
/// store that grows, where the block frozen states it (`Block::rules`).
pub trait Statings: Shareable + luminus_rules::HoldsNoRegion {
    /// The mention of the member read in the role `stating` of `named`,
    /// a member of `block`; none where the names give none.
    fn stated(
        &self,
        stating: luminus_terms::Stating,
        named: Option<(&std::sync::Arc<Block>, Member)>,
        written: &luminus_terms::GrowingTerms<luminus_rules::Hole>,
    ) -> Option<Term>;

    /// The mention of the lemma of each rule of computation in force on
    /// `head`, a member of `block`, that conversion reads: none where the
    /// names give none.
    fn rules_on(
        &self,
        head: (&std::sync::Arc<Block>, Member),
        written: &luminus_terms::GrowingTerms<luminus_rules::Hole>,
    ) -> Vec<Term>;
}

// The rules share the world by `&`, so all it holds is `Shareable`: what
// does not change, the stores that only grow and the memos of pure
// functions (`luminus_structures`, `shareable.rs`).
const _: fn() = || {
    fn shareable<T: Shareable>() {}
    shareable::<World<'static>>();
};

impl AsRef<Kept> for World<'_> {
    fn as_ref(&self) -> &Kept {
        &self.kept
    }
}

impl<'b> World<'b> {
    /// The world of a block whose terms are all written: each member's
    /// declaration is the block's.
    pub fn new(block: &'b Block) -> World<'b> {
        World::of_written(block, Role::Checks)
    }

    /// The world of a block written by hand, which no elaborator hands in
    /// with its table of levels: its try finds the least ranks
    /// (`crate::with_levels`).
    pub fn proposing(block: &'b Block) -> World<'b> {
        World::of_written(block, Role::Proposes)
    }

    /// The world of a block whose terms are all written, its try for
    /// `role`.
    fn of_written(block: &'b Block, role: Role) -> World<'b> {
        let world = World::made(block, role);
        for member in block.members() {
            if let Some(declaration) = block.declaration(member) {
                world
                    .declarations
                    .fill(member, (declaration, crate::values::Source::Work));
            }
        }
        world
    }

    /// The world of a block whose members `block` gives and whose
    /// declarations its try tells as facts of its members as it runs
    /// (`member_facts.rs`): the elaborator's, whose block's question is
    /// `ElaborateBlock`.
    pub fn in_work(block: &'b Block) -> World<'b> {
        World::made(block, Role::Elaborates)
    }

    /// `in_work`, with `statings` saying what the block reads in a role.
    pub fn in_work_stating(
        block: &'b Block,
        statings: &'b (dyn Statings + Sync + luminus_rules::HoldsNoRegion),
    ) -> World<'b> {
        let mut world = World::made(block, Role::Elaborates);
        world.statings = Some(statings);
        world
    }

    /// The member the block in work reads in the role `stating` of
    /// `named`, under its instance: the one its block states, else the one
    /// its `Statings` say, kept with the mention written. None where
    /// neither gives one. O(1) expected, and a lookup of the names once
    /// for each role read.
    pub(crate) fn stated(
        &self,
        stating: luminus_terms::Stating,
        named: Option<Global>,
    ) -> Option<(Global, Instance)> {
        if let Some(found) = self
            .rules
            .as_ref()
            .ok()
            .and_then(|rules| rules.stated(stating, named))
        {
            return Some(found);
        }
        let statings = self.statings?;
        let key = (stating, named);
        if let Some(read) = self.stated_reads.get(&key) {
            return read.map(|(global, instance, _)| (global, instance));
        }
        let block = match named {
            Some(named) => Some((self.imported_block(named.source)?, named.member)),
            None => None,
        };
        let read = statings
            .stated(stating, block, &self.store.written)
            .and_then(|mention| {
                let Form::Mention(target, site) = self.store.written.form(mention) else {
                    return None;
                };
                let reader = crate::evaluate::Reader {
                    world: self,
                    region: (),
                    clock: Clock::FINISHED,
                    refinements: crate::values::Refinements::NONE,
                    context: Context::EMPTY,
                    depth: 0,
                    reading: crate::evaluate::Reading::Opened,
                };
                let (global, instance) =
                    reader.global(crate::values::Source::Written, Instance::OWN, target, site);
                Some((global, instance, mention))
            });
        self.stated_reads.fill(key, read);
        read.map(|(global, instance, _)| (global, instance))
    }

    /// The rules of computation in force on `head` that conversion reads:
    /// those the block states, else, for a member of another block, those
    /// its `Statings` say, kept with the mentions written. O(1) expected,
    /// and a lookup of the names and a reading of each lemma once for
    /// each head read.
    pub(crate) fn rules_on(&self, head: Global) -> &[crate::computation::Rule] {
        if let Ok(rules) = &self.rules {
            let on = rules.on(head);
            if !on.is_empty() {
                return on;
            }
        }
        let (Some(statings), Some(block)) = (self.statings, self.imported_block(head.source))
        else {
            return &[];
        };
        if let Some(read) = self.rules_read.get(&head) {
            return &self.rules_on.get(read).rules;
        }
        let reader = crate::evaluate::Reader {
            world: self,
            region: (),
            clock: Clock::FINISHED,
            refinements: crate::values::Refinements::NONE,
            context: Context::EMPTY,
            depth: 0,
            reading: crate::evaluate::Reading::Opened,
        };
        let (mut rules, mut mentions) = (Vec::new(), Vec::new());
        for mention in statings.rules_on((block, head.member), &self.store.written) {
            let Form::Mention(target, site) = self.store.written.form(mention) else {
                continue;
            };
            let (lemma, instance) =
                reader.global(crate::values::Source::Written, Instance::OWN, target, site);
            // The names give the rules conversion reads, each on `head`.
            if let Some((on, rule)) = reader.rule(lemma, instance)
                && on == head
            {
                rules.push(rule);
                mentions.push(mention);
            }
        }
        let read = self.rules_on.intern(RulesOn {
            rules: rules.into(),
            mentions: mentions.into(),
        });
        self.rules_read.fill(head, read);
        &self.rules_on.get(read).rules
    }

    /// The mention of each member the block in work read in a role its
    /// `Statings` said, in the order of the roles, then of the lemma of
    /// each rule of computation they said in force on a head it read, in
    /// the order of the heads: what the block frozen states it reads. Read once every rule has ended, when the set is
    /// whole: each role read is read by a question of the try, the same in
    /// every order.
    pub fn stated_mentions(&mut self) -> Vec<Term> {
        let mut read: Vec<(RoleRead, Term)> = self
            .stated_reads
            .entries_once_ended()
            .into_iter()
            .filter_map(|(role, found)| Some((role, found?.2)))
            .collect();
        let mut heads = self.rules_read.entries_once_ended();
        let contents = Contents::of(luminus_rules::Runs::stores(self));
        read.sort_by(|left, right| left.0.content_cmp(&right.0, &contents));
        heads.sort_by(|left, right| left.0.content_cmp(&right.0, &contents));
        let rules = heads
            .into_iter()
            .flat_map(|(_, read)| self.rules_on.get(read).mentions.iter().copied());
        read.into_iter()
            .map(|(_, mention)| mention)
            .chain(rules)
            .collect()
    }

    /// The world of a block, its try for `role`: what it reads as it is
    /// made (the rules of computation) is read as the block in work is.
    fn made(block: &'b Block, role: Role) -> World<'b> {
        let frozen = crate::sources::Frozen::of(block);
        let last_constructor = frozen
            .members()
            .filter_map(|former| frozen.constructors(former).last().copied())
            .max_by_key(|constructor| constructor.index())
            .and_then(|constructor| Some((constructor, frozen.written(constructor)?)));
        let elaborating = role == Role::Elaborates;
        let mut world = World {
            block: frozen,
            in_work: crate::sources::InWork { elaborating },
            grown: crate::sources::Grown { elaborating },
            last_constructor,
            role,
            declarations: Filled::new(),
            told_members: Interned::new(),
            store: Store::new(),
            contexts: Interned::new(),
            asked: Interned::new(),
            nodes: Interned::new(),
            compared: Interned::new(),
            unifies: Interned::new(),
            solutions: Interned::new(),
            binder_names: Interned::new(),
            heads: Interned::new(),
            bindings: Interned::new(),
            scopes: Interned::new(),
            typed: Interned::new(),
            logs: Interned::new(),
            counts: Interned::new(),
            events: Interned::new(),
            placements: Interned::new(),
            binders: Interned::new(),
            orders: Interned::new(),
            mentions: Interned::new(),
            stood: Interned::new(),
            declarings: Interned::new(),
            elaborations: Interned::new(),
            members_said: Interned::new(),
            reached: Interned::new(),
            held: Interned::new(),
            uses: Interned::new(),
            paths: Interned::new(),
            faults: Interned::new(),
            import_ways: Interned::new(),
            import_way_of: Filled::new(),
            told_sets: InternedSets::new(),
            member_sets: InternedSets::new(),
            level_atoms: InternedSets::new(),
            action_sets: InternedSets::new(),
            call_sets: InternedSets::new(),
            join_call_sets: InternedSets::new(),
            hold_sets: InternedSets::new(),
            statements: Interned::new(),
            tables: Interned::new(),
            prototypes: Interned::new(),
            layouts: crate::layout::Tables::new(),
            properties: crate::features::properties::Tables::new(),
            rules: Ok(Rules::default()),
            kept: Kept::new(),
            rows: crate::equality::Rows::default(),
            known_rows: crate::features::known::Rows::new(),
            kind_sites_made: Interned::new(),
            kind_sites: Filled::new(),
            statings: None,
            stated_reads: Filled::new(),
            rules_read: Filled::new(),
            rules_on: Interned::new(),
        };
        world.rules = Rules::read(&world);
        world
    }

    /// The fact of the block's levels, which its rules tell and its try
    /// reads whole: the block's question's.
    pub(crate) fn levels_fact(&self) -> luminus_rules::BlockFact<crate::table::LevelsTold> {
        use crate::features::block::{ElaborateBlock, levels_told};
        match self.elaborating() {
            true => levels_told(ElaborateBlock),
            false => levels_told(self.admitting()),
        }
    }

    /// Whether `clock` reads the declarations of a `type` of the block in
    /// work that lacks constructors: what a check owes of a class there
    /// is judged where the block is whole, at its end, which asks the
    /// declaration again (`features/block.rs`, `Ends`). The class of a
    /// `type` read before its last constructor is the least its fields
    /// allow so far (`properties/mod.rs`, `Shape::Ahead`), which is no
    /// verdict. Only the declaration of a former or a constructor stands
    /// at such a clock: a block lays its `type`s before its definitions.
    pub(crate) fn declaring(&self, clock: Clock) -> bool {
        self.last_constructor
            .is_some_and(|(constructor, written)| !clock.declares(constructor, written))
    }

    /// The clock a check of a class asked at `clock` is judged at, where
    /// it is judged there: none where `clock` reads the declarations of a
    /// `type` that lacks constructors, where the check is owed to the
    /// block's end, which asks the declaration again where the block is
    /// whole (`World::declaring`).
    pub(crate) fn judged_at(&self, clock: Clock) -> Option<Clock> {
        (!self.declaring(clock)).then_some(clock)
    }

    /// Whether the block's question is the elaborator's.
    pub(crate) fn elaborating(&self) -> bool {
        self.role == Role::Elaborates
    }

    /// The store of terms that grows, where the terms that may mention a
    /// hole are written (`Source::Written`).
    pub fn growing(&self) -> &luminus_terms::GrowingTerms<luminus_rules::Hole> {
        &self.store.written
    }

    /// How many variables `context` binds.
    pub fn depth_of(&self, context: Context) -> u32 {
        self.depth(context)
    }

    /// The question of the block in work.
    pub(crate) fn admitting(&self) -> crate::features::block::AdmitBlock {
        crate::features::block::AdmitBlock {
            proposes: self.role == Role::Proposes,
        }
    }

    pub(crate) fn context(&self, context: Context) -> Option<&ContextNode> {
        context.0.map(|id| self.contexts.get(id))
    }

    /// The context with one more variable, of `type_`, whose value is
    /// `value` where a binding gives one and the variable itself
    /// otherwise, which is no variable of the program and holds nothing.
    pub fn bind(&self, context: Context, type_: Value, value: Option<Value>) -> Context {
        self.bind_variable(context, (type_, value), Variable::CLOSED)
    }

    /// The context with one more variable, of `type_`, which no binding
    /// gives a value: where a hole is made under a binder.
    pub fn bound(&self, context: Context, type_: Value) -> Context {
        self.bind(context, type_, None)
    }

    /// The context with one more variable, as `bind`, which is to the
    /// analyses what `variable` says.
    pub(crate) fn bind_variable(
        &self,
        context: Context,
        (type_, value): (Value, Option<Value>),
        variable: Variable,
    ) -> Context {
        let depth = self.depth(context);
        let value = value.unwrap_or_else(|| self.store.variable(depth));
        let environment = self.store.push(self.environment(context), value);
        Context(Some(self.contexts.intern(ContextNode {
            type_,
            parent: context,
            environment,
            refinements: self.refinements(context),
            variable,
            mark: None,
            undecided: self.undecided(context),
        })))
    }

    /// The context inside a branch of a `match` on a subject the checker
    /// does not compute (`features/constants.rs`), the `match` at the
    /// node `at` of the source.
    pub(crate) fn branching(
        &self,
        context: Context,
        at: Option<luminus_terms::SourcePlace>,
    ) -> Context {
        let depth = self.depth(context);
        match self.context(context) {
            Some(node) => Context(Some(self.contexts.intern(ContextNode {
                undecided: Some((depth, at)),
                ..*node
            }))),
            None => context,
        }
    }

    /// How many variables were bound where the innermost branch around a
    /// context on a subject the checker does not compute starts, and the
    /// node of its `match`.
    pub(crate) fn undecided(
        &self,
        context: Context,
    ) -> Option<(u32, Option<luminus_terms::SourcePlace>)> {
        self.context(context).and_then(|node| node.undecided)
    }

    /// The node of the variable of `level` in `context`.
    pub(crate) fn variable_node(&self, context: Context, level: u32) -> Option<&ContextNode> {
        let index = self.depth(context).checked_sub(level + 1)?;
        let mut at = context;
        for _ in 0..index {
            at = self.context(at)?.parent;
        }
        self.context(at)
    }

    /// The context whose last variable's binder is written with `mark`.
    pub(crate) fn with_mark(
        &self,
        context: Context,
        mark: Option<luminus_terms::Class>,
    ) -> Context {
        match (self.context(context), mark) {
            (Some(node), Some(_)) => {
                Context(Some(self.contexts.intern(ContextNode { mark, ..*node })))
            }
            _ => context,
        }
    }

    /// The mark written on the binder of the variable `index`, counted
    /// from the innermost.
    pub(crate) fn mark_of(&self, context: Context, index: u32) -> Option<luminus_terms::Class> {
        let mut at = context;
        for _ in 0..index {
            at = self.context(at)?.parent;
        }
        self.context(at).and_then(|node| node.mark)
    }

    /// The context with `refinements` in force in place of its own. A
    /// context of no variable has nothing to refine.
    pub fn refine(&self, context: Context, refinements: Refinements) -> Context {
        match self.context(context) {
            Some(node) => Context(Some(self.contexts.intern(ContextNode {
                refinements,
                ..*node
            }))),
            None => context,
        }
    }

    /// What the branches around a context learned of its variables.
    pub fn refinements(&self, context: Context) -> Refinements {
        self.context(context)
            .map_or(Refinements::NONE, |node| node.refinements)
    }

    pub fn depth(&self, context: Context) -> u32 {
        self.store.length(self.environment(context))
    }

    pub fn environment(&self, context: Context) -> Environment {
        self.context(context)
            .map_or(Environment::EMPTY, |node| node.environment)
    }

    /// What the variable `index`, counted from the innermost, is to the
    /// analyses.
    pub(crate) fn variable(&self, context: Context, index: u32) -> Variable {
        let mut at = context;
        for _ in 0..index {
            match self.context(at) {
                Some(node) => at = node.parent,
                None => return Variable::CLOSED,
            }
        }
        self.context(at)
            .map_or(Variable::CLOSED, |node| node.variable)
    }

    /// The types of the variables of `context`, the outermost first: each
    /// under the variables before it. O(its depth).
    pub fn types_of(&self, context: Context) -> Vec<Value> {
        let mut types = Vec::with_capacity(self.depth(context) as usize);
        let mut at = context;
        while let Some(node) = self.context(at) {
            types.push(node.type_);
            at = node.parent;
        }
        types.reverse();
        types
    }

    /// The type of the variable `index`, counted from the innermost.
    pub fn type_of(&self, context: Context, index: u32) -> Option<Value> {
        let mut at = context;
        for _ in 0..index {
            at = self.context(at)?.parent;
        }
        self.context(at).map(|node| node.type_)
    }

    pub(crate) fn typed(&self, node: TypedNode) -> Typed {
        Typed(self.typed.intern(node))
    }

    pub(crate) fn answer(&self, typed: Typed) -> TypedNode {
        *self.typed.get(typed.0)
    }

    /// The type an answer of typing found.
    pub fn type_found(&self, typed: Typed) -> Value {
        self.answer(typed).type_
    }

    /// A refusal for a fault of `term`.
    pub fn fault(&self, at: Asked, wrong: Wrong) -> Refusal {
        match wrong {
            // An answer the rule's computation read was refused: the rule
            // is refused with it.
            Wrong::Refused(refusal) => refusal,
            wrong => self.refusal(self.fault_at(&at, wrong)),
        }
    }

    /// The refusal that carries `fault`.
    pub(crate) fn refusal(&self, fault: Fault) -> Refusal {
        luminus_rules::refusal(self.faults.intern(fault))
    }

    /// The fault `wrong` at the term `at` asks of: at the node of the
    /// source that term stands for, where it stands for one, the innermost
    /// node whose check met the fault.
    pub(crate) fn fault_at(&self, at: &Asked, wrong: Wrong) -> Fault {
        let place = match self.node_asked(*at) {
            Some(node) => FaultAt::Node(node),
            None => FaultAt::Term(at.source, at.term),
        };
        Fault {
            member: Some(at.member),
            at: Some(place),
            wrong,
        }
    }

    /// A refusal for a fault of the member whose question needed a fact.
    pub(crate) fn blamed(&self, at: crate::table::Blame, wrong: Wrong) -> Refusal {
        self.member_fault(at.member, wrong)
    }

    /// `asked`, of a term that stands for the node `node` of the source.
    pub fn standing_for(&self, asked: Asked, node: luminus_terms::SourcePlace) -> Asked {
        Asked {
            node: Some(self.nodes.intern(node)),
            ..asked
        }
    }

    /// The node of the source `asked` stands for, where it stands for one.
    pub(crate) fn node_asked(&self, asked: Asked) -> Option<luminus_terms::SourcePlace> {
        asked.node.map(|node| *self.nodes.get(node))
    }

    /// The node of the source the question `typed` answers stands for,
    /// where it stands for one.
    pub(crate) fn typed_node(&self, typed: Typed) -> Option<luminus_terms::SourcePlace> {
        self.answer(typed).node.map(|node| *self.nodes.get(node))
    }

    pub fn member_fault(&self, member: Member, wrong: Wrong) -> Refusal {
        self.block_fault(Some(member), wrong)
    }

    /// A refusal for a fault of a member, or of the whole block.
    pub fn block_fault(&self, member: Option<Member>, wrong: Wrong) -> Refusal {
        self.refusal(Fault {
            member,
            at: None,
            wrong,
        })
    }

    /// A refusal for a fault of `member` at the node `place` of the
    /// source.
    pub fn node_fault(
        &self,
        member: Member,
        place: luminus_terms::SourcePlace,
        wrong: Wrong,
    ) -> Refusal {
        self.refusal(Fault {
            member: Some(member),
            at: Some(FaultAt::Node(place)),
            wrong,
        })
    }

    /// `refusal`, a fault of `member`'s work, said of `member`: the member
    /// of a fault met in a member's work is where it was met, whatever the
    /// rule that met it wrote. A refusal of the engine's stays as it is.
    pub fn of_member(&self, refusal: Refusal, member: Member) -> Refusal {
        match self.fault_of(refusal) {
            Some(fault) if fault.member != Some(member) => self.refusal(Fault {
                member: Some(member),
                ..fault
            }),
            _ => refusal,
        }
    }

    /// A fault of `member` placed at the token `place` of the source.
    pub fn token_fault(&self, member: Member, place: TokenPlace, wrong: Wrong) -> Refusal {
        self.refusal(Fault {
            member: Some(member),
            at: Some(FaultAt::Token(place)),
            wrong,
        })
    }

    /// `refusal`, placed at the node `place` where it was placed at no
    /// node: the innermost node a fault is met under is where it is
    /// said. A refusal of the engine's stays as it is.
    pub fn placed_at_node(&self, refusal: Refusal, place: luminus_terms::SourcePlace) -> Refusal {
        match self.fault_of(refusal) {
            Some(fault) if fault.node().is_none() && fault.token().is_none() => {
                self.refusal(Fault {
                    at: Some(FaultAt::Node(place)),
                    ..fault
                })
            }
            _ => refusal,
        }
    }

    /// The fault `wrong` at `site`, in the member `asked` reads.
    pub(crate) fn site_fault(&self, asked: Asked, site: Site, wrong: Wrong) -> Refusal {
        match site {
            Site::Term(term) => self.fault(Asked { term, ..asked }, wrong),
            Site::Node(place) => self.node_fault(asked.member, place, wrong),
        }
    }

    /// The fault a refusal carries.
    pub fn fault_of(&self, refusal: Refusal) -> Option<Fault> {
        refusal
            .data::<Handle<Fault>>()
            .map(|fault| *self.faults.get(fault))
    }

    pub(crate) fn tag(&self, source: crate::values::Source, term: Term) -> luminus_terms::Tag {
        self.source(source).tag(term)
    }
}

/// Where a use is written: a term a rule read, or the node of the source
/// a hole the core wrote stands for. The count of such a hole places each
/// site of the term written there at its node
/// (`features/uses.rs`, `placed_uses`), so a fault the count finds later,
/// around it, names the node of the use.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Site {
    Term(Term),
    Node(luminus_terms::SourcePlace),
}

impl Site {
    /// The site placed at `place`, where it is not placed yet.
    pub(crate) fn placed(self, place: luminus_terms::SourcePlace) -> Site {
        match self {
            Site::Term(_) => Site::Node(place),
            Site::Node(_) => self,
        }
    }
}

/// The variables in scope: the type of each, by level, the environment
/// that gives each its value, and what the branches around learned of
/// them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Context(pub(crate) Option<Handle<ContextNode>>);

impl Context {
    pub const EMPTY: Context = Context(None);
}

/// What a variable is to the analyses: what a mention of it holds that
/// may not end (`features/termination/held.rs`), the least reason its value holds to
/// be an action (`features/actions.rs`), and how it is bound (`Bound`).
/// It is said once, where the variable is bound.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Variable {
    pub(crate) held: Held,
    pub(crate) acts: Option<Reason>,
    pub(crate) bound: Bound,
}

/// How a variable is bound (`language/values.md`, What is closed, and
/// Constants and keys): rule 6 reads which are variables of the program
/// (`features/actions.rs`), and what the checker computes reads which are
/// constants (`features/constants.rs`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default, ContentOrder)]
pub enum Bound {
    /// A variable of the program: a parameter, or a name a binding or a
    /// pattern binds whose value mentions one or is a new value.
    Program,
    /// Chosen where a definition is compiled: a key, a binder chosen at
    /// compile time or of a function the checker runs, a constant.
    Constant,
    /// Neither: a binder held `ghost` or that its function's type calls
    /// through, a binder in a type, a name bound to a closed value.
    #[default]
    Closed,
}

impl Variable {
    /// A variable that holds nothing and is closed.
    pub(crate) const CLOSED: Variable = Variable {
        held: Held(None),
        acts: None,
        bound: Bound::Closed,
    };

    /// A constant that holds nothing.
    pub(crate) const CONSTANT: Variable = Variable {
        held: Held(None),
        acts: None,
        bound: Bound::Constant,
    };

    /// A variable of the program that holds nothing.
    pub(crate) const PROGRAM: Variable = Variable {
        held: Held(None),
        acts: None,
        bound: Bound::Program,
    };

    /// What a field taken out of a value of this variable is.
    pub(crate) fn field(self, world: &World<'_>, field: u32) -> Variable {
        Variable {
            held: world.field_held(self.held, field, None).0,
            ..self
        }
    }
}

#[derive(Clone, Copy, Debug, luminus_rules::Identity, ContentOrder)]
pub struct ContextNode {
    pub(crate) type_: Value,
    pub(crate) parent: Context,
    pub(crate) environment: Environment,
    /// What the branches around it learned of the variables, all of
    /// them: the innermost node holds the whole list.
    pub(crate) refinements: Refinements,
    /// What the variable is to the analyses.
    pub(crate) variable: Variable,
    /// The mark written on its binder.
    pub(crate) mark: Option<luminus_terms::Class>,
    /// Where the innermost branch around it on a subject the checker
    /// does not compute starts, by the variables bound there, and the
    /// node of the source of its `match`, where a constant written on
    /// that path is refused (`features/constants.rs`).
    pub(crate) undecided: Option<(u32, Option<luminus_terms::SourcePlace>)>,
}

/// Where in the block a term is read: the members it sees declared and
/// the position of the clock (`language/syntax.md`, Termination), which
/// says which definitions of the block unfold.
///
/// A member's work reads the block at its own clock: its declared type
/// where the members before it are declared, its body where it is
/// defined, and a value whose type is found from it where it is defined
/// with its own member not declared. None sees the member's own facts
/// before they are told: the clock of a declared type, or of a value read
/// for its type, does not declare its member, and no body unfolds a
/// definition of its own cycle. Only the block's end reads the
/// block whole (`Ends`), once every member's facts are told; and the
/// classes the kind of a function type reads, which wait on its own block
/// (`Clock::kind_found`).
///
/// Which members of the block are actions the reader sees on every clock
/// of a block handed in, which states them. In the elaborator's try they
/// are found only once every member's attempt has ended, from what those
/// attempts told (`features/actions.rs`): an attempt reads at a clock
/// before them (`Clock::before_actions`), where each member of the block
/// reads as no action.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, ContentOrder)]
pub struct Clock {
    declared: u32,
    position: u32,
    actions: bool,
}

impl Clock {
    /// The clock of `member`'s declared type, written at `written`: the
    /// members before it are declared.
    pub(crate) fn of_type(member: Member, written: luminus_terms::Written) -> Clock {
        Clock {
            declared: member.index() as u32,
            position: written.declared,
            actions: true,
        }
    }

    /// The clock of a body written at `written`: every member is
    /// declared.
    pub(crate) fn of_body(written: luminus_terms::Written) -> Clock {
        Clock {
            declared: u32::MAX,
            position: written.defined,
            actions: true,
        }
    }

    /// The clock of a value written at `written`, the value of `member`,
    /// read to find its type where none is written: where it is defined,
    /// with the members before it declared and not `member` itself, whose
    /// signature is what the read finds.
    pub(crate) fn of_found(member: Member, written: luminus_terms::Written) -> Clock {
        Clock {
            declared: member.index() as u32,
            position: written.defined,
            actions: true,
        }
    }

    /// The clock of the words of a fault, which read every declaration
    /// with no wait and unfold nothing of the block.
    pub(crate) const WORDS: Clock = Clock {
        declared: u32::MAX,
        position: 0,
        actions: true,
    };

    /// The clock where the block is whole: every `type` has its
    /// constructors and every definition its body. Only the block's end
    /// holds it.
    pub(crate) fn whole(_: crate::features::block::Ends) -> Clock {
        Clock {
            declared: u32::MAX,
            position: u32::MAX,
            actions: true,
        }
    }

    /// The clock the classes a kind that waits on a hole reads are read
    /// at (`kind_read`), where the block is whole. A field of a constructor of a `type` may read the class
    /// of its own `type` there, which reads the constructor's own
    /// declaration: whether such a kind is found where the block is whole
    /// or otherwise is open (`scratchpad/kernel-on-machine/design.md`, A
    /// signature waits on itself through the kind of a function type).
    /// A kind is asked inside a member's attempt as well as at the end,
    /// and is one answer wherever it is asked, so it sees none of the
    /// block's actions, which are found once every attempt has ended.
    pub(crate) const fn kind_found() -> Clock {
        Clock {
            declared: u32::MAX,
            position: u32::MAX,
            actions: false,
        }
    }

    /// Whether a member written at `written`, the member `member`, is
    /// declared on the clock.
    pub(crate) fn declares(self, member: Member, written: luminus_terms::Written) -> bool {
        (member.index() as u32) < self.declared && written.declared <= self.position
    }

    /// Whether a `type` defined at `defined` has its constructors on the
    /// clock.
    pub(crate) fn defines(self, defined: u32) -> bool {
        defined <= self.position
    }

    /// Whether a cycle closed at `closed` is whole on the clock.
    pub(crate) fn closes(self, closed: u32) -> bool {
        closed < self.position
    }

    /// The clock of a member's attempt in the elaborator's try, where
    /// which members of the block are actions is not found yet.
    pub(crate) fn before_actions(self) -> Clock {
        Clock {
            actions: false,
            ..self
        }
    }

    /// Whether the reader sees which members of the block are actions.
    pub(crate) fn sees_actions(self) -> bool {
        self.actions
    }

    /// This clock, seeing the block's actions where `other` does.
    pub(crate) fn seeing_actions_as(self, other: Clock) -> Clock {
        Clock {
            actions: other.actions,
            ..self
        }
    }
}

impl Asked {
    pub fn term(&self) -> Term {
        self.term
    }
    pub fn source(&self) -> crate::values::Source {
        self.source
    }
    pub fn context(&self) -> Context {
        self.context
    }
    /// The type asked, where the term is checked.
    pub fn expected(&self) -> Option<Value> {
        self.expected
    }
    pub fn member(&self) -> Member {
        self.member
    }
    /// The same question of `term`, in `source`: a term that stands where
    /// this one does, so it is the member's whole body where this one is.
    pub fn of_term(self, term: Term, source: crate::values::Source) -> Asked {
        let whole = match (self.whole, self.whole_is()) {
            (Some(whole), Some(_)) => Some(Whole {
                source,
                term,
                ..whole
            }),
            (whole, _) => whole,
        };
        Asked {
            term,
            source,
            whole,
            ..self
        }
    }

    /// What the term asked is, where it is its member's whole term.
    pub(crate) fn whole_is(&self) -> Option<WholeIs> {
        self.whole
            .filter(|whole| (whole.source, whole.term) == (self.source, self.term))
            .map(|whole| whole.is)
    }

    /// Whether the term asked is its member's whole body.
    pub(crate) fn is_whole_body(&self) -> bool {
        self.whole_is() == Some(WholeIs::Body)
    }
    /// The same question, read in `context`, a context `self`'s extends by
    /// variables after it: where a term of that context is mentioned under
    /// binders it does not see, so its question is its own context's, and
    /// the answer holds in the context that extends it.
    pub fn within(self, context: Context) -> Asked {
        Asked { context, ..self }
    }
    /// The same question, checked against `expected` or inferred.
    pub fn expecting(self, expected: Option<Value>) -> Asked {
        Asked { expected, ..self }
    }
    /// The same question, of a term that is its member's whole body.
    pub fn whole_body(self) -> Asked {
        self.whole_as(WholeIs::Body)
    }
    /// The same question, of a term that is its member's whole term, which
    /// is `is`.
    pub(crate) fn whole_as(self, is: WholeIs) -> Asked {
        Asked {
            whole: Some(Whole {
                source: self.source,
                term: self.term,
                is,
            }),
            ..self
        }
    }
}

impl Clock {
    /// The clock of what reads nothing of the block in work.
    pub const FINISHED: Clock = Clock {
        declared: 0,
        position: 0,
        actions: true,
    };
}

/// Where a term stands: where its code runs, where it is tracked (the
/// body of a tracked function, whose binders are held as the fields of
/// a value held `tracked`), or where nothing is counted. It is no part of
/// a question of typing: its count is asked at it (`questions.rs`,
/// `Count`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Standing {
    Runs,
    Tracked,
    Erased,
}

/// A question about a term of the block in work.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub struct Asked {
    pub(crate) term: Term,
    /// The terms `term` is read in: a part has its whole's.
    pub(crate) source: crate::values::Source,
    pub(crate) context: Context,
    /// The type a term is checked against; none where it is inferred.
    pub(crate) expected: Option<Value>,
    /// The member whose terms it reads, which a fault names.
    pub(crate) member: Member,
    pub(crate) clock: Clock,
    /// The member's whole term, where the question is asked inside it, and
    /// what it is: a property of where it is asked, which the rule of the
    /// member gives and every part keeps, so no rule reads the member's own
    /// declaration for it.
    pub(crate) whole: Option<Whole>,
    /// The node of the source the term asked stands for, where whoever
    /// wrote the term wrote it for one (`luminus_elaboration`): a part
    /// keeps its whole's. A pair its comparison leaves to unify is said
    /// there, as the comparison's own fault is (`features/conversion.rs`).
    /// Interned in the world, so a run's state holds the question
    /// (`waiting.rs`, `Computing`).
    pub(crate) node: Option<Handle<luminus_terms::SourcePlace>>,
}

/// A member's whole term, as the rule of the member asks it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Whole {
    pub(crate) source: crate::values::Source,
    pub(crate) term: Term,
    pub(crate) is: WholeIs,
}

/// What a member's whole term is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum WholeIs {
    /// Its body.
    Body,
    /// The declared type of a constructor, whose former has `parameters`.
    ConstructorType { parameters: u32 },
}

/// What a term was found to be.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct Typed(pub(crate) Handle<TypedNode>);

/// The type, the share of each analysis of a typing, and what the count
/// of uses replays (`features/answers.rs`).
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub struct TypedNode {
    pub(crate) type_: Value,
    /// The variables it mentions outside a type (`features/uses.rs`).
    pub(crate) mentions: crate::features::uses::Mentions,
    /// What its rule placed and told, which its count replays.
    pub(crate) log: crate::features::answers::Log,
    /// What it reaches of the cycles of calls around it, and what its
    /// value holds that may not end (`features/termination/`).
    pub(crate) ends: Ends,
    /// What it runs that rule 6 reads (`features/actions.rs`).
    pub(crate) acting: Acting,
    /// The node of the source its question stands for, where it stands
    /// for one (`Asked::node`): what a rule meets of a part, as a binder
    /// the part binds, is said there.
    pub(crate) node: Option<Handle<luminus_terms::SourcePlace>>,
}

/// What is wrong with the entries of a call or a constructor, read
/// against the binders of the callee's type (`language/syntax.md`,
/// Application).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EntriesWrong {
    /// More entries by place than there are written binders for them, or
    /// a written binder that runs left out (LUS2008).
    Count,
    /// An entry by name that names no binder (LUS2009).
    NoBinderOfThatName,
    /// An entry for a binder an entry before already filled (LUS2055).
    GivenTwice,
    /// An entry that stands before one for a binder declared earlier
    /// (LUS2058).
    OutOfOrder,
    /// An entry with no name where the callee runs (LUS2059).
    WithoutName,
    /// A callee whose type is no function type (LUS2010).
    NotAFunction,
}

/// Why a block is refused.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub enum Wrong {
    /// A former whose type is not its parameters, then binders, then a
    /// sort (`language/syntax.md`, Inductive types).
    FormerType,
    /// A constructor whose type does not start with the parameters of its
    /// former, of the same types, or whose result is not its former at
    /// those parameters and at an index for each other binder
    /// (`language/syntax.md`, Inductive types).
    ConstructorResult,
    /// An attribute of a declaration where its entry does not let it
    /// stand (`language/syntax.md`, Attributes; LUS1015).
    Attribute,
    /// A name of an attribute that is no attribute (`language/syntax.md`,
    /// Attributes; LUS1014).
    UnknownAttribute,
    /// A term no typed term reduces to: a variable with no binder, a call
    /// of what is no function.
    Malformed,
    /// A mention of a member not declared where it is read.
    Undeclared,
    /// A name or a constructor of a `type` of another module, which that
    /// module does not export (`language/syntax.md`, Modules and
    /// visibility; LUS1005).
    NotExported,
    /// A field written that the value it is written after has not, a
    /// record or a module (`language/memory.md`, Records;
    /// `language/syntax.md`, Modules and visibility; LUS2011).
    NoSuchField,
    /// A name no scope binds (`language/syntax.md`, Modules and
    /// visibility; LUS1004).
    Unbound,
    /// A forward declaration with no definition in its file
    /// (`language/syntax.md`, Definitions; LUS1006).
    DeclarationWithoutDefinition,
    /// A name the file or a pattern on a module binds again
    /// (`language/syntax.md`, Definitions; LUS1007).
    DefinedTwice,
    /// A module, a root or a folder where a value is asked: a module has
    /// no type (`language/syntax.md`, Modules and visibility; LUS1010).
    ModuleWhereValueIsAsked,
    /// A pattern at the top level that is no pattern on a module
    /// (`language/syntax.md`, Modules and visibility; LUS0005).
    StatementNotAllowedHere,
    /// A term of one type where another is asked: the type found, where
    /// the term has one, and the type asked.
    Mismatch {
        found: Option<Value>,
        expected: Value,
    },
    /// Two values a term asks to be one, which the engine took apart at
    /// their heads with no comparison run: two constructors, two numbers,
    /// two formers. What the language's equation would refuse as a
    /// mismatch, said with no values (`luminus_rules::Met::Unequal`).
    ValuesApart,
    /// What stands where a type is asked is no type.
    NotAType,
    /// A cut of an access whose content is no constructor of `Content`,
    /// below part 1 at a token with no part, or whose pieces or shell are
    /// stated otherwise than the cut gives them (`features/memory/cut.rs`).
    Cut,
    /// A mend whose pieces are not those the cut of its content gives, or
    /// that changes the content below part 1 (`features/memory/cut.rs`).
    Mend,
    /// A form the checker has no rule for yet.
    Unread(luminus_terms::Tag),
    /// A form of the source the elaborator has no rule for yet, by the
    /// name of its node.
    Unwritten(&'static str),
    /// The sides of an or-pattern, or the paths a row is reached on, bind
    /// other names (LUS2056).
    NamesDisagree,
    /// A premise of an instance the table gives whose goal is one before
    /// it on the path of premises: the chain of instances does not end
    /// (`language/tokens.md`, The table of instances; LUS2001).
    GoalRepeated,
    /// The entries of a call or a constructor, read against the binders
    /// of the callee's type (`language/syntax.md`, Application).
    Entries(EntriesWrong),
    /// A `_` where a value of the program is asked: a hole stands only
    /// where nothing runs (`language/syntax.md`, Holes; LUS2021).
    HoleWhereItRuns,
    /// A tuple where a type is written: a tuple is a value, of a tuple
    /// type (`language/syntax.md`, Tuple types; LUS2036).
    TupleWhereATypeGoes,
    /// A rule of a feature the checker does not have yet, met inside a
    /// form it reads.
    Missing(Missing),
    /// A `match` on a value whose type has no constructors to look at.
    NotInductive,
    /// A constructor that fits the type of a scrutinee has no branch.
    MissingBranch,
    /// A branch binds other names than its constructor's fields and the
    /// equations its unification left, or states a hypothesis that is not
    /// one of them; or the proof a `match` on a class of a quotient gives
    /// is not of what it owes.
    Hypothesis,
    /// A statement that takes a value apart names a constructor no value
    /// of its type is of (`language/syntax.md`, Patterns in a binding).
    NeverFits,
    /// The name of a join point stands where it is not called
    /// (`language/values.md`, `loop`).
    JoinPoint,
    /// A slot of the table of instances that an instance that failed is
    /// at, by the keys of its trait and its former (`luminus_names::Slot`):
    /// what reads the slot rests on that failure, assumed, and says
    /// nothing of its own (`language/tokens.md`, The table of instances).
    RestsOnInstance(
        (usize, luminus_terms::Member),
        (usize, luminus_terms::Member),
    ),
    /// A computation went past its budget.
    Bound,
    /// A computation waited for an answer, and the question was refused:
    /// its rule refuses so (`waiting.rs`). No verdict holds it.
    Refused(luminus_rules::Refusal),
    /// A number written at a type that holds no number: no type of
    /// numbers, an integer type whose sign or width is not closed, or a
    /// number below zero at the `Natural` (`language/values.md`,
    /// Literals).
    NoNumber,
    /// A number outside the range of the integer type it is written at.
    DoesNotFit,
    /// A number not above zero written where a `Part` is expected
    /// (`language/values.md`, Parts and rationals).
    PartNotAboveZero,
    /// A mention the block states as a rule of computation that is no
    /// rule conversion reads: of a member of the block itself, or whose
    /// type is no function to `Computes` of a call on patterns, or that
    /// has a condition (`language/theory.md`, Rules of computation).
    NoRule,
    /// A member stated a name the rules know that has not the shape its
    /// rules read (`features/known.rs`).
    KnownShape(luminus_terms::KnownKind),
    /// A member stated to give a proof whose type is no proposition
    /// (`luminus_terms`, `Stated::gives_proof`).
    ProofNotShown,
    /// The levels go up a level around a cycle (`language/theory.md`,
    /// Universes; LUS2006): a fact a rule needs, or one the block states,
    /// that the ranks the block states break. The site is where the level
    /// the fact rises to stands in the block, where it has one.
    Level(Option<luminus_terms::Site>),
    /// A mark a binder writes on a type that cannot have it, or a `type`
    /// that states `free` with a field used once (LUS2018,
    /// `language/theory.md`, Where marks are written).
    MarkDoesNotFit,
    /// A binder of a function whose mark holds a value of its type
    /// otherwise than the mark its type asks (`language/theory.md`, The
    /// class).
    MarksDiffer,
    /// A function type that writes no kind, compared inside a member as
    /// of a kind its block, found whole, does not give it
    /// (`language/theory.md`, Three kinds of function).
    KindDiffers,
    /// A declared type or former whose type ends in a bare `Type`, which
    /// states no class (`language/theory.md`, The class).
    BareType,
    /// A declared value or a definition of a type used once, which
    /// nothing gives, or a declared value in the program that is no
    /// address (`language/syntax.md`, Declared values).
    NothingGives,
    /// A function that runs, declared to take or give the token of an
    /// invariant open: only tracked functions pass one on
    /// (`language/concurrency.md`, Invariants; LUS4024).
    OpenedPassed,
    /// A field of a constructor of a `proposition type` that is no
    /// proposition, no value the indices of its result fix and of no
    /// parameter whose `Objective` another parameter is (LUS2047,
    /// `language/theory.md`, rule 4 of Rules).
    NotHeldByProof,
    /// Data read out of a proof: a `match` on a proof whose type is no
    /// proposition, where the proposition is not one that gives what it
    /// holds, or a field of a proof that is no proposition (LUS2045,
    /// `language/theory.md`, rule 4 of Rules).
    DataOutOfProof,
    /// A type given for a marked sort whose class the sort does not
    /// select (LUS2019, `language/theory.md`, The class).
    NotOfSort,
    /// A `type` being declared that stands in a field where it may not:
    /// the field, by its place among the constructor's fields, or none
    /// where it stands in an index of the result (LUS5004,
    /// `language/syntax.md`, Inductive types, Positivity).
    NotPositive { field: Option<u32> },
    /// A mention of a member of its own cycle that is no call: its name
    /// is no value there (`language/syntax.md`, Termination; LUS5001).
    NotACall,
    /// A call of a member of its own cycle that is not smaller by the
    /// lists the block states, or that it goes down by none; a mention of
    /// a member whose cycle closes after its own, or that states no
    /// termination; a call of a join point inside its function that is
    /// not smaller by its order, or of a label inside its body
    /// (`language/syntax.md`, Termination; `language/values.md`, How it
    /// ends; LUS5005).
    NotSmaller,
    /// A definition whose body is written after the position its cycle
    /// is stated to close at, or that states no termination.
    Position,
    /// What may not end, an `unbounded` loop or a mention of a definition
    /// that may not end, stands where code has to end: in a type, an
    /// erased position, or a function that is erased or tracked; or a
    /// definition stated to end holds one (`language/syntax.md`,
    /// Termination, May not end; LUS5003).
    MayNotEnd,
    /// A member stated no action where a reason shows it is one
    /// (`language/theory.md`, rule 6 of Rules).
    ActionNotStated,
    /// A member stated an action at a rank where no reason of its own,
    /// and no mention of an action of its block at a lower rank, shows
    /// it.
    ActionNotWitnessed,
    /// A call that is no term where nothing runs: in a type, an erased
    /// position, an erased function or the value of a top-level
    /// definition; or a call of an action in a tracked function
    /// (LUS4021, rule 6 of Rules).
    NoTermWhereNothingRuns,
    /// A binder its function's type calls through, or a key, given what
    /// may not stand in a type: an action, or a function value that is
    /// not known (LUS4021, rule 6 of Rules).
    CalledThroughNotKnown,
    /// A call that is no term inside an expression, not bound in front
    /// of its statement (`language/syntax.md`, Blocks).
    NewValueInside,
    /// The `field` of a call of `outer` that is no address of a field of
    /// a record (`language/memory.md`, The record of a field; LUS2011).
    NotAFieldAddress,
    /// A default on a binder that runs, or a default given for a token
    /// (`language/syntax.md`, Defaults; LUS2022).
    DefaultWhereItRuns,
    /// What is chosen at compile time where no definition is compiled
    /// (`features/constants.rs`; LUS2018): a key on a binder of a tuple
    /// type; a key, or a binder of a sort or a family of types of a
    /// function that runs, on a function that is not the whole value of
    /// a definition; a binder of a function written a key where its type
    /// has none, or the other way; or a key whose type names a binder
    /// before it that runs.
    KeyOutOfPlace,
    /// A constant written on a path the checker does not decide: a key
    /// of a join point that calls itself, an argument of a key of a join
    /// point given inside a branch on a subject the checker does not
    /// compute, or a part the checker computes that stops at such a
    /// branch (`features/constants.rs`; LUS2034).
    UndecidedPath,
    /// A part the checker computes that mentions a variable of the
    /// program (`features/constants.rs`; LUS2030).
    NotClosed,
    /// A part the checker computes whose normal form is no value form:
    /// it stops at a variable of the program, or at a call that does not
    /// reduce (`features/constants.rs`; LUS2029).
    Stuck,
    /// A part the checker computes whose value holds an address of the
    /// checker's memory (`features/constants.rs`; LUS2035).
    CheckerMemoryEscapes,
    /// A binder or a result in the program of a type that holds a
    /// function type with something chosen at compile time
    /// (`features/properties/chooses.rs`; LUS2018).
    ChosenInProgram,
    /// An instance binder of a definition of a cycle whose argument at a
    /// call of the cycle grows from a binder it reaches again
    /// (`features/termination/instances.rs`; LUS6004).
    InstanceGrows,
    /// A binder in the program whose type has no layout once the
    /// instance binders are known (`features/copies.rs`; LUS6002).
    NoLayout,
    /// An array by value as a binder or the result of a declared function
    /// that crosses to C (`features/copies.rs`; LUS6010).
    ArrayCrosses,
    /// A binder after `...` of a declared function of a type C promotes
    /// there (`features/copies.rs`; LUS6013).
    Promoted,
    /// A copy that erases a binder its body reads: hands to a declared
    /// function at a binder in the program, or matches on with more than
    /// one branch (`features/copies.rs`; LUS6008).
    ErasesRead,
    /// Several facts that do not convert answer a fact left out
    /// (LUS4020, `language/tokens.md`, Facts): the call names the one it
    /// means.
    SeveralAnswer,
    /// A token left out that nothing in scope answers and that cannot be
    /// built there (LUS4018, `language/tokens.md`, The search for
    /// tokens).
    NoToken,
    /// A value used otherwise than how its binder holds it (LUS4001,
    /// `language/theory.md`, Classes): the path, the place of the use
    /// (the fault's term), and the other place the message names, the
    /// first use of one used twice.
    Usage {
        usage: Usage,
        path: Path,
        other: Option<Site>,
    },
    /// A function that runs, written inside another, uses a variable of
    /// the program around it; or the function of a join point one used
    /// once (LUS4004, `language/syntax.md`, Functions).
    Captured { path: Path, join: bool },
    /// A function written inside another captures a variable whose type
    /// is not objective held at `ghost`, a fact of one thread (LUS4028,
    /// `language/syntax.md`, What no lambda captures).
    CapturedFact { path: Path },
    /// A field read of a value no name holds whose other field is held
    /// once, which is left with it (LUS4001, `language/memory.md`,
    /// Records).
    PartLeft,
    /// An erased function stands where a value must exist (LUS4002,
    /// `language/theory.md`, Three kinds of function).
    ErasedRuns,
    /// A `match` that runs on a value out of the program, where more
    /// than one constructor that can be built fits its type, whose value
    /// something keeps or whose branches run (LUS4003,
    /// `language/theory.md`, rule 5 of Rules).
    NothingToLookAt,
    /// A value that holds the mark of a cell in the frame, of `path`,
    /// taken where its cell does not end: anywhere but the binder of a
    /// `Frame` of the member stated `EndCell` and the statement that
    /// opens it (LUS4031, `language/memory.md`, A local with an address).
    FrameMarkOutOfPlace { path: Path },
    /// A decided hole whose goal is no goal its procedure reads, whose
    /// certificate does not refute what its goal and hypotheses read, or
    /// that holds a hypothesis no step of the certificate reads
    /// (`features/decided.rs`).
    Unrefuted,
    /// A goal of a decided hole that every decider of its form was asked,
    /// and none proved: the error of the procedure or the judgment its
    /// goal asks (`language/proofs.md`, Decided holes, Failure).
    NotDecided(Procedure),
    /// A hole nothing decides: the work that waits on it cannot go on, or
    /// its only solution would hold itself (LUS2002, `language/syntax.md`,
    /// What is left out). The elaborator's.
    Undecided,
}

/// The procedure a goal of a decided hole asks, whose error it is where
/// none proves it (`language/proofs.md`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, luminus_rules::ContentOrder)]
pub enum Procedure {
    /// Decided arithmetic, with numbers for the atoms that break the goal
    /// (LUS3001).
    Arithmetic,
    /// Decided arithmetic, whose values break a product of two terms
    /// neither of which is closed (LUS3008).
    Products,
    /// Decided equality: an equation, or a difference, of values the
    /// arithmetic does not read, or the equations of the indices of a
    /// constructor (LUS3002).
    Equality,
    /// A judgment read off a type, whose walk meets a part where it does
    /// not hold; of `Depth`, a goal of arithmetic that reads what a type
    /// reaches.
    Judgment(luminus_terms::Judgment),
}

/// What a form needs of a feature the checker does not have yet.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Missing {
    /// A `match` on an address (`language/syntax.md`, A `match` on an
    /// address): the feature of memory.
    AddressMatched,
    /// The class of a type read where memory lays it out or cuts an
    /// access to it: the properties of types answer it as a question
    /// (`features/properties`), which memory does not ask yet.
    Judgment,
}

/// A fault: the member where one is named, where it was found where that
/// is named, and what is wrong.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Fault {
    pub member: Option<Member>,
    pub(crate) at: Option<FaultAt>,
    pub wrong: Wrong,
}

/// Where a fault was found: a term a rule read, with the source it is
/// read in; or a node or a token of the source, where whoever wrote the
/// term for a node placed it while the term's hole lived
/// (`luminus_elaboration`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum FaultAt {
    Term(crate::values::Source, Term),
    Node(luminus_terms::SourcePlace),
    Token(TokenPlace),
}

/// A token of the source, by its statement and its place in it: where a
/// rule of a name the syntax holds as a token is broken, as the name of an
/// entry.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TokenPlace {
    pub statement: u32,
    pub token: u32,
}

impl Fault {
    /// The node of the source it was placed at, where it was.
    pub fn node(&self) -> Option<luminus_terms::SourcePlace> {
        match self.at {
            Some(FaultAt::Node(place)) => Some(place),
            _ => None,
        }
    }

    /// The token of the source it was placed at, where it was.
    pub fn token(&self) -> Option<TokenPlace> {
        match self.at {
            Some(FaultAt::Token(place)) => Some(place),
            _ => None,
        }
    }

    /// The term it was found at, where it is a term of the store that
    /// grows, the elaborator's.
    pub fn written_term(&self) -> Option<Term> {
        match self.at {
            Some(FaultAt::Term(crate::values::Source::Written, term)) => Some(term),
            _ => None,
        }
    }
}

impl Reader<'_, '_> {
    /// The type of a join point's name where `term` is one: a variable
    /// whose value, each hole at its head read through, is a join point.
    /// Its name stands only as the function of a call, which asks this in
    /// place of its type.
    #[luminus_rules::waits]
    pub(crate) fn join_point(
        self,
        (source, term): (crate::values::Source, Term),
    ) -> Result<Option<Value>, Wrong> {
        let Form::Variable(index) = self.world.source(source).form(term) else {
            return Ok(None);
        };
        let environment = self.world.environment(self.context);
        let Some(value) = self.store().lookup(environment, index) else {
            return Ok(None);
        };
        let read = self.holes_read(value).await?;
        Ok(match self.store().node(read) {
            Node::Waits {
                head: Head::Join(_),
                spine: Spine::NONE,
            } => self.world.type_of(self.context, index),
            _ => None,
        })
    }
}

impl<'w> Reader<'w, '_> {
    /// Each variable whose solution in the refinements in force holds the
    /// variable of `level` as a field: a constructor's past the parameters
    /// of its type, a tuple's, or the rest of a number above zero, where
    /// the field converts with the variable. O(the refinements and their
    /// fields).
    #[luminus_rules::waits]
    pub(crate) fn taken_from(self, level: u32) -> Result<&'w [u32], Wrong> {
        let store = self.store();
        let variable = store.variable(level);
        let mut wholes = luminus_rules::FrozenArray::new();
        let mut at = self.refinements;
        while let Some(id) = at.0 {
            let node = *store.refinements.get(id);
            at = node.rest;
            let solution = self.weak_head(node.value).await?;
            let fields: &'w [Value] = match store.node(solution) {
                Node::Rigid {
                    global, arguments, ..
                } => {
                    let parameters = match self.declaration_whole(global).await? {
                        Some((Declaration::Constructor { former, .. }, _)) => {
                            let former = crate::values::Global {
                                source: global.source,
                                member: former,
                            };
                            match self.declaration_whole(former).await? {
                                Some((Declaration::Former { parameters, .. }, _)) => {
                                    parameters as usize
                                }
                                _ => continue,
                            }
                        }
                        _ => continue,
                    };
                    store.list(arguments).get(parameters..).unwrap_or(&[])
                }
                Node::Tuple(fields) => store.list(fields),
                Node::Offset { rest, .. } => self.freeze(&[rest]),
                _ => &[],
            };
            for index in 0..fields.len() {
                if self.converts(fields[index], variable).await? {
                    wholes = wholes.push(self.region, node.level);
                    break;
                }
            }
        }
        Ok(wholes.read())
    }
}

impl World<'_> {
    /// The mark written on the binder `index` of the form of `closure`.
    pub(crate) fn binder_mark(&self, closure: Closure, index: usize) -> Option<Class> {
        match self.source(closure.source).form(closure.term) {
            luminus_terms::Form::FunctionType { binders, .. }
            | luminus_terms::Form::Function { binders, .. }
            | luminus_terms::Form::TupleType { binders }
                if index < binders.len() =>
            {
                binders.get(index).mark
            }
            _ => None,
        }
    }

    /// The mark written on each binder of the form of a closure.
    pub(crate) fn binder_marks(&self, closure: Closure) -> Vec<Option<Class>> {
        match self.source(closure.source).form(closure.term) {
            luminus_terms::Form::FunctionType { binders, .. }
            | luminus_terms::Form::Function { binders, .. }
            | luminus_terms::Form::TupleType { binders } => (0..binders.len())
                .map(|index| binders.get(index).mark)
                .collect(),
            _ => Vec::new(),
        }
    }

    /// A refusal of a property, placed at the term that asked it where
    /// it names no term.
    pub(crate) fn placed(&self, at: Asked, refusal: Refusal) -> Refusal {
        match self.fault_of(refusal) {
            Some(Fault {
                at: None, wrong, ..
            }) => self.fault(at, wrong),
            _ => refusal,
        }
    }
}
