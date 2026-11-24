//! Holes in the checker's values (`scratchpad/kernel-on-machine/design.md`,
//! Holes): a term of the store that grows mentions a hole, a cell of the
//! engine, and the checker holds it only as a value that waits on it.
//!
//! - **What a hole is told** is a `Solution`: another hole of its scope,
//!   a term of the store that grows under its scope, or a kind. Its value
//!   where it is mentioned is that term read under the values of its
//!   scope there; a final read follows a hole told a hole to the term at
//!   the end.
//! - **A mention evaluates** to a value that waits on the hole
//!   (`Head::Hole`), with the values of its scope where it stands: for
//!   each variable of the scope, the value of the variable the mention's
//!   renaming gives it.
//! - **A kind may wait on a hole**: a function type or a function whose
//!   term holds a hole for its kind evaluates to a value that waits on it
//!   (`Head::KindHole`), and opens to the function type or the function
//!   of the kind the hole is told (`Solution::Kind`), read as a hole's head is.
//!   The rule of a function takes the kind of the type expected, and
//!   requires the hole to be that kind by requiring the value with the
//!   hole to be the value with the kind (`features/functions.rs`). The
//!   kind of a function type that writes no mark is the elaborator's to
//!   write: the checker reads only the classes the language's rule reads
//!   (`kind_read`), and checks the function type as of the kind told.
//! - **A kind at a site of the block is no hole**: a function type or a
//!   function whose term names a site (a cell that is no hole) evaluates
//!   to one of that site (`FunctionKind::Site`), and nothing that opens a
//!   value reads its kind. A reader that needs the kind asks the block
//!   (`Reader::kind`, `KindAt`) once each hole of the site's function type
//!   is told, so an attempt that never tells one is stuck on it; a
//!   comparison needs it of the block's end (`convert.rs`,
//!   `Need::KindIs`).
//! - **Its head is read** through the hole's lead (`Lead`), which waits
//!   in place until the hole is told (`Wanted::Hole`, `waiting.rs`). The
//!   lead is the solution told first, so only the checker's reader reads
//!   its form, to read the value's weak head, which every solution of the
//!   class shares; a term's form comes from the solution the hole is
//!   settled at. What a
//!   hole stands for is told in the space of an attempt, and another
//!   attempt may tell it another term, while the store of values is shared
//!   by every attempt: a value kept for every rule keeps what each hole it
//!   read was told, and is another reader's only where that reader reads
//!   the same (`Reads`).
//! - **Conversion that meets a hole** with no head read, in the mode that
//!   requires (`Holes::Require`), needs the pair met to be one
//!   (`convert.rs`, `Need::Unify`), which the rule that compared requires
//!   as a question `Unify` (`features/conversion.rs`). In the mode that
//!   tells nothing (`Holes::Wait`), it reads the hole's head and waits.
//!   Two calls of one definition are compared as written only where
//!   neither mentions a hole (`mentions_hole`, a bit the store keeps with
//!   each value, `values.rs`), so that shortcut never decides one.
//!
//! Time: O(the values of a hole's scope and the variables between the
//! outermost one its mention names and the mention) to read one where it
//! is mentioned; `mentions_hole` O(1).

use luminus_rules::{Cell, Shape, Value as RuleValue, ValueId, waits};

/// Whether a binding's name stays a variable of the scopes after it, its
/// value a definition beside it (the prototype's form C).
pub const LETS: bool = true;
use luminus_structures::Handle;
use luminus_terms::{Form, Kind, Renaming, Term};

use crate::World;
use crate::evaluate::Reader;
use crate::values::{
    Closure, Environment, FunctionKind, Head, Instance, Node, ReadUnder, Source, Spine, Value,
};
use crate::waiting::Wanted;
use crate::world::{Asked, Wrong};

/// What a hole is told (`scratchpad/kernel-on-machine/design.md`, What a
/// hole is told): one of three cases, interned in the world, so that it
/// crosses to the engine as the word of its handle and equal solutions are
/// one word.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Solution {
    /// Another hole, told only where its scope is the solved hole's: the
    /// engine binds the two as one (`Shape::Refers`).
    Hole(Cell),
    /// A term of the store that grows, written under the scope.
    Scoped(Term, Scope),
    /// A kind, told to a hole a function type's kind waits on.
    Kind(Kind),
}

/// Where a hole is read: the context, the clock, the refinements in force
/// and the depth (`ReadUnder<()>`), with the member whose question made
/// it, which a fact of the levels its solutions need names; interned. Two
/// solutions are one only where their scopes are one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Scope(Handle<(ReadUnder<()>, luminus_terms::Member)>);

/// A solution, as the engine holds it: the handle of its interned case.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Solved(Handle<Solution>);

impl RuleValue for Solved {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Solved {
        Solved(Handle::of(id))
    }
}

/// What a hole's class leads with (`luminus_rules::lead`): the solution
/// told first, which follows the order of the steps. Two solutions of one
/// class convert, so they have one weak head and need not have one form:
/// a lead is read by the checker's reader alone, at its weak head
/// (`Reader::hole_opened`), and gives the rules no form to write a term
/// from or to branch on. A term's form comes from the solution the hole is
/// settled at (`luminus_rules::settled_value`), from the binding of a hole
/// its rule decides (`luminus_rules::bound`), or from what a rule fills
/// itself. One reader outside takes its form, by its name:
/// `told_first`, the unifier's copy.
#[derive(Clone, Copy, Debug)]
pub struct Lead(Solved);

impl luminus_structures::Identity for Lead {
    fn identical(&self, other: &Self) -> bool {
        self.0 == other.0
    }
    fn hash_identity<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&self.0, state);
    }
}

impl RuleValue for Lead {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Lead {
        Lead(Solved::of(id))
    }
}

impl luminus_rules::Leads for Lead {}

impl Lead {
    /// The solution, as the checker's own readers of a lead read it.
    pub(crate) fn solution(self, world: &World<'_>) -> Solution {
        world.solution(self.0)
    }

    /// The solution told first, whose form follows the order of the steps:
    /// what the unifier copies where it goes on through a told hole
    /// (`scratchpad/kernel-on-machine/design.md`, Open: the copy), and what
    /// a test that runs in one order reads.
    pub fn told_first(self, world: &World<'_>) -> Solution {
        world.solution(self.0)
    }
}

impl World<'_> {
    /// The handle of `solution`.
    pub fn solved(&self, solution: Solution) -> Solved {
        Solved(self.solutions.intern(solution))
    }

    /// The case a handle holds.
    pub fn solution(&self, solved: Solved) -> Solution {
        *self.solutions.get(solved.0)
    }

    /// The scope of a hole made where `asked` stands.
    pub fn scope_at(&self, asked: Asked) -> Scope {
        self.scope_where(asked.context, asked.clock, asked.member)
    }

    /// The scope of a hole made at `context`, at `clock`, by a question of
    /// `member`.
    pub(crate) fn scope_where(
        &self,
        context: crate::world::Context,
        clock: crate::world::Clock,
        member: luminus_terms::Member,
    ) -> Scope {
        let under = ReadUnder {
            subject: (),
            clock,
            refinements: self.refinements(context),
            context,
            depth: self.depth(context),
        };
        Scope(self.scopes.intern((under, member)))
    }

    /// The scope `scope` is, at `context` in place of its own: where a
    /// hole is made under binders.
    pub fn scope_under(&self, scope: Scope, context: crate::world::Context) -> Scope {
        let (under, member) = self.scope_parts(scope);
        self.scope_where(context, under.clock, member)
    }

    /// The scope under one more variable, of the type `type_`, its binder
    /// written with `mark`, which no binding gives a value.
    pub fn scope_bound(
        &self,
        scope: Scope,
        type_: crate::values::Value,
        mark: Option<luminus_terms::Class>,
    ) -> Scope {
        let (under, member) = self.scope_parts(scope);
        let context = self.with_mark(self.bound(under.context, type_), mark);
        self.scope_where(context, under.clock, member)
    }

    /// The mark written on the binder of the variable of `level` in
    /// `scope`.
    pub fn scope_mark(&self, scope: Scope, level: u32) -> Option<luminus_terms::Class> {
        let context = self.scope_parts(scope).0.context;
        self.variable_node(context, level)
            .and_then(|node| node.mark)
    }

    /// The scope under one more variable, of the type `type_`, its binder
    /// written with `mark`, which a binding gives the value of the hole
    /// `given`, whose scope is the
    /// one `scope_bound` makes: the variable itself there, with no value.
    /// What a binding gives its name, its value or a new value, is known
    /// once the checker has checked the value (`binding_gives`), and what
    /// reads it waits on `given` until then.
    pub fn scope_given(
        &self,
        scope: Scope,
        (type_, mark): (crate::values::Value, Option<luminus_terms::Class>),
        given: Cell,
    ) -> Scope {
        let (under, member) = self.scope_parts(scope);
        let bound = self.bound(under.context, type_);
        let value = self.store.value(Node::Waits {
            head: Head::Hole {
                cell: given,
                scope: self.environment(bound),
            },
            spine: Spine::NONE,
        });
        if !LETS {
            let context = self.with_mark(self.bind(under.context, type_, Some(value)), mark);
            return self.scope_where(context, under.clock, member);
        }
        // Form C: the name stays a variable of the scope, and what the
        // binding gives it is a definition beside it, which a weak head
        // reads (`Reader::open`) and an inversion never does.
        let context = self.with_mark(bound, mark);
        let level = self.depth(under.context);
        let refinements = self.store.refine(self.refinements(context), level, value);
        let context = self.refine(context, refinements);
        self.scope_where(context, under.clock, member)
    }

    /// The refinements of `scope` that a branch taught, a binding's
    /// definition left out (`scope_given`, form C).
    pub fn scope_taught(&self, scope: Scope) -> crate::values::Refinements {
        let all = self.scope_refinements(scope);
        if !LETS {
            return all;
        }
        let mut taught = crate::values::Refinements::NONE;
        for (_, level, value) in self.store.refinement_nodes(all) {
            if !self.is_definition(level, value) {
                taught = self.store.refine(taught, level, value);
            }
        }
        taught
    }

    /// Whether `scope` holds a binding's definition beside the variable at
    /// `level` (form C).
    pub fn scope_defines(&self, scope: Scope, level: u32) -> bool {
        self.store
            .refinement_nodes(self.scope_refinements(scope))
            .into_iter()
            .any(|(_, at, value)| at == level && self.is_definition(at, value))
    }

    /// Whether a refinement of the variable at `level` to `value` is a
    /// binding's definition (`scope_given`): the hole of what it gives,
    /// at the scope that ends with that variable.
    fn is_definition(&self, level: u32, value: crate::values::Value) -> bool {
        let Node::Waits {
            head: Head::Hole { scope, .. },
            spine,
        } = self.store.node_as_it_stands(value)
        else {
            return false;
        };
        spine == Spine::NONE
            && self.store.length(scope) == level + 1
            && self
                .store
                .lookup(scope, 0)
                .is_some_and(|last| self.store.variable_level(last) == Some(level))
    }

    /// The values of the variables of `scope`, where it is read: each
    /// variable itself, or what a binding gives it.
    pub fn scope_environment(&self, scope: Scope) -> Environment {
        self.environment(self.scope_parts(scope).0.context)
    }

    /// How many variables `scope` binds.
    pub fn scope_depth(&self, scope: Scope) -> u32 {
        self.depth(self.scope_parts(scope).0.context)
    }

    /// Whether `inner` holds every refinement `outer` holds: it is
    /// `outer`, or `outer` with more learned after. O(the refinements of
    /// `inner`).
    pub fn refinements_extend(
        &self,
        inner: crate::values::Refinements,
        outer: crate::values::Refinements,
    ) -> bool {
        let mut at = inner;
        loop {
            if at == outer {
                return true;
            }
            match at.0 {
                Some(node) => at = self.store.refinements.get(node).rest,
                None => return false,
            }
        }
    }

    /// The refinements in force where a hole of `scope` is read.
    pub fn scope_refinements(&self, scope: Scope) -> crate::values::Refinements {
        self.scope_parts(scope).0.refinements
    }

    /// The member whose question made a hole of `scope`.
    pub fn scope_member(&self, scope: Scope) -> luminus_terms::Member {
        self.scope_parts(scope).1
    }

    pub fn scope_parts(&self, scope: Scope) -> (ReadUnder<()>, luminus_terms::Member) {
        *self.scopes.get(scope.0)
    }

    /// Two scopes by what they hold, never by when they were made: the
    /// depth, the member, the clock, then the refinements and the context,
    /// each a list read from the innermost out, by its levels and what each
    /// variable is to the analyses. The values a refinement or a variable's
    /// type holds are not read: two scopes that differ only there are equal
    /// here. O(the two lists, up to their first difference).
    pub fn scope_order(&self, first: Scope, second: Scope) -> std::cmp::Ordering {
        if first == second {
            return std::cmp::Ordering::Equal;
        }
        let ((one, one_member), (other, other_member)) =
            (self.scope_parts(first), self.scope_parts(second));
        let refinements = |mut at: crate::values::Refinements| {
            let mut levels = Vec::new();
            while let Some(handle) = at.0 {
                let node = self.store.refinements.get(handle);
                levels.push(node.level);
                at = node.rest;
            }
            levels
        };
        let context = |mut at: crate::world::Context| {
            let mut variables = Vec::new();
            while let Some(node) = self.context(at) {
                variables.push((
                    node.variable.bound,
                    node.variable.acts,
                    node.mark,
                    node.undecided,
                ));
                at = node.parent;
            }
            variables
        };
        one.depth
            .cmp(&other.depth)
            .then(one_member.cmp(&other_member))
            .then(one.clock.cmp(&other.clock))
            .then_with(|| refinements(one.refinements).cmp(&refinements(other.refinements)))
            .then_with(|| context(one.context).cmp(&context(other.context)))
    }

    /// The question of `term`, a term of the store that grows, where a hole
    /// of `scope` is read: as a type, where nothing is counted.
    pub fn asked_at(&self, scope: Scope, term: Term) -> Asked {
        let (under, member) = *self.scopes.get(scope.0);
        Asked {
            term,
            source: Source::Written,
            context: under.context,
            expected: None,
            member,
            clock: under.clock,
            whole: None,
        }
    }

    /// What the store of holes reads of a solution (`Equation::shape`): a
    /// hole refers to it; a term is a head, its word, with a part for each
    /// part of it at the same scope, and a mention of a hole has one part,
    /// the hole, so the engine's occurrence checks see every hole a term
    /// names; a kind is a head with no part. O(the parts of one node).
    pub fn solution_shape(&self, solved: Solved, parts: &mut Vec<ValueId>) -> Shape {
        match self.solution(solved) {
            Solution::Hole(cell) => return Shape::Refers(cell),
            Solution::Kind(_) => {}
            Solution::Scoped(term, scope) => {
                let written = &self.store.written;
                match written.form(term) {
                    Form::Unknown { unknown, .. } => {
                        parts.push(self.solved(Solution::Hole(unknown)).id());
                    }
                    form if written.mentions_unknown(term) => form
                        .parts(|branch| written.branch_form(branch), &mut |part, _| {
                            parts.push(self.solved(Solution::Scoped(part, scope)).id())
                        }),
                    _ => {}
                }
            }
        }
        Shape::Rigid(solved.id())
    }
}

/// What a comparison does where it meets a hole whose head it has not
/// read.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Holes {
    /// It needs the two sides to be one, which the rule that compared
    /// requires as `Unify`.
    Require,
    /// It reads the hole's head, and waits until the hole is told: the
    /// mode of a comparison that tests, and tells nothing.
    Wait,
}

impl<'w, 'b> Reader<'w, 'b> {
    /// The value of a mention of the hole `cell` with `renaming`, in
    /// `environment`.
    pub(crate) fn hole(
        self,
        cell: Cell,
        renaming: Renaming<'_>,
        environment: Environment,
    ) -> Result<Value, Wrong> {
        let store = self.store();
        // The values of the variables out to the outermost one named,
        // innermost first.
        let reach = renaming.iter().max().map_or(0, |index| index + 1);
        let mut around = Vec::with_capacity(reach as usize);
        let mut at = environment;
        for _ in 0..reach {
            let value = store.lookup(at, 0).ok_or(Wrong::Malformed)?;
            around.push(value);
            at = store.outside(at, 1).ok_or(Wrong::Malformed)?;
        }
        let scope = renaming.iter().fold(Environment::EMPTY, |scope, index| {
            store.push(scope, around[index as usize])
        });
        Ok(store.value(Node::Waits {
            head: Head::Hole { cell, scope },
            spine: Spine::NONE,
        }))
    }

    /// The form of `term`, of `source`, where a hole is read as the term
    /// it stands for, once it is told: what a rule that reads the form of
    /// a part, as a call reads whether its function is a mention, reads
    /// where the part is a hole. The parts of a form read through stand
    /// under the hole's scope, which is where the part stands only where
    /// the hole is mentioned in place.
    #[waits]
    pub(crate) fn form_through(self, source: Source, term: Term) -> Result<Form<'w, Cell>, Wrong> {
        let Form::Unknown { unknown, .. } = self.world.source(source).form(term) else {
            return Ok(self.world.source(source).form(term));
        };
        let Solution::Scoped(told, _) =
            Lead::of(self.reply(Wanted::Hole(unknown)).await?).solution(self.world)
        else {
            return Err(Wrong::Malformed);
        };
        Ok(self.world.source(Source::Written).form(told))
    }

    /// The value that waits on the hole `cell`, with the values `scope`
    /// of its scope and the eliminations `spine`, opened: the term the
    /// hole stands for read under them, once the hole is told.
    #[waits]
    pub fn hole_opened(self, cell: Cell, scope: Environment, spine: Spine) -> Result<Value, Wrong> {
        let Solution::Scoped(term, _) =
            Lead::of(self.reply(Wanted::Hole(cell)).await?).solution(self.world)
        else {
            return Err(Wrong::Malformed);
        };
        let value = self
            .evaluate(Source::Written, Instance::OWN, scope, term)
            .await?;
        self.eliminated(value, spine).await
    }

    /// The kind `kind` stands for: at a site of the block, as the block
    /// whole decides it (`KindAt`).
    #[waits]
    pub fn kind(self, kind: FunctionKind) -> Result<Kind, Wrong> {
        let site = match kind {
            FunctionKind::Is(kind) => return Ok(kind),
            FunctionKind::Site(site) => site,
        };
        // The site's kind reads the classes of its function type, which a
        // hole not told yet leaves open: the reader waits on each such
        // hole where it stands, so an attempt that never tells one is
        // stuck on its own hole, not on the question.
        if let Some((_, term, _)) = self.world.kind_sites.get(&site) {
            self.holes_told(term).await?;
        }
        let found = self.reply(Wanted::Kind(site)).await?;
        Ok(<crate::FoundKind as luminus_rules::Value>::of(found).0)
    }

    /// Waits until each hole `term` reaches is told: its own, and those
    /// their solutions mention. O(the holes reached).
    #[waits]
    pub(crate) fn holes_told(self, term: Term) -> Result<(), Wrong> {
        let world = self.world;
        let written = world.growing();
        let mut pending = luminus_rules::Array::of(written.unknowns(term), world);
        let mut seen: luminus_structures::Dictionary<Cell, ()> =
            luminus_structures::Dictionary::new();
        let mut next = 0;
        while next < pending.len() {
            let cell = pending.read(world)[next];
            next += 1;
            if !cell.is_hole() || seen.get(&cell, world).is_some() {
                continue;
            }
            seen = seen.insert(cell, (), world);
            let lead = Lead::of(self.reply(Wanted::Hole(cell)).await?);
            if let Solution::Scoped(inner, _) = lead.solution(world) {
                pending = pending.extended(written.unknowns(inner), world);
            }
        }
        Ok(())
    }

    /// The function type or the function of `closure`, whose kind waits
    /// on the hole `cell`, with the eliminations `spine`, opened: of the
    /// kind the hole stands for, once it is told.
    #[waits]
    pub fn kind_opened(self, cell: Cell, closure: Closure, spine: Spine) -> Result<Value, Wrong> {
        let Solution::Kind(kind) =
            Lead::of(self.reply(Wanted::Hole(cell)).await?).solution(self.world)
        else {
            return Err(Wrong::Malformed);
        };
        let kind = FunctionKind::Is(kind);
        let node = match self.world.source(closure.source).form(closure.term) {
            Form::FunctionType { .. } => Node::FunctionType { kind, closure },
            Form::Function { .. } => Node::Function { kind, closure },
            _ => return Err(Wrong::Malformed),
        };
        let value = self.store().value(node);
        self.eliminated(value, spine).await
    }
}

impl World<'_> {
    /// Whether `value` mentions a hole: kept with it in the store. O(1).
    pub(crate) fn mentions_hole(&self, value: Value) -> bool {
        self.store.mentions_hole(value)
    }
}

#[cfg(test)]
mod tests {
    //! Terms with holes the test makes and tells, read by the checker:
    //! each test is an action the try of a block question posts, which
    //! tells the block what it found (`Said`).

    use luminus_machine::{Ending, Machine};
    use luminus_rules::{
        Acting, Action, Cell, Fact, Feature, Half, Join, Question, Refusal, Rules,
        Value as RuleValue, ValueId, ask, asked, fill, final_value, hole, lead, owned, post,
        region, require, tells, waits,
    };
    use luminus_structures::{Handle, Identity as _};
    use luminus_terms::{Binder, Class, Default, Form, Kind, Kinded, Term, TermBuilder};

    use super::{Lead, Solution, Solved};
    use crate::World;
    use crate::convert::Comparison;
    use crate::evaluate::Reader;
    use crate::features::conversion::{Conversion, Unify};
    use crate::values::FunctionKind;
    use crate::values::{Environment, Head, Instance, Node, ReadUnder, Source, Value};
    use crate::waiting::passed;
    use crate::world::{Asked, Clock, Context};

    fn binder(type_: Term) -> Binder {
        Binder {
            type_,
            name: None,
            mark: None,
            constant: false,
            default: Default::Written,
        }
    }

    struct Testing;
    impl Feature for Testing {}

    /// A value of the checker as a value of the engine.
    #[derive(Clone, Copy, Debug, luminus_rules::Identity)]
    struct Valued(Value);

    impl Half for Valued {
        fn half(self) -> u32 {
            self.0.0.half()
        }
        fn of_half(half: u32) -> Valued {
            Valued(Value(Handle::of_half(half)))
        }
    }

    /// The weak head of a value.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    struct HeadOf(Valued);

    impl RuleValue for HeadOf {
        fn id(self) -> ValueId {
            self.0.id()
        }
        fn of(id: ValueId) -> HeadOf {
            HeadOf(Valued::of(id))
        }
    }

    impl Question for HeadOf {
        type Answer = Valued;
        type Owner = Testing;
        const REQUIRED: bool = true;
        fn join(self, first: Valued, second: Valued) -> Option<Valued> {
            (first == second).then_some(first)
        }
    }

    /// Whether two values convert, as a test that tells nothing.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    struct Converts(Valued, Valued);

    impl RuleValue for Converts {
        fn id(self) -> ValueId {
            (self.0, self.1).id()
        }
        fn of(id: ValueId) -> Converts {
            let (left, right) = <(Valued, Valued)>::of(id);
            Converts(left, right)
        }
    }

    impl Question for Converts {
        type Answer = bool;
        type Owner = Testing;
        const REQUIRED: bool = true;
        fn join(self, first: bool, second: bool) -> Option<bool> {
            (first == second).then_some(first)
        }
    }

    /// What each test does, as the try of a block.
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
    enum Scenario {
        /// A value read under a binder waits on a hole, and opens to its
        /// term read under the values of its scope once it is told; or
        /// waits for good where it is not.
        Opens { told: bool },
        /// A comparison required of a hole requires `Unify`, which tells
        /// it; a test after reads it told.
        Unifies,
        /// A test comparison of a hole waits until it is told; or for good
        /// where it is not.
        Waits { told: bool },
        /// A term with a hole told a term, given back so that it is
        /// frozen.
        Freezes,
        /// A function type whose kind waits on a hole: a test comparison
        /// with one of a kind waits until the hole is told; or for good
        /// where it is not.
        KindWaits { told: bool },
        /// The rule of a function type whose kind waits checks it and
        /// tells the hole nothing; `kind_read` says what its kind reads.
        KindRead,
    }

    impl RuleValue for Scenario {
        fn id(self) -> ValueId {
            let word: u32 = match self {
                Scenario::Opens { told } => u32::from(told),
                Scenario::Unifies => 2,
                Scenario::Waits { told } => 3 + u32::from(told),
                Scenario::Freezes => 5,
                Scenario::KindWaits { told } => 6 + u32::from(told),
                Scenario::KindRead => 8,
            };
            word.id()
        }
        fn of(id: ValueId) -> Scenario {
            match u32::of(id) {
                0 => Scenario::Opens { told: false },
                1 => Scenario::Opens { told: true },
                2 => Scenario::Unifies,
                3 => Scenario::Waits { told: false },
                4 => Scenario::Waits { told: true },
                5 => Scenario::Freezes,
                6 => Scenario::KindWaits { told: false },
                7 => Scenario::KindWaits { told: true },
                _ => Scenario::KindRead,
            }
        }
    }

    impl Question for Scenario {
        /// The word of a term of the store that grows, or zero.
        type Answer = u32;
        type Owner = Testing;
        const BLOCK: bool = true;
        fn join(self, first: u32, second: u32) -> Option<u32> {
            (first == second).then_some(first)
        }
    }

    /// A scenario played: it makes and fills holes, so it is an action.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    struct Played(Scenario);

    impl RuleValue for Played {
        fn id(self) -> ValueId {
            self.0.id()
        }
        fn of(id: ValueId) -> Played {
            Played(Scenario::of(id))
        }
    }

    impl Action for Played {}

    /// Two scenarios played by the scenario, and two pairs to unify by
    /// the member whose question compared them and their comparison: a
    /// test asks one pair of a member in one comparison.
    impl luminus_rules::OrderOfRuns<World<'_>> for Played {
        fn place(
            self,
            _: &[luminus_rules::ViewBinding],
            _: &World<'_>,
            _: &dyn Fn(luminus_rules::Cell) -> ValueId,
        ) -> Option<u64> {
            None
        }
        fn order(
            (first, _): (Self, &[luminus_rules::ViewBinding]),
            (second, _): (Self, &[luminus_rules::ViewBinding]),
            _: &World<'_>,
            _: &dyn Fn(luminus_rules::Cell) -> ValueId,
        ) -> std::cmp::Ordering {
            first.0.cmp(&second.0)
        }
    }

    impl luminus_rules::OrderOfRuns<World<'_>> for crate::Unify {
        fn place(
            self,
            _: &[luminus_rules::ViewBinding],
            _: &World<'_>,
            _: &dyn Fn(luminus_rules::Cell) -> ValueId,
        ) -> Option<u64> {
            None
        }
        fn order(
            (first, _): (Self, &[luminus_rules::ViewBinding]),
            (second, _): (Self, &[luminus_rules::ViewBinding]),
            world: &World<'_>,
            _: &dyn Fn(luminus_rules::Cell) -> ValueId,
        ) -> std::cmp::Ordering {
            let key = |pair| {
                (
                    world.unify_member(pair).index(),
                    world.unify_comparison(pair) as u8,
                )
            };
            key(first).cmp(&key(second))
        }
    }

    /// What the scenario played found: a block's fact, told once.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
    struct Said;

    impl RuleValue for Said {
        fn id(self) -> ValueId {
            ().id()
        }
        fn of(_: ValueId) -> Said {
            Said
        }
    }

    impl Fact for Said {
        type Holds = u32;
    }

    impl<W> Join<W> for Said {
        fn join(self, old: u32, new: u32, _: &W) -> Option<u32> {
            (old == new).then_some(old)
        }
        fn is_final(self, _: u32, _: &W) -> bool {
            true
        }
        fn holds_a_hole(self, _: u32, _: &W) -> bool {
            false
        }
    }

    /// The try of a scenario: it posts the scenario played, and answers
    /// what it found.
    #[waits]
    fn scenario<'w, 'b>(
        question: Scenario,
        _: luminus_rules::Acting,
        _: &'w World<'b>,
    ) -> Result<u32, Refusal> {
        post(Played(question)).await;
        Ok(final_value(owned(question, Said)).await)
    }

    #[waits]
    fn played<'w, 'b>(action: Played, acting: Acting, world: &'w World<'b>) -> Result<(), Refusal> {
        let found = scenario_played(action.0, acting, world).await?;
        tells::<Said>().tell(action.0, Said, found).await;
        Ok(())
    }

    /// A reader of closed values, outside a run.
    fn reader<'w, 'b>(world: &'w World<'b>) -> Reader<'w, 'b, ()> {
        Reader::of(world, ReadUnder::closed(()))
    }

    /// The value of a closed term of the store that grows.
    #[waits]
    fn evaluated<'w, 'b>(term: Term, world: &'w World<'b>) -> Result<Value, Refusal> {
        let reader = reader(world).in_run(region().await);
        let value = reader
            .evaluate(Source::Written, Instance::OWN, Environment::EMPTY, term)
            .await;
        Ok(passed(value)?.expect("a closed term of the store evaluates"))
    }

    #[waits]
    fn head_of<'w, 'b>(question: HeadOf, world: &'w World<'b>) -> Result<Valued, Refusal> {
        let reader = reader(world).in_run(region().await);
        let HeadOf(Valued(value)) = question;
        let head = reader.weak_head(value).await;
        Ok(Valued(passed(head)?.expect("a weak head is read").value()))
    }

    #[waits]
    fn converts<'w, 'b>(question: Converts, world: &'w World<'b>) -> Result<bool, Refusal> {
        let reader = reader(world).in_run(region().await);
        let Converts(Valued(left), Valued(right)) = question;
        let same = reader.compare(0, left, right, Comparison::Same).await;
        Ok(passed(same)?.expect("a test comparison answers"))
    }

    /// The test's rule for `Unify`: a hole on either side is told the
    /// term `Type`, and a kind hole the kind of the other side.
    #[waits]
    fn unify_by_telling<'w, 'b>(
        question: Unify,
        acting: Acting,
        world: &'w World<'b>,
    ) -> Result<(), Refusal> {
        let pair = world.unified(question);
        let sort = world.store.written.sort_at(None, None);
        let (left, right) = pair.subject.pair();
        for index in luminus_rules::indices(0..2) {
            let [one, other] = [[left, right][index], [left, right][1 - index]];
            match (
                world.store.node_as_it_stands(one),
                world.store.node_as_it_stands(other),
            ) {
                (
                    Node::Waits {
                        head: Head::Hole { cell, .. },
                        ..
                    },
                    _,
                ) => fill(acting, cell, told_term(world, sort)).await,
                (
                    Node::Waits {
                        head: Head::KindHole { cell, .. },
                        ..
                    },
                    Node::FunctionType {
                        kind: FunctionKind::Is(kind),
                        ..
                    }
                    | Node::Function {
                        kind: FunctionKind::Is(kind),
                        ..
                    },
                ) => fill(acting, cell, world.solved(Solution::Kind(kind))).await,
                _ => {}
            }
        }
        Ok(())
    }

    /// The question a comparison places its faults at: the type of the
    /// one member of the block in work.
    fn placed(world: &World<'_>) -> Asked {
        let member = luminus_terms::Member::of_index(0);
        let global = crate::values::Global {
            source: Source::Work,
            member,
        };
        let (declaration, source) = world
            .declaration_at_once(global)
            .expect("the block in work declares one member");
        Asked {
            term: declaration.type_(),
            source,
            context: Context::EMPTY,
            expected: None,
            member,
            clock: Clock::FINISHED,
            whole: None,
        }
    }

    /// The scope of what reads nothing of the block in work: the tests'
    /// holes are told there, and no reader of a hole reads it.
    fn closed_scope(world: &World<'_>) -> super::Scope {
        world.scope_at(placed(world))
    }

    /// `term`, told at the closed scope.
    fn told_term(world: &World<'_>, term: Term) -> Solved {
        world.solved(Solution::Scoped(term, closed_scope(world)))
    }

    #[waits]
    fn scenario_played<'w, 'b>(
        question: Scenario,
        acting: Acting,
        world: &'w World<'b>,
    ) -> Result<u32, Refusal> {
        let written = &world.store.written;
        let cell: Cell = hole(acting, ()).await;
        let sort = written.sort_at(None, None);
        let told_sort = told_term(world, sort);
        match question {
            Scenario::Opens { told: telling } => {
                // `(function (x: Type) => ?h)(Type)`, `?h` of the scope of
                // `x`, told `x`.
                let mention = written.unknown(1, cell, &[0]).expect("under its binder");
                let function = written.function(Kind::Runs, &[binder(sort)], mention);
                let applied = written.application(function, &[sort]);
                let value = evaluated(applied, world).await?;
                let Node::Waits {
                    head: Head::Hole { scope, .. },
                    ..
                } = world.store.node_as_it_stands(value)
                else {
                    panic!("a mention of a hole waits on it");
                };
                let type_ = evaluated(sort, world).await?;
                assert!(matches!(
                    &world.store.environment_values(scope)[..],
                    [value] if value.identical(&type_)
                ));
                require(HeadOf(Valued(value)), &[], Valued(type_)).await;
                if telling {
                    fill(
                        acting,
                        cell,
                        told_term(world, written.variable(1, 0).expect("under its binder")),
                    )
                    .await;
                }
                Ok(0)
            }
            Scenario::Unifies => {
                let value =
                    evaluated(written.unknown(0, cell, &[]).expect("closed"), world).await?;
                let type_ = evaluated(sort, world).await?;
                let at = placed(world);
                require(
                    world.converts(at, (Context::EMPTY, value, type_, Comparison::Same)),
                    &[],
                    (),
                )
                .await;
                require(Converts(Valued(value), Valued(type_)), &[], true).await;
                Ok(0)
            }
            Scenario::Waits { told: telling } => {
                let value =
                    evaluated(written.unknown(0, cell, &[]).expect("closed"), world).await?;
                let type_ = evaluated(sort, world).await?;
                require(Converts(Valued(value), Valued(type_)), &[], true).await;
                if telling {
                    fill(acting, cell, told_sort).await;
                }
                Ok(0)
            }
            Scenario::KindWaits { told: telling } => {
                // `function (x: Type) -> Type`, its kind `?k`, against the
                // one that runs.
                let waits = written.function_type(Kinded::Waits(cell), &[binder(sort)], sort);
                let value = evaluated(waits, world).await?;
                let Node::Waits {
                    head: Head::KindHole { closure, .. },
                    ..
                } = world.store.node_as_it_stands(value)
                else {
                    panic!("a function type whose kind waits waits on its hole");
                };
                assert!(world.mentions_hole(value));
                let runs = world.store.value(Node::FunctionType {
                    kind: FunctionKind::Is(Kind::Runs),
                    closure,
                });
                require(Converts(Valued(value), Valued(runs)), &[], true).await;
                if telling {
                    fill(acting, cell, world.solved(Solution::Kind(Kind::Runs))).await;
                }
                Ok(0)
            }
            Scenario::KindRead => {
                // `function (x: Type) -> Type`, its kind `?k`, is a type
                // whose result is a type; the checker tells `?k` nothing.
                let waits = written.function_type(Kinded::Waits(cell), &[binder(sort)], sort);
                let asked = Asked {
                    term: waits,
                    source: Source::Written,
                    ..placed(world)
                };
                ask(world.infer(asked)).await?;
                assert_eq!(
                    crate::kind_read(asked, world).await?,
                    crate::KindRead::ResultIsAType
                );
                Ok(0)
            }
            Scenario::Freezes => {
                // `function (A: Type, x: A) -> ?h`, `?h` of the scope of
                // `A`, read under `x`, told `A`.
                let a = written.variable(1, 0).expect("under its binder");
                let mention = written.unknown(2, cell, &[1]).expect("under its binders");
                let type_ = written.function_type(Kind::Runs, &[binder(sort), binder(a)], mention);
                fill(acting, cell, told_term(world, a)).await;
                let lead: Lead = lead(cell.hole().expect("a hole")).await;
                assert_eq!(
                    lead.told_first(world),
                    Solution::Scoped(a, closed_scope(world))
                );
                Ok(type_.structure())
            }
        }
    }

    /// A block of one declared member, `Type`.
    fn block() -> luminus_terms::Block {
        let mut builder = TermBuilder::new();
        let member = builder.reserve();
        let sort = builder.sort(Some(Class::Free), None);
        builder.external(member, sort);
        builder.freeze().expect("a block of one member")
    }

    /// What the try of `scenario` answers, with the rules of the checker
    /// and `language`'s.
    fn run<'w, 'b: 'w, R: Rules<'w, World<'b>>>(
        language: R,
        world: &'w World<'b>,
        scenario: Scenario,
    ) -> Option<Result<u32, Refusal>> {
        let mut machine = Machine::conduct(language, world, &[asked(scenario)]);
        let ending = machine.run(1 << 20);
        assert!(!matches!(ending, Ending::Faulted), "{:?}", machine.fault());
        machine
            .verdict(asked(scenario))
            .map(|answer| answer.map(u32::of))
    }

    fn tested<'w, 'b: 'w>() -> impl Rules<'w, World<'b>> {
        crate::language()
            .feature::<Testing, _>(|feature| {
                feature.block(scenario).answer(head_of).answer(converts)
            })
            .fact::<Said>()
            .perform(played)
    }

    fn told(world: &World<'_>, scenario: Scenario) -> Option<Result<u32, Refusal>> {
        run(tested(), world, scenario)
    }

    fn told_with_unify(world: &World<'_>, scenario: Scenario) -> Option<Result<u32, Refusal>> {
        let language =
            tested().feature::<Conversion, _>(|feature| feature.perform(unify_by_telling));
        run(language, world, scenario)
    }

    #[test]
    fn a_value_waits_on_a_hole_until_it_is_told() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        assert_eq!(told(&world, Scenario::Opens { told: true }), Some(Ok(0)));
        let world = World::new(&block, luminus_rules::Order::Any);
        assert!(!matches!(
            told(&world, Scenario::Opens { told: false }),
            Some(Ok(_))
        ));
    }

    #[test]
    fn conversion_that_meets_a_hole_requires_unify() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        assert_eq!(told_with_unify(&world, Scenario::Unifies), Some(Ok(0)));
        // The checker gives `Unify` no rule.
        let world = World::new(&block, luminus_rules::Order::Any);
        assert!(!matches!(told(&world, Scenario::Unifies), Some(Ok(_))));
    }

    #[test]
    fn a_test_comparison_waits_on_a_hole() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        assert_eq!(told(&world, Scenario::Waits { told: true }), Some(Ok(0)));
        let world = World::new(&block, luminus_rules::Order::Any);
        assert!(!matches!(
            told(&world, Scenario::Waits { told: false }),
            Some(Ok(_))
        ));
    }

    #[test]
    fn a_kind_that_waits_on_a_hole_opens_once_it_is_told() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        assert_eq!(
            told(&world, Scenario::KindWaits { told: true }),
            Some(Ok(0))
        );
        let world = World::new(&block, luminus_rules::Order::Any);
        assert!(!matches!(
            told(&world, Scenario::KindWaits { told: false }),
            Some(Ok(_))
        ));
    }

    #[test]
    fn a_function_type_whose_kind_waits_is_checked_and_its_kind_left_to_the_elaborator() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        assert_eq!(told(&world, Scenario::KindRead), Some(Ok(0)));
    }

    #[test]
    fn a_term_with_a_hole_is_frozen_with_the_hole_read_through() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        let Some(Ok(word)) = told(&world, Scenario::Freezes) else {
            panic!("the try gives back its term");
        };
        let written = &world.store.written;
        let type_ = luminus_terms::GrowingTerms::<Cell>::term_of(word).expect("a term");
        let Form::FunctionType { result, .. } = written.form(type_) else {
            panic!("a function type");
        };
        let Form::Unknown { unknown: cell, .. } = written.form(result) else {
            panic!("a hole");
        };
        let a = written.variable(1, 0).expect("under its binder");
        let freeze = |type_: Term, mut builder: TermBuilder| {
            let member = builder.reserve();
            builder.external(member, type_);
            builder.freeze().expect("a block").shape()
        };
        let mut builder = TermBuilder::new();
        let frozen = written
            .write_into(
                (&mut builder, &mut luminus_terms::WrittenSites::default()),
                type_,
                &mut |hole| (hole == cell).then_some(a),
                &mut |_| None,
            )
            .expect("the hole is told");
        let mut direct = TermBuilder::new();
        let sort = direct.sort(None, None);
        let a = direct.bind();
        let a_type = direct.variable(a);
        let x = direct.bind();
        let result = direct.variable(a);
        let expected = direct.function_type(
            Kind::Runs,
            &[(a, binder(sort)), (x, binder(a_type))],
            result,
        );
        assert!(freeze(frozen, builder) == freeze(expected, direct));
    }
}
