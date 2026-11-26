//! A value written into the store of terms that grows under the scope of
//! a hole (`scratchpad/kernel-on-machine/design.md`, The rule for
//! `Unify`, `rename`): the solution of a pattern `?a(x̄) = v`, each
//! variable of `v` written as the binder its inversion maps it to. It is
//! the elaboration-zoo's `rename` (`scratchpad/kernel-on-machine/holes.md`),
//! over values that keep their folded form.
//!
//! - **The inversion** (`Inversion`) maps each variable of the hole's
//!   scope and of its spine, distinct variables, to its place among the
//!   binders the solution stands under, sorted by level: O(n log n) to
//!   make, O(log n) to read. A variable bound inside the value, while it
//!   is renamed, is a binder of the solution past those.
//! - **A place a binding defines is left out** of the inversion
//!   (`left_out`): where the hole is mentioned, the value at that place
//!   may be the binding's value, which need not be a variable, and a
//!   solution names it through the variables the value names. The hole's
//!   scope says which places these are, by itself: a binding's name is a
//!   variable of the scopes after it, with its definition beside it
//!   (form C, `luminus_checker`, `World::scope_given`). Where the mention
//!   gives a place left out a variable, the inversion maps it as any.
//! - **What is written is folded**: a definition that waits is written as
//!   its mention, applied. A closure is read by evaluating its form under
//!   new variables, binder by binder, and writing what that gives, read as
//!   a value written back is (`Reader::folded`): a projection or a `match`
//!   of a value that waits is taken as it stands, nothing opened. So a
//!   recursive call in a branch stays the call its source writes, and
//!   writing a `match` never unfolds it into another `match` without end.
//! - **A proof is written as the term it is.** Read folded, a `decided`
//!   term keeps its term (`Head::Decided`), closed, applied to its locals
//!   and hypotheses: it is written as it is, its goal and its
//!   certificate, its arguments as any (`language/proofs.md`, The term).
//!   A proof whose term the checker never had (`Node::Proof`: a branch's
//!   hypothesis that computation took, an external's result, a proof read
//!   opened) is not written.
//! - **A variable the inversion lacks** where it stands rigid is a
//!   conflict (`Unrenamed::Escapes`), and so is **the hole solved, met
//!   again** (`Occurs`). Each is said only once the value at the head of
//!   a neutral around it is unfolded: what an unfolding drops is no
//!   conflict.
//! - **A hole met** is written as its mention, each variable of its scope
//!   sent through the inversion, applied to its spine. It is pruned where
//!   it stands (the zoo's rule, of renamings, and Agda's, of arguments
//!   met rigid) where the inversion lacks some variable of its scope, or
//!   where an argument of a spine of one application holds rigidly a
//!   variable the inversion lacks: no solution of it reads that variable
//!   or that argument. The rule for `Unify` makes a hole over what it
//!   keeps and fills the pruned one with it (`Unification::Prune`), then
//!   reads the pair again, the pruned hole read through.
//! - **What still holds a hole is not pruned and is no conflict**: inside
//!   an argument of a hole met, a variable the inversion lacks, the hole
//!   solved, or a hole that would be pruned may all go once the hole met
//!   drops the argument, or once a hole of the argument is told (Agda,
//!   `MetaVars/Occurs.hs`, issue 1147). The pair waits on the hole met and
//!   those holes (`Unrenamed::Waits`), as on a hole a value of whose scope
//!   is no variable. So every step the rule takes is kept by every
//!   later filling: a solution is the most general, a pruning drops only
//!   what no solution reads, and a conflict is met where nothing can
//!   reduce.
//! - **A hole told** is written as its mention too, or pruned, as an open
//!   one is: a solution writes a hole's mention, never a copy of its value.
//!   It is read through only where the pair waits on it, as a hole met
//!   whose scope holds a value that is no variable or whose spine takes it
//!   apart, and only once the step's reading has it told (`HolesRead`). It
//!   is read folded, as the walk reads a closure: a call its term holds
//!   stays the call, applied to the spine, and opens only where it cannot
//!   be written as it stands. A hole the run pruned reads as the hole it
//!   pruned it to.
//! - **No hole is read as told** but through `HolesRead`, which the rule
//!   for `Unify` builds from the holes it read by their head
//!   (`luminus_rules::head`), one at a time, and from what its run filled:
//!   a pair no rule fits says each hole that may unblock it
//!   (`Unification::Waits`), the flexible hole and the hole at the head of
//!   each value of a scope or spine that is no variable, and the rule
//!   reads the first its reading lacks by its head, waiting in place until
//!   its class has one, and reads the pair again.
//! - **A level read under an instance** is written at the site of its
//!   path from the block in work, by the checker's reads of how it
//!   represents a value (`Reader::sort_written`, `Reader::mention_written`,
//!   `luminus_checker`, `written.rs`): a sort at the path of its site
//!   under the mentions of its instance, and a mention of a member of
//!   another block at the path of its own site, so the value written
//!   stands at the levels it was read at.
//! - **A pair met by `fits`** is solved by its most general solution
//!   (`widened`): each level where `fits` allows more than `same` is
//!   written at a site of the solved hole's own, and the rule for `Unify`
//!   then requires the pair to fit. `fits` allows more at a sort's level,
//!   down the result of a function type, and at the covariant levels of a
//!   `type` mentioned (`convert.rs`, `heads`). It also allows a sort of
//!   another class, and an array where the list of its cells is asked;
//!   neither has a most general solution among terms, so the solution
//!   keeps the class and the head of the term met.
//! - **The walks read the checker's values** through its reader
//!   (`luminus_checker::Reader`), held with the prunes they name
//!   (`Unifying`): weak heads, evaluation, a hole read once told, the
//!   store of values and the building of a context. They wait where the
//!   reader waits, in the run of the rule for `Unify`.
//! - **A `match` is written only as the language's rule checks it.** Its
//!   branches state the equations the unification of its scrutinee leaves
//!   (`luminus_checker::branchings`, `enter`). The walk keeps the context
//!   it stands in (`Unifying::walked`), each binder it opens bound with its
//!   type and each branch in the context the rule gives it, and reads the
//!   rule on the scrutinee there; each branch states what its form does. A
//!   `match` checked on a name may be met where the name stands for a
//!   value that is none: a weak head unfolds a definition with its
//!   arguments for its parameters. Written on that value, the rule would
//!   leave its equation and refine nothing. So it is written on the
//!   binding the language's rule makes of a scrutinee that is no name
//!   (`language/syntax.md`, Refinement), a function of one binder applied
//!   to the value, `(function (x: T) { match x … })(e)`, the closure
//!   reading `x` where it read the name: the rule refines `x` as it
//!   refined the name, and each branch is written as it was checked
//!   (Lean's matcher, Agda's `with`).
//! - A form no term of the store that grows writes, or one this rule does
//!   not write yet, is refused by its name (`Unrenamed::Unwritable`), which
//!   the rule for `Unify` counts apart and never takes for a conflict: a
//!   `cast`, a
//!   join point, a move, an array of one item repeated, a proof with no
//!   term (said "a proof the checker is not shown"), `ap`, a family, what
//!   an allocation made; a `match` whose scrutinee leaves other equations
//!   than its branches state (an index of its type that is no variable),
//!   whose scrutinee's type the walk does not read (a binder a comparison
//!   bound past the context), or written on a binding where a local of
//!   its closure still holds the value bound (`depends_on`: Lean
//!   generalizes such a local); a statement that takes a value apart or a
//!   field of a cell; a sort at a `max` or some steps above a level; a
//!   level read under a mention that writes no site; a member of
//!   the block in work read under a mention. Where the value as it stands
//!   waits on a hole and only its unfolding is such a form, the pair
//!   waits. The rule for `Unify` goes on through the told holes at the
//!   pair's heads, and counts it apart only once those are all told.
//!
//! Time: O(the nodes written, and the values read to write them), each
//! sort and mention of another block O(the depth of its instance); a
//! value renamed again after its head is unfolded is read again. Space:
//! the nodes written.

use luminus_checker::{
    Closure, Comparison, Context, Elimination, Environment, FunctionKind, Global, Head, Holes,
    Instance, Node, Reader, Refinements, Scope, SolutionNode, Solved, Source, Spine, Unify, Value,
    Waiting, Wrong, branchings, passed,
};
use luminus_rules::{Array, Hole, indices, region, waits};

use crate::blocked::Blocked;
use luminus_structures::{Identity as _, Interned};
use luminus_terms::{
    Binder, Branch, Declaration, Default, Form, Kind, Kinded, Target, Term, Unwritten,
};

use crate::Elaborating;
use crate::holes::entry_in;

/// A hole pruned: a new hole over the variables of its scope that `scope`
/// keeps, then over the arguments of its spine, one application, that
/// `spine` keeps, as variables of its scope; the pruned hole told the new
/// one, under a function for its spine where it has one. The rule for
/// `Unify` makes the new hole (`unify.rs`, `pruned`). Interned in the
/// world (`Elaborating`), with the rest of what is kept beside holes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Prune(luminus_structures::Handle<Pruning>);

pub use pruning::Pruning;

mod pruning {
    use luminus_rules::Hole;

    /// What a `Prune` keeps: some place of the hole's scope or spine is
    /// dropped, since a prune that keeps every place makes a hole that is
    /// the one it prunes, which is met again as it was.
    #[derive(Clone, PartialEq, Eq, Hash, Debug)]
    pub struct Pruning {
        hole: Hole,
        scope: Box<[bool]>,
        spine: Box<[bool]>,
    }

    impl Pruning {
        /// `hole` pruned to the variables of its scope that `scope` keeps,
        /// outermost first, then the arguments of its spine that `spine`
        /// keeps, empty for a hole mentioned with no spine pruned; none
        /// where it keeps every one.
        pub fn dropping(hole: Hole, scope: Box<[bool]>, spine: Box<[bool]>) -> Option<Pruning> {
            (!scope.iter().chain(&spine).all(|&kept| kept)).then_some(Pruning {
                hole,
                scope,
                spine,
            })
        }

        pub fn hole(&self) -> Hole {
            self.hole
        }

        /// Whether each variable of the hole's scope is kept, outermost
        /// first.
        pub fn scope(&self) -> &[bool] {
            &self.scope
        }

        /// Whether each argument of its spine is kept; empty for a hole
        /// mentioned with no spine pruned.
        pub fn spine(&self) -> &[bool] {
            &self.spine
        }
    }
}

impl Elaborating<'_> {
    /// What a `Prune` keeps.
    pub(crate) fn pruning(&self, prune: Prune) -> &Pruning {
        self.prunings.get(prune.0)
    }
}

/// Where the walks of this module read: the checker's reader, and the
/// prunes they name, which the world of the elaborator interns. It reads
/// as the reader it holds.
#[derive(Clone, Copy)]
pub(crate) struct Unifying<'w, 'b> {
    reader: Reader<'w, 'b>,
    prunings: &'w Interned<Pruning>,
    /// What each hole is, as its maker said (`holes.rs`).
    described: &'w Interned<crate::holes::HoleDescription>,
    /// What each value was written as in a walk (`Renamings`).
    renamings: &'w Renamings,
    /// Whether a hole may be solved by a pair read under a refinement its
    /// scope lacks: only in the last stage (`Unification::Taught`).
    taught: bool,
    /// What the step has read of the holes beside their shape: nothing,
    /// for a unit test of the walks.
    pub(crate) reading: HolesRead<'w>,
    /// Whether the value is one a call was unfolded to (`renamed`): a
    /// `match` it is stuck on is written with its branches as they stand,
    /// no call in them unfolded, so a recursive definition on a variable
    /// unfolds once.
    pub(crate) unfolded: bool,
    /// Whether the value is inside a branch of such a `match`: a call in it
    /// is never unfolded.
    pub(crate) folded: bool,
    /// The context the walk stands in, each binder it opened bound with
    /// its type, where the variables it reads are those of a context: a
    /// `match` met is written only where the language's rule is read on
    /// its scrutinee there (`match_written`). None where they are not.
    pub(crate) walked: Option<Context>,
}

/// What a step of the rule for `Unify` knows of the holes beside their
/// shape: those it read by their head (`luminus_rules::head`), which have
/// one in every order, what its own run filled, and the holes its run
/// cannot prune. What a step tells is never read off it:
/// a hole at the head of a side is solved, and a hole met is written as its
/// mention or pruned, told or not. It is read only where no tell fits the
/// pair as it stands, to go on through a hole there (`opened`), which takes
/// the pair further apart and tells nothing in place of what the pair as it
/// stands would tell.
#[derive(Clone, Copy, Default)]
pub(crate) struct HolesRead<'w> {
    /// The holes read by their head: each reads through to its imitation.
    pub(crate) told: &'w [Hole],
    /// The holes the run filled, each with what it told it.
    pub(crate) filled: &'w [(Hole, Solved)],
    /// The holes the run neither solves nor prunes: those with no hole
    /// over the variables a prune keeps, and those their node's form
    /// decides. A pair that meets one waits on it, and reads it through
    /// once told.
    pub(crate) waited: &'w [Hole],
    /// Whether each hole met is read by its head: the walk waits on it and
    /// reads it through, so what it writes mentions none, and writes a
    /// variable a binding defines as its definition. A stage that writes
    /// what it read where the holes it reads are decided (`decided.rs`).
    pub(crate) waiting: bool,
}

impl HolesRead<'_> {
    /// Whether `cell` is told: read so, filled by the run, or every hole
    /// where the walk waits on each.
    fn told(self, cell: Hole) -> bool {
        self.waiting || self.told.contains(&cell) || self.filled(cell).is_some()
    }

    /// What the run told `cell`, where it filled it.
    fn filled(self, cell: Hole) -> Option<Solved> {
        self.filled
            .iter()
            .find(|(filled, _)| *filled == cell)
            .map(|&(_, solved)| solved)
    }
}

impl<'w, 'b> std::ops::Deref for Unifying<'w, 'b> {
    type Target = Reader<'w, 'b>;

    fn deref(&self) -> &Reader<'w, 'b> {
        &self.reader
    }
}

impl<'w, 'b> Unifying<'w, 'b> {
    /// The walks for a writer that waits on each hole it meets and reads
    /// it through (`HolesRead::waiting`): a stage that writes a value at a
    /// hole's scope (`decided.rs`).
    pub(crate) fn writing(reader: Reader<'w, 'b>, world: &'w Elaborating<'b>) -> Self {
        let walked = (world.world.depth(reader.context) == reader.depth).then_some(reader.context);
        Unifying {
            reader,
            prunings: &world.prunings,
            described: &world.described,
            renamings: &world.renamings,
            taught: false,
            reading: HolesRead {
                waiting: true,
                ..HolesRead::default()
            },
            unfolded: false,
            folded: false,
            walked,
        }
    }
}

impl Unifying<'_, '_> {
    fn prune(self, pruning: Pruning) -> Prune {
        Prune(self.prunings.intern(pruning))
    }
}

/// How a hole's solution names the variables of the values it is
/// renamed from.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Inversion<'w> {
    /// The level of each variable of the scope and the spine, with the
    /// binder of the solution it is, by level: sorted by the first.
    levels: &'w [(u32, u32)],
    /// Each place of the scope the inversion leaves out, a binding's
    /// (`left_out`), with the value the scope holds there, by place: the
    /// binder of the solution at that place stands for that value.
    bound: &'w [(u32, Value)],
    /// The binders the solution stands under: the hole's scope, then one
    /// for each argument of its spine.
    binders: u32,
    /// How many variables stand around the values renamed: a variable at
    /// a level past them was bound inside one, while it was renamed.
    around: u32,
    /// The hole solved.
    solved: Hole,
    /// The walk of the renamer this inversion writes in (`Renamings`).
    walk: Walk,
}

impl Inversion<'_> {
    /// The inversion for a value written under `binders` binders of the
    /// solution: fewer than its own where the value names no variable
    /// mapped past them, more where the binders after its own are ones the
    /// value does not name.
    pub(crate) fn under(self, binders: u32) -> Self {
        Inversion { binders, ..self }
    }
}

/// A sort at a `max` or some steps above a level, or at a level read
/// under a mention that writes no site: no term of the store that grows.
const SORT: &str = "a sort at a level no site writes";

/// A member of the block in work read under a mention, or a mention read
/// where a mention on the way writes no site.
const MENTION: &str = "a mention under a mention that writes no site";

/// What the renamer found it cannot write in one walk, by the walk, the
/// value and how many binders inside the solution it was met under. A
/// value is renamed as it stands, and where a variable escapes, opened and
/// renamed again: the opened value holds the values it held, so without
/// this each level of a value renames all below it twice, 2^k renamings
/// for k levels. A value that escapes, or holds the hole solved, once its
/// head is unfolded where it can be, does so wherever it stands in the
/// walk and whatever is told after: no hole blocked it. So only that is
/// kept, and in the state of the run (`luminus_checker`, `Renaming`),
/// which a copy of a paused run takes with it: a trial reads more told
/// holes than the copy set aside for it, which goes on where the trial
/// fails. The memory changes no answer.
#[derive(Default)]
pub(crate) struct Renamings {
    /// Where in a walk a value is met: the walk, the binders inside the
    /// solution it stands under, and whether it is in a branch of an
    /// unfolding, where nothing is unfolded again: a value that escapes
    /// there may not where it is unfolded. A value met is kept by the
    /// handle of where, with the value (`Unifying::renamed`).
    keys: Interned<(Walk, u32, bool)>,
    /// What each was written as, which the run's state names.
    results: luminus_structures::Arena<Renamed>,
    /// One for each walk begun: its handle names the walk.
    walks: luminus_structures::Arena<()>,
}

/// A walk of the renamer: one renaming, by one reader, of one inversion.
type Walk = luminus_structures::Handle<()>;

/// A value met in a walk, where it was met (`Renamings::keys`): what the
/// run keeps what it was written as by.
#[derive(Clone, Copy, Debug, luminus_rules::Identity, luminus_rules::Datum)]
struct Met(luminus_structures::Handle<(Walk, u32, bool)>, Value);

impl Renamings {
    /// A walk begun, named new.
    fn walk(&self) -> Walk {
        self.walks.push(())
    }
}

/// Why a value was not renamed.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Unrenamed {
    /// A variable the inversion lacks, where it stands rigid.
    Escapes,
    /// The hole solved, met again.
    Occurs,
    /// A hole met that no term writes until one of these holes is told:
    /// it, the hole at the head of each value of its scope that is no
    /// variable, and each hole of an argument of its spine that holds one
    /// where that argument is not written.
    Waits(Blocked),
    /// A form the store that grows does not write yet, by its name: no
    /// fault of the program, so the rule for `Unify` counts it apart
    /// (`Unification::Unwritten`).
    Unwritable(&'static str),
    /// A hole met whose scope or spine names variables the inversion
    /// lacks: it is pruned first (`Unification::Prune`).
    Pruned(Prune),
}

/// A term written, or why none was.
pub(crate) type Renamed = Result<Term, Unrenamed>;

/// Whether the branch of `form` states what the rule, read as
/// `branching` says, leaves: its fields, and a hypothesis for each
/// equation left.
fn stated(form: luminus_terms::BranchForm<'_>, branching: luminus_checker::Branching) -> bool {
    branching.fields as usize == form.fields()
        && branching.equations.len() == form.names.len() - form.fields()
}

/// A `match` whose scrutinee's type the walk does not read where it is
/// written: a binder it opened past what the context gives.
const MATCH_UNTYPED: &str = "a `match` whose scrutinee's type is not read where it is written";

/// A `match` whose scrutinee, written, leaves other equations than its
/// branches state: an index of its type that is no variable, which the
/// name it was checked on had as one.
const MATCH_RESHAPED: &str =
    "a `match` whose scrutinee leaves other equations than its branches state";

/// A `match` written on the binding of a value that is none, whose
/// branch reads a local whose type held the name it was checked on: Lean
/// generalizes such a local with the discriminant.
const MATCH_DEPENDENT: &str = "a `match` whose locals depend on its scrutinee";

impl<'w, 'b> Unifying<'w, 'b> {
    /// This walk, one binder of the type `type_` further in.
    fn bound(self, type_: Value) -> Self {
        Unifying {
            walked: self
                .walked
                .map(|context| self.world.bind(context, type_, None)),
            ..self
        }
    }

    /// The inversion of `values`, the values of a hole's scope and then
    /// the arguments of its spine, read where `around` variables stand,
    /// for a solution of `solved`, but the places of its scope `left_out`
    /// says; none where the others are not distinct variables. O(n log n).
    pub(crate) fn invert(
        self,
        (values, left_out): (&[Value], &[bool]),
        around: u32,
        solved: Hole,
    ) -> Option<Inversion<'w>> {
        let store = self.store();
        let mut levels = Vec::with_capacity(values.len());
        let mut bound = Vec::new();
        let mut given = Vec::new();
        for (place, &value) in values.iter().enumerate() {
            // A join point's name is no value, so no solution names it.
            let joined = matches!(
                store.node_as_it_stands(value),
                Node::Waits {
                    head: Waiting::Head(Head::Join(_)),
                    ..
                }
            );
            if left_out.get(place) == Some(&true) {
                bound.push((place as u32, value));
                // Where the mention gives a place left out a variable, as a
                // binding's own variable is, the place is that variable too.
                if let Some(level) = store.level_as_it_stands(value) {
                    given.push((level, place as u32));
                }
                continue;
            }
            if joined {
                continue;
            }
            let level = store.level_as_it_stands(value)?;
            levels.push((level, place as u32));
        }
        levels.sort_unstable_by_key(|&(level, _)| level);
        if levels.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return None;
        }
        for (level, place) in given {
            if let Err(at) = levels.binary_search_by_key(&level, |&(level, _)| level) {
                levels.insert(at, (level, place));
            }
        }
        Some(Inversion {
            levels: self.region.freeze(&levels),
            bound: self.region.freeze(&bound),
            binders: values.len() as u32,
            around,
            solved,
            walk: self.renamings.walk(),
        })
    }

    /// `value` written under the binders of the solution `inversion` is
    /// for.
    #[waits]
    pub(crate) fn rename(self, value: Value, inversion: Inversion<'w>) -> Result<Renamed, Wrong> {
        self.renamed(value, self.walking(inversion), 0).await
    }

    /// `value` written under the binders of the solution `inversion` is
    /// for, each level where `fits` allows more than `same` made new: the
    /// most general solution of a hole met by `fits` (`widened_at`).
    #[waits]
    pub(crate) fn widened(self, value: Value, inversion: Inversion<'w>) -> Result<Renamed, Wrong> {
        self.widened_at(value, self.walking(inversion), 0).await
    }

    /// `inversion`, in a walk begun now: a walk is one renaming, by one
    /// reader, of one inversion under its binders.
    fn walking(self, inversion: Inversion<'w>) -> Inversion<'w> {
        Inversion {
            walk: self.renamings.walk(),
            ..inversion
        }
    }

    /// `value` written `inner` binders inside the solution, at a new level
    /// where `fits` compares it by its level (`convert.rs`, `heads`): a
    /// sort at a site of its own, a function type whose result is so
    /// written, and a `type` of another block mentioned at a site of its
    /// own. The site is the solved hole's (`GrowingTerms::told_site`), so
    /// a solution written again stands at the same levels; a walk reaches
    /// one such place at most, down the results of function types.
    /// Anything else is written as `renamed` writes it. A sort keeps its
    /// class, which no term leaves open.
    #[waits]
    fn widened_at(
        self,
        value: Value,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed, Wrong> {
        let opened = self.weak_head_where(value, Holes::Require).await?;
        let store = self.store();
        let written = self.world.growing();
        // A hole at the head: its most general solution follows the head it
        // is told, so the pair waits on it, and goes on through it once the
        // reading has it told. The hole solved, met, is no solution.
        if let Some(cell) = head_hole(store.node_as_it_stands(opened)) {
            if cell == inversion.solved {
                return Ok(Err(Unrenamed::Occurs));
            }
            return match self.opened(opened).await? {
                Some(through) => self.widened_at(through, inversion, inner).await,
                None => Ok(Err(Unrenamed::Waits(Blocked::met(
                    cell,
                    Array::new(),
                    self.world,
                )))),
            };
        }
        let (global, held, arguments) = match store.node_as_it_stands(opened) {
            Node::Sort { class, .. } => {
                let site = written.told_site(inversion.solved, None);
                return Ok(Ok(written.sort_at(class, Some(site))));
            }
            Node::FunctionType { kind, closure } => {
                return self
                    .binding(closure, kind.written(), inversion, inner, true)
                    .await;
            }
            Node::Rigid {
                global, arguments, ..
            } => match global.source {
                Source::Imported(held) if store.held(held).has_levels() => {
                    (global, held, arguments)
                }
                _ => return self.renamed(value, inversion, inner).await,
            },
            _ => return self.renamed(value, inversion, inner).await,
        };
        let former = matches!(
            self.declaration_whole(global).await?,
            Some((Declaration::Former { .. }, _))
        );
        let import = written.import(store.held(held), global.member);
        if !former {
            return self.renamed(value, inversion, inner).await;
        }
        let site = written.told_site(inversion.solved, Some(import));
        let mention = written.mention_at(Target::Imported(import), Some(site));
        Ok(match store.list(arguments) {
            [] => Ok(mention),
            arguments => match self.each(arguments, inversion, inner).await? {
                Ok(arguments) => Ok(written.application(mention, arguments.read(self.world))),
                Err(unrenamed) => Err(unrenamed),
            },
        })
    }

    /// `value` written `inner` binders inside the solution, as it stands,
    /// or, where that meets a conflict or a prune, unfolded at its head,
    /// no hole read: a call is written as the call, and a prune is taken
    /// only where nothing unfolding drops it. A hole met is written as
    /// `hole_met` says.
    #[waits]
    fn renamed(self, value: Value, inversion: Inversion<'w>, inner: u32) -> Result<Renamed, Wrong> {
        let met = self
            .renamings
            .keys
            .intern((inversion.walk, inner, self.folded));
        let key = luminus_rules::Erased::of(Met(met, value));
        if let Some(renamed) = self.world.renaming_kept(self.region, key) {
            let renamed: luminus_structures::Handle<Renamed> = renamed
                .read()
                .expect("what a renaming kept is the handle of what it was written as");
            return Ok(*self.renamings.results.get(renamed));
        }
        // A walk that waits on each hole it meets writes none, and writes
        // a variable a binding defines as its definition: a decider reads
        // what the name stands for (form C).
        let read = match self.reading.waiting {
            true => self.defined_through(value).await?,
            false => value,
        };
        let renamed = self.renamed_once(read, inversion, inner).await?;
        // Only what neither where the value stands nor a later telling
        // changes is kept: a value that cannot be written at all. What is
        // written, a wait and a prune follow where the value stands (a hole
        // told is read through at the head of a side) and what is told.
        if matches!(renamed, Err(Unrenamed::Escapes | Unrenamed::Occurs)) {
            let kept = self.renamings.results.push(renamed);
            self.world
                .renaming_keep(self.region, key, luminus_rules::Erased::of(kept));
        }
        Ok(renamed)
    }

    /// `renamed`, computed.
    #[waits]
    fn renamed_once(
        self,
        value: Value,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed, Wrong> {
        let written = self.renamed_as_it_stands(value, inversion, inner).await?;
        if self.folded {
            return Ok(written);
        }
        // Only what is rigid is said once the head is unfolded: what an
        // unfolding drops is no conflict and no prune. A value that waits
        // on a hole waits, as it stands, and is written as it stands once
        // the hole is told, as the source wrote it (Agda unfolds a `Def`
        // only where a rigid occurrence fails, `MetaVars/Occurs.hs`).
        if !matches!(
            written,
            Err(Unrenamed::Escapes | Unrenamed::Occurs | Unrenamed::Pruned(_))
        ) {
            return Ok(written);
        }
        let opened = self.weak_head_where(value, Holes::Require).await?;
        if !opened.identical(&value) {
            let unfolding = Unifying {
                unfolded: true,
                ..self
            };
            let again = unfolding.renamed(opened, inversion, inner).await?;
            // A call whose unfolding is stuck where no hole blocks it, on a
            // variable, is rigid (Agda, `hasBadRigid`, a neutral `Def`): a
            // prune met in it stands, though the unfolding cannot be
            // written.
            if let (Err(Unrenamed::Pruned(_)), Err(Unrenamed::Unwritable(_))) = (written, again) {
                return Ok(written);
            }
            return Ok(again);
        }
        Ok(written)
    }

    #[waits]
    fn renamed_as_it_stands(
        self,
        value: Value,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed, Wrong> {
        let store = self.store();
        let written = self.world.growing();
        Ok(Ok(match store.node_as_it_stands(value) {
            Node::Sort { class, level } => match self.sort_written(class, level) {
                Some(sort) => sort,
                None => return Ok(Err(Unrenamed::Unwritable(SORT))),
            },
            Node::FunctionType { kind, closure } | Node::Function { kind, closure } => {
                return self
                    .binding(closure, kind.written(), inversion, inner, false)
                    .await;
            }
            Node::TupleType(closure) => {
                return self
                    .binding(
                        closure,
                        Kinded::Is(luminus_terms::Kind::Runs),
                        inversion,
                        inner,
                        false,
                    )
                    .await;
            }
            Node::Tuple(fields) => {
                let fields = match self.each(store.list(fields), inversion, inner).await? {
                    Ok(fields) => fields,
                    Err(unrenamed) => return Ok(Err(unrenamed)),
                };
                written.tuple(fields.read(self.world))
            }
            Node::Rigid {
                global,
                instance,
                arguments,
            } => {
                let Some(mention) = self.mention_written(global, instance) else {
                    return Ok(Err(Unrenamed::Unwritable(MENTION)));
                };
                match store.list(arguments) {
                    [] => mention,
                    arguments => match self.each(arguments, inversion, inner).await? {
                        Ok(arguments) => written.application(mention, arguments.read(self.world)),
                        Err(unrenamed) => return Ok(Err(unrenamed)),
                    },
                }
            }
            Node::Waits {
                head: Waiting::Hole { hole: cell, scope },
                spine,
            } => return self.hole_met((cell, scope, spine), inversion, inner).await,
            Node::Waits { head, spine } => {
                let at = match head {
                    Waiting::Head(Head::Variable(level)) => {
                        match self.variable_written(level, inversion, inner)? {
                            Ok(term) => term,
                            Err(unrenamed) => return Ok(Err(unrenamed)),
                        }
                    }
                    Waiting::Head(Head::Global(global, instance)) => {
                        match self.mention_written(global, instance) {
                            Some(mention) => mention,
                            None => return Ok(Err(Unrenamed::Unwritable(MENTION))),
                        }
                    }
                    Waiting::Hole { .. } => unreachable!("a hole's head is written by `hole_met`"),
                    Waiting::KindHole {
                        hole: cell,
                        closure,
                    } => {
                        if cell == inversion.solved {
                            return Ok(Err(Unrenamed::Occurs));
                        }
                        match self
                            .binding(closure, Kinded::Waits(cell), inversion, inner, false)
                            .await?
                        {
                            Ok(term) => term,
                            Err(unrenamed) => return Ok(Err(unrenamed)),
                        }
                    }
                    Waiting::Head(Head::Cast(_)) => {
                        return Ok(Err(Unrenamed::Unwritable("a cast")));
                    }
                    // A join point's name is no value: it opens where it is
                    // called (`join_opened`), and is written as what it
                    // opens to. A loop's calls itself in a branch, which the
                    // walk reads folded and does not open again.
                    Waiting::Head(Head::Join(_)) => {
                        let opened = match self.folded {
                            true => value,
                            false => self.weak_head_where(value, Holes::Require).await?,
                        };
                        if opened.identical(&value) {
                            return Ok(Err(Unrenamed::Unwritable("a join point")));
                        }
                        let unfolding = Unifying {
                            unfolded: true,
                            ..self
                        };
                        return unfolding.renamed(opened, inversion, inner).await;
                    }
                    // The value keeps the closure of its form.
                    Waiting::Head(Head::Repeated(closure) | Head::Moved(closure)) => {
                        match self.form_written(closure, inversion, inner).await? {
                            Ok(term) => term,
                            Err(unrenamed) => return Ok(Err(unrenamed)),
                        }
                    }
                    Waiting::Head(Head::Decided(closure)) => {
                        match self.decided_written(closure, inversion, inner).await? {
                            Ok(term) => term,
                            Err(unrenamed) => return Ok(Err(unrenamed)),
                        }
                    }
                };
                return self
                    .applied_written((at, head), spine, inversion, inner)
                    .await;
            }
            Node::Natural { natural, magnitude } => {
                let Some(type_) = self.mention_written(natural, unsited(self.reader, natural))
                else {
                    return Ok(Err(Unrenamed::Unwritable(MENTION)));
                };
                written.number(type_, false, store.words(magnitude))
            }
            Node::Offset { natural, by, rest } => {
                let Some(type_) = self.mention_written(natural, unsited(self.reader, natural))
                else {
                    return Ok(Err(Unrenamed::Unwritable(MENTION)));
                };
                match self.renamed(rest, inversion, inner).await? {
                    Ok(rest) => written.offset(type_, store.words(by), rest),
                    Err(unrenamed) => return Ok(Err(unrenamed)),
                }
            }
            Node::Word {
                type_,
                negative,
                magnitude,
            } => match self.renamed(type_, inversion, inner).await? {
                Ok(type_) => written.number(type_, negative, store.words(magnitude)),
                Err(unrenamed) => return Ok(Err(unrenamed)),
            },
            Node::Proof { .. } => {
                return Ok(Err(Unrenamed::Unwritable(
                    "a proof the checker is not shown",
                )));
            }
            Node::Ap { .. } => return Ok(Err(Unrenamed::Unwritable("`ap`"))),
            Node::Family(_) => return Ok(Err(Unrenamed::Unwritable("a family"))),
            Node::Allocated { .. } => {
                return Ok(Err(Unrenamed::Unwritable("what an allocation made")));
            }
        }))
    }

    /// The `decided` term `closure` holds, written as it is: its goal,
    /// closed, read and written, and its certificate, which reads the
    /// goal's binders (`luminus_checker`, `features/decided.rs`). Being
    /// closed, it reads nothing of the scope; its locals and hypotheses
    /// are the arguments of its spine, written as any are.
    #[waits]
    fn decided_written(
        self,
        closure: Closure,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed, Wrong> {
        let Form::Decided {
            locals,
            certificate,
            ..
        } = self.world.source(closure.source).form(closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        let goal = self.folded().decided_goal(closure).await?;
        Ok(match self.renamed(goal, inversion, inner).await? {
            Ok(goal) => Ok(self.world.growing().decided(goal, locals, certificate)),
            Err(unrenamed) => Err(unrenamed),
        })
    }

    /// The form of `closure`, an array of one item repeated, a cut or a
    /// mend, written: each of its parts read under the closure's
    /// environment, folded, and written.
    #[waits]
    fn form_written(
        self,
        closure: Closure,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed, Wrong> {
        let source = self.world.source(closure.source);
        let parts: &[Term] = match source.form(closure.term) {
            Form::Array {
                type_,
                cells,
                items,
                ..
            } => self.region.freeze(
                &[type_, cells]
                    .into_iter()
                    .chain(items.iter())
                    .collect::<Vec<Term>>(),
            ),
            Form::Cut { access, pieces } => self.region.freeze(&[access, pieces]),
            Form::Mend {
                type_,
                shell,
                pieces,
            } => self.region.freeze(
                &[type_, shell]
                    .into_iter()
                    .chain(pieces.iter())
                    .collect::<Vec<Term>>(),
            ),
            _ => return Err(Wrong::Malformed),
        };
        let mut values: Array<Value> = Array::new();
        for &term in parts {
            let value = self
                .folded()
                .evaluate(closure.source, closure.instance, closure.environment, term)
                .await?;
            values = values.with(value, self.world);
        }
        let written = match self.each(values.read(self.world), inversion, inner).await? {
            Ok(written) => written.read(self.world),
            Err(unrenamed) => return Ok(Err(unrenamed)),
        };
        let growing = self.world.growing();
        Ok(Ok(match source.form(closure.term) {
            Form::Array { repeated, .. } => {
                growing.array(written[0], written[1], &written[2..], repeated)
            }
            Form::Cut { .. } => growing.cut(written[0], written[1]),
            _ => growing.mend(written[0], written[1], &written[2..]),
        }))
    }

    /// Each of `values` renamed, in order, or the first reason one was
    /// not.
    #[waits]
    fn each(
        self,
        values: &'w [Value],
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Result<Array<Term>, Unrenamed>, Wrong> {
        let mut terms = Array::new();
        for &value in values {
            match self.renamed(value, inversion, inner).await? {
                Ok(term) => terms = terms.with(term, self.world),
                Err(unrenamed) => return Ok(Err(unrenamed)),
            }
        }
        Ok(Ok(terms))
    }

    /// The form of `closure`, a function type, a function or a tuple
    /// type, of `kind`, written: each binder's type and default read under
    /// new variables for the binders before it, and what stands inside
    /// under one for each, `widened` where `widened` says.
    #[waits]
    fn binding(
        self,
        closure: Closure,
        kind: Kinded<Hole>,
        inversion: Inversion<'w>,
        inner: u32,
        widened: bool,
    ) -> Result<Renamed, Wrong> {
        let store = self.store();
        let written = self.world.growing();
        let source = self.world.source(closure.source);
        let (binders, inside) = match source.form(closure.term) {
            Form::FunctionType {
                binders, result, ..
            } => (binders, Some(result)),
            Form::Function { binders, body, .. } => (binders, Some(body)),
            Form::TupleType { binders } => (binders, None),
            _ => return Err(Wrong::Malformed),
        };
        let mut environment = closure.environment;
        let mut renamed: Array<Binder> = Array::new();
        let mut walk = self;
        for position in 0..binders.len() {
            let binder = binders.get(position);
            let under = inner + position as u32;
            let type_value = self
                .folded()
                .evaluate(closure.source, closure.instance, environment, binder.type_)
                .await?;
            let type_ = match walk.renamed(type_value, inversion, under).await? {
                Ok(type_) => type_,
                Err(unrenamed) => return Ok(Err(unrenamed)),
            };
            let default = match binder.default {
                Default::Given(default) => {
                    let value = self
                        .folded()
                        .evaluate(closure.source, closure.instance, environment, default)
                        .await?;
                    match walk.renamed(value, inversion, under).await? {
                        Ok(default) => Default::Given(default),
                        Err(unrenamed) => return Ok(Err(unrenamed)),
                    }
                }
                other => other,
            };
            let binder = Binder {
                type_,
                name: binder.name.map(|name| written.name(source.text(name))),
                default,
                ..binder
            };
            renamed = renamed.with(binder, self.world);
            environment = store.push(environment, store.variable(inversion.around + under));
            walk = walk.bound(type_value);
        }
        let inner = inner + binders.len() as u32;
        let inside = match inside {
            Some(inside) => {
                let value = self
                    .folded()
                    .evaluate(closure.source, closure.instance, environment, inside)
                    .await?;
                let inside = match widened {
                    true => walk.widened_at(value, inversion, inner).await?,
                    false => walk.renamed(value, inversion, inner).await?,
                };
                match inside {
                    Ok(inside) => Some(inside),
                    Err(unrenamed) => return Ok(Err(unrenamed)),
                }
            }
            None => None,
        };
        let renamed = renamed.read(self.world);
        Ok(Ok(match (source.form(closure.term), inside) {
            (Form::FunctionType { .. }, Some(result)) => {
                written.function_type(kind, renamed, result)
            }
            (Form::Function { .. }, Some(body)) => written.function(kind, renamed, body),
            _ => written.tuple_type(renamed),
        }))
    }

    /// The variable at `level` written `inner` binders inside the
    /// solution.
    fn variable_written(
        self,
        level: u32,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed, Wrong> {
        Ok(match binder_of(level, inversion, inner) {
            Some(binder) => {
                let depth = inversion.binders + inner;
                Ok(written(
                    self.world.growing().variable(depth, depth - 1 - binder),
                )?)
            }
            None => Err(Unrenamed::Escapes),
        })
    }

    /// `scrutinee`, written, taken apart by the `match` whose whole form
    /// `closure` holds, `inner` binders inside the solution: its motive,
    /// each branch, its default and what it respects written as `binding`
    /// writes a closure, each name a new variable. A `match` checked on a
    /// name that stands here for a value the rule reads another way is
    /// written on the binding the language's rule makes of that value
    /// (`bound_written`); `bound` says it is that binding's `match`.
    #[waits]
    fn match_written(
        self,
        (scrutinee, scrutinee_value): (Term, Value),
        closure: Closure,
        inversion: Inversion<'w>,
        (inner, bound): (u32, bool),
    ) -> Result<Renamed, Wrong> {
        let source = self.world.source(closure.source);
        let Form::Match {
            scrutinee: checked_on,
            motive,
            branches,
            default,
            respects,
        } = source.form(closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        let Some(context) = self.walked else {
            return Ok(Err(Unrenamed::Unwritable(MATCH_UNTYPED)));
        };
        let reader = self.reader.in_context(context);
        let Some((scrutinee_type, branchings)) = branchings(reader, scrutinee_value).await? else {
            return Ok(Err(Unrenamed::Unwritable(MATCH_UNTYPED)));
        };
        // The language's rule read on the scrutinee as it is written: each
        // branch states the equations it leaves, as its form does. Where
        // it does not, and the `match` was checked on a name, the name
        // stands here for a value the rule reads another way, as no name:
        // it is written on the binding of that value.
        let stated_all = branches.iter().all(|(number, branch)| {
            branchings
                .get(number as usize)
                .is_some_and(|branching| stated(source.branch_form(branch), *branching))
        });
        if !stated_all && !bound && matches!(source.form(checked_on), Form::Variable(_)) {
            return self
                .bound_written(
                    (scrutinee, scrutinee_value, scrutinee_type),
                    closure,
                    inversion,
                    inner,
                )
                .await;
        }
        if !stated_all {
            return Ok(Err(Unrenamed::Unwritable(MATCH_RESHAPED)));
        }
        let motive_walked = (source.branch_form(motive).names.len() == 1)
            .then(|| self.world.bind(context, scrutinee_type, None));
        let motive = match self
            .branch_written(closure, motive, inversion, (inner, motive_walked))
            .await?
        {
            Ok(motive) => motive,
            Err(unrenamed) => return Ok(Err(unrenamed)),
        };
        let numbered = self
            .region
            .freeze(&branches.iter().collect::<Vec<(u32, Branch)>>());
        let mut written: Array<(u32, Branch)> = Array::new();
        for index in indices(0..numbered.len()) {
            let (number, branch) = numbered[index];
            let walked = Some(branchings[number as usize].context);
            match self
                .branch_written(closure, branch, inversion, (inner, walked))
                .await?
            {
                Ok(branch) => written = written.with((number, branch), self.world),
                Err(unrenamed) => return Ok(Err(unrenamed)),
            }
        }
        let mut others: [Option<Branch>; 2] = [None, None];
        for (index, branch) in [(0, default), (1, respects)] {
            if let Some(branch) = branch {
                match self
                    .branch_written(closure, branch, inversion, (inner, None))
                    .await?
                {
                    Ok(branch) => others[index] = Some(branch),
                    Err(unrenamed) => return Ok(Err(unrenamed)),
                }
            }
        }
        Ok(Ok(self.world.growing().match_(
            scrutinee,
            motive,
            written.read(self.world),
            others[0],
            others[1],
        )))
    }

    /// A `match` checked on a name, met where the name stands for
    /// `scrutinee`, a value the rule reads another way (one that is no
    /// variable, or a name a binding defines), of the type `type_`, `inner`
    /// binders inside the solution: the binding with no name the
    /// language's rule makes of a scrutinee that is no name, whose value
    /// is `scrutinee` and which a branch reads as its constructor
    /// (`language/syntax.md`, Refinement), written as a function of one
    /// binder applied to it, `(function (x: T) { match x … })(e)`. The
    /// binder is a variable with no definition, which the rule refines as
    /// it refined the name checked, and the closure reads it where it read
    /// the name: so the `match` is written as it was checked. Lean writes
    /// a `match` as its matcher applied to the discriminants, and Agda a
    /// `with` as an auxiliary applied to the expression, for this reason.
    #[waits]
    fn bound_written(
        self,
        (scrutinee, scrutinee_value, type_): (Term, Value, Value),
        closure: Closure,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed, Wrong> {
        let growing = self.world.growing();
        let level = inversion.around + inner;
        let bound_value = self.store().variable(level);
        let abstracted = self.abstracted(closure, (scrutinee_value, bound_value));
        if self.depends_on(abstracted.environment, (scrutinee_value, bound_value)) {
            return Ok(Err(Unrenamed::Unwritable(MATCH_DEPENDENT)));
        }
        let type_written = match self.renamed(type_, inversion, inner).await? {
            Ok(type_written) => type_written,
            Err(unrenamed) => return Ok(Err(unrenamed)),
        };
        let depth = inversion.binders + inner + 1;
        let bound = written(growing.variable(depth, 0))?;
        let matched = match self
            .bound(type_)
            .match_written(
                (bound, bound_value),
                abstracted,
                inversion,
                (inner + 1, true),
            )
            .await?
        {
            Ok(matched) => matched,
            Err(unrenamed) => return Ok(Err(unrenamed)),
        };
        let binder = Binder {
            type_: type_written,
            name: None,
            mark: None,
            constant: false,
            default: Default::Written,
        };
        let function = growing.function(Kind::Runs, &[binder], matched);
        Ok(Ok(growing.application(function, &[scrutinee])))
    }

    /// The branch `branch` of the `match` `closure` holds, `inner` binders
    /// inside the solution: each name a new variable, the type of each
    /// hypothesis and the body evaluated under those before it and renamed,
    /// walked in `walked`, the context with its fields bound, where it is
    /// known.
    #[waits]
    fn branch_written(
        self,
        closure: Closure,
        branch: Branch,
        inversion: Inversion<'w>,
        (inner, walked): (u32, Option<Context>),
    ) -> Result<Result<Branch, Unrenamed>, Wrong> {
        let mut walk = Unifying { walked, ..self };
        let store = self.store();
        let source = self.world.source(closure.source);
        let written = self.world.growing();
        let form = source.branch_form(branch);
        let fields = form.fields();
        let mut environment = closure.environment;
        let mut hypotheses: Array<Term> = Array::new();
        for position in indices(0..form.names.len()) {
            let under = inner + position as u32;
            if position >= fields {
                let type_ = self
                    .folded()
                    .evaluate(
                        closure.source,
                        closure.instance,
                        environment,
                        form.hypotheses.get(position - fields),
                    )
                    .await?;
                match walk.renamed(type_, inversion, under).await? {
                    Ok(type_) => hypotheses = hypotheses.with(type_, self.world),
                    Err(unrenamed) => return Ok(Err(unrenamed)),
                }
                walk = walk.bound(type_);
            }
            environment = store.push(environment, store.variable(inversion.around + under));
        }
        let named = form.names.len();
        let body = self
            .folded()
            .evaluate(closure.source, closure.instance, environment, form.body)
            .await?;
        let body = match walk.renamed(body, inversion, inner + named as u32).await? {
            Ok(body) => body,
            Err(unrenamed) => return Ok(Err(unrenamed)),
        };
        let names: Vec<Option<luminus_terms::Name>> = (0..named)
            .map(|index| {
                form.names
                    .get(index)
                    .map(|name| written.name(source.text(name)))
            })
            .collect();
        Ok(Ok(written.branch(
            &names,
            hypotheses.read(self.world),
            body,
        )))
    }

    /// The `match` `closure` holds, each entry of its environment that is
    /// `scrutinee` read as `bound`: the name it was checked on, and any
    /// other name that stands for the same value, which is one handle
    /// (values are interned by shape). A hole an entry waits on was made
    /// where those names stood, so its scope is read the same way.
    /// O(the environment, and the scopes of those holes).
    fn abstracted(self, closure: Closure, (scrutinee, bound): (Value, Value)) -> Closure {
        Closure {
            environment: self.abstracted_in(closure.environment, (scrutinee, bound)),
            ..closure
        }
    }

    /// `environment`, each entry that is `scrutinee` read as `bound`, and
    /// so each entry of the scope of a hole an entry waits on. A hole
    /// deeper in is read as it is, and `depends_on` sees it.
    fn abstracted_in(
        self,
        environment: Environment,
        (scrutinee, bound): (Value, Value),
    ) -> Environment {
        let store = self.store();
        let replaced = |environment: Environment| {
            let mut abstracted = Environment::EMPTY;
            for value in store.environment_values(environment) {
                let value = match value.identical(&scrutinee) {
                    true => bound,
                    false => value,
                };
                abstracted = store.push(abstracted, value);
            }
            abstracted
        };
        let mut abstracted = Environment::EMPTY;
        for value in store.environment_values(environment) {
            let value = match store.node_as_it_stands(value) {
                _ if value.identical(&scrutinee) => bound,
                Node::Waits {
                    head: Waiting::Hole { hole, scope },
                    spine,
                } => store.value(Node::Waits {
                    head: Waiting::Hole {
                        hole,
                        scope: replaced(scope),
                    },
                    spine,
                }),
                _ => value,
            };
            abstracted = store.push(abstracted, value);
        }
        abstracted
    }

    /// Whether a local of `environment` still reads `scrutinee` once the
    /// entries that were it read the binding, `bound`: it holds it, or it is a
    /// variable of the walk whose type does. Such a local had a type that
    /// held the name checked, which a branch read refined and nothing
    /// refines now: Lean generalizes it with the discriminant. O(the
    /// nodes reached, and the context).
    fn depends_on(self, environment: Environment, (scrutinee, bound): (Value, Value)) -> bool {
        let Some(context) = self.walked else {
            return true;
        };
        let store = self.store();
        let mut variables = Vec::new();
        if store
            .environment_values(environment)
            .into_iter()
            .filter(|value| !value.identical(&bound))
            .any(|value| store.holds(value, scrutinee, &mut variables))
        {
            return true;
        }
        let types = self.world.types_of(context);
        variables.iter().any(|&level| {
            types
                .get(level as usize)
                .is_none_or(|&type_| store.holds(type_, scrutinee, &mut Vec::new()))
        })
    }

    /// `at`, `head` written, applied to the eliminations of `spine`
    /// renamed.
    #[waits]
    fn applied_written(
        self,
        (mut at, head): (Term, Waiting),
        spine: Spine,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed, Wrong> {
        let store = self.store();
        let written = self.world.growing();
        let eliminations = self.region.freeze(&store.eliminations(spine));
        // The value `at` writes: `head` with the eliminations before.
        let mut before = Spine::NONE;
        for &elimination in eliminations {
            let value = store.value(Node::Waits {
                head,
                spine: before,
            });
            before = store.extend(before, elimination);
            at = match elimination {
                Elimination::Apply(arguments) => {
                    match self.each(store.list(arguments), inversion, inner).await? {
                        Ok(arguments) => written.application(at, arguments.read(self.world)),
                        Err(unrenamed) => return Ok(Err(unrenamed)),
                    }
                }
                Elimination::Project(field) => written.projection(at, field),
                Elimination::Match(closure) => {
                    let writing = Unifying {
                        folded: self.folded || self.unfolded,
                        ..self
                    };
                    match writing
                        .match_written((at, value), closure, inversion, (inner, false))
                        .await?
                    {
                        Ok(taken) => taken,
                        Err(unrenamed) => return Ok(Err(unrenamed)),
                    }
                }
                Elimination::Take(_) => {
                    return Ok(Err(Unrenamed::Unwritable(
                        "an elimination by a statement that takes a value apart",
                    )));
                }
                Elimination::Field { type_, field } => {
                    match self.renamed(type_, inversion, inner).await? {
                        Ok(type_) => written.field(at, type_, field),
                        Err(unrenamed) => return Ok(Err(unrenamed)),
                    }
                }
            };
        }
        Ok(Ok(at))
    }

    /// The value that waits on the hole `cell`, whose scope has the values
    /// `scope`, with the eliminations `spine`, written `inner` binders
    /// inside the solution: its mention by the inversion, applied to its
    /// spine. A hole told whose mention cannot be written so is read
    /// through. Else, where the inversion lacks variables of its scope, or
    /// an argument of a spine of one application holds rigidly a variable
    /// it lacks, the hole is pruned (`Unrenamed::Pruned`). Where an
    /// argument of its spine is not written only for a hole it holds, or
    /// for the hole solved met in it, the hole met may still drop that
    /// argument, and the argument's holes may still reduce: nothing is
    /// pruned or refused, and the pair waits on the hole met and those
    /// (Agda prunes no argument that could still reduce:
    /// `MetaVars/Occurs.hs`, issue 1147).
    #[waits]
    fn hole_met(
        self,
        (cell, scope, spine): (Hole, Environment, Spine),
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed, Wrong> {
        if cell == inversion.solved {
            return Ok(Err(Unrenamed::Occurs));
        }
        // A walk that waits on each hole it meets writes none: it reads it
        // through once told.
        if self.reading.waiting
            && let Some(opened) = self
                .opened_hole((cell, scope, spine), self.folded())
                .await?
        {
            return self.renamed(opened, inversion, inner).await;
        }
        let depth = inversion.binders + inner;
        let held = scope;
        let scope = self.scope_through(scope).await?;
        let told = self.reading.told(cell);
        // What a branch taught is written of the final values of the holes
        // it holds: a hole met is read through once told, and never written
        // as its mention or pruned, so the trial follows from what holds at
        // the last stage alone.
        if self.taught && !told {
            return Ok(Err(Unrenamed::Waits(self.waiting_on(cell, scope))));
        }
        let written_spine = match self.scope_kept((held, scope), inversion, inner) {
            None => Err(Unrenamed::Waits(self.waiting_on(cell, scope))),
            Some((scope_kept, indices)) => {
                let mention = written(self.world.growing().unknown(depth, cell, indices))?;
                let head = Waiting::Hole { hole: cell, scope };
                let spined = self
                    .spine_written((mention, head), spine, inversion, inner)
                    .await?;
                let spine_kept: &[bool] = match spined {
                    Spined::Kept(kept) => kept,
                    _ => &[],
                };
                // A hole the run cannot prune is waited on.
                let waited = self.reading.waited.contains(&cell);
                match (
                    Pruning::dropping(cell, scope_kept.into(), spine_kept.into()),
                    spined,
                ) {
                    (_, Spined::Unwritable(form)) => Err(Unrenamed::Unwritable(form)),
                    (Some(_), _) if waited => Err(Unrenamed::Waits(self.waiting_on(cell, scope))),
                    (Some(pruning), _) => Err(Unrenamed::Pruned(self.prune(pruning))),
                    (None, Spined::Written(term)) => return Ok(Ok(term)),
                    (None, Spined::Waits(waits)) => Err(Unrenamed::Waits(
                        self.waiting_on(cell, scope).then(waits, self.world),
                    )),
                    (None, Spined::Kept(_)) => unreachable!("a spine kept whole is written"),
                }
            }
        };
        // Where its mention is not written, a hole is read through only
        // where the pair waits on it and the reading has it told: the pair
        // goes on through it. A hole is pruned whether it is told or not,
        // and what it was told meets the hole it is pruned to as an
        // equation; once the run has pruned it, it reads as the run told
        // it, the hole it was pruned to. In the trial of what a branch
        // taught, a hole told is read through.
        let through = match written_spine {
            Err(Unrenamed::Waits(_)) => told,
            Err(Unrenamed::Pruned(_)) => {
                (self.taught && told) || self.reading.filled(cell).is_some()
            }
            _ => false,
        };
        if through
            && let Some(opened) = self
                .opened_hole((cell, scope, spine), self.folded())
                .await?
        {
            return self.renamed(opened, inversion, inner).await;
        }
        Ok(written_spine)
    }

    /// Whether each variable of the hole's scope `scope`, its told holes
    /// read through, is kept by the inversion, and the index each kept is
    /// written as. A place whose value is no variable is kept where the
    /// scope as it is held, `held`, holds there the value of a place the
    /// inversion leaves out, a binding the solution's scope binds too, as
    /// Lean's `checkAssignment` reads a let-variable; none where another
    /// is no variable, or waits on a hole at its head: the pair waits on
    /// that hole (`waiting_on`), and such a value is never taken as bound
    /// for want of a value. O(the scope, each a search of the inversion).
    fn scope_kept(
        self,
        (held, scope): (Environment, Environment),
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Option<(&'w [bool], &'w [u32])> {
        let store = self.store();
        let depth = inversion.binders + inner;
        let mut kept = Vec::new();
        let mut indices = Vec::new();
        let mut held_values: Option<Vec<Value>> = None;
        for (place, value) in store.environment_values(scope).into_iter().enumerate() {
            let binder = match store.level_as_it_stands(value) {
                Some(level) => binder_of(level, inversion, inner),
                None if head_hole(store.node_as_it_stands(value)).is_some() => return None,
                None => {
                    let held = held_values.get_or_insert_with(|| store.environment_values(held));
                    bound_place(place, held.get(place)?, inversion)?
                }
            };
            kept.push(binder.is_some());
            indices.extend(binder.map(|binder| depth - 1 - binder));
        }
        Some((self.region.freeze(&kept), self.region.freeze(&indices)))
    }

    /// `mention`, the mention of a hole met, applied to its spine `spine`
    /// renamed; or which arguments of a spine of one application to keep,
    /// where one holds rigidly a variable the inversion lacks; or the holes
    /// to wait on, where an argument is not written for a hole it holds
    /// or for the hole solved, or any elimination of another spine is not
    /// written for a reason no unfolding of the hole met is bound to keep.
    #[waits]
    fn spine_written(
        self,
        (mention, head): (Term, Waiting),
        spine: Spine,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Spined<'w>, Wrong> {
        let store = self.store();
        let eliminations = self.region.freeze(&store.eliminations(spine));
        // An elimination that reads the hole's value, a `match` or what
        // takes it apart, reduces once the hole is told: the pair waits on
        // it, as a call stuck on it unfolded is.
        if eliminations.iter().any(|elimination| {
            !matches!(elimination, Elimination::Apply(_) | Elimination::Project(_))
        }) {
            return Ok(Spined::Waits(Blocked::default()));
        }
        let [Elimination::Apply(arguments)] = eliminations[..] else {
            return Ok(
                match self
                    .applied_written((mention, head), spine, inversion, inner)
                    .await?
                {
                    Ok(term) => Spined::Written(term),
                    Err(Unrenamed::Unwritable(form)) => Spined::Unwritable(form),
                    Err(Unrenamed::Waits(holes)) => Spined::Waits(holes),
                    Err(Unrenamed::Pruned(prune)) => Spined::Waits(Blocked::met(
                        self.prunings.get(prune.0).hole(),
                        Array::new(),
                        self.world,
                    )),
                    Err(Unrenamed::Escapes | Unrenamed::Occurs) => {
                        Spined::Waits(Blocked::default())
                    }
                },
            );
        };
        let arguments = store.list(arguments);
        let mut terms = Array::new();
        let mut kept = Array::new();
        let mut waits: Option<Blocked> = None;
        for &argument in arguments {
            let mut keeps = true;
            match self.renamed(argument, inversion, inner).await? {
                Ok(term) => terms = terms.with(term, self.world),
                Err(Unrenamed::Unwritable(form)) => return Ok(Spined::Unwritable(form)),
                // A variable the inversion lacks, met where nothing around
                // it can reduce: no solution of the hole met reads the
                // argument.
                Err(Unrenamed::Escapes) => keeps = false,
                Err(Unrenamed::Waits(holes)) => {
                    waits = Some(waits.unwrap_or_default().then(holes, self.world));
                }
                Err(Unrenamed::Pruned(prune)) => {
                    let hole = self.prunings.get(prune.0).hole();
                    let met = Blocked::met(hole, Array::new(), self.world);
                    waits = Some(waits.unwrap_or_default().then(met, self.world));
                }
                Err(Unrenamed::Occurs) => waits = Some(waits.unwrap_or_default()),
            }
            kept = kept.with(keeps, self.world);
        }
        let kept = kept.read(self.world);
        if !kept.iter().all(|&keeps| keeps) {
            return Ok(Spined::Kept(kept));
        }
        Ok(match waits {
            Some(waits) => Spined::Waits(waits),
            None => Spined::Written(
                self.world
                    .growing()
                    .application(mention, terms.read(self.world)),
            ),
        })
    }

    /// The holes a hole met with the values `scope` of its scope waits
    /// on: it, and the hole at the head of each of those values that is
    /// no variable.
    fn waiting_on(self, cell: Hole, scope: Environment) -> Blocked {
        let values = self.store().environment_values(scope);
        Blocked::met(cell, self.heads(&values), self.world)
    }

    /// The hole at the head of each of `values` that is no variable.
    fn heads(self, values: &[Value]) -> Array<Hole> {
        let store = self.store();
        let mut holes = Array::new();
        for &value in values {
            if let Node::Waits {
                head: Waiting::Hole { hole: cell, .. } | Waiting::KindHole { hole: cell, .. },
                ..
            } = store.node_as_it_stands(value)
            {
                holes = holes.with(cell, self.world);
            }
        }
        holes
    }

    /// `value` opened one step where the hole at its head is told in the
    /// reading: by what the run told it, where the run filled it, else
    /// read through; none where its head is no such hole.
    #[waits]
    fn opened(self, value: Value) -> Result<Option<Value>, Wrong> {
        match self.store().node_as_it_stands(value) {
            Node::Waits {
                head: Waiting::Hole { hole: cell, scope },
                spine,
            } => self.opened_hole((cell, scope, spine), self.reader).await,
            Node::Waits {
                head:
                    Waiting::KindHole {
                        hole: cell,
                        closure,
                    },
                spine,
            } if self.reading.told(cell) => Ok(Some(self.kind_opened(cell, closure, spine).await?)),
            _ => Ok(None),
        }
    }

    /// `value` opened one step where the hole at its head is told and its
    /// rule decides it (`opened`).
    #[waits]
    fn opened_decided(self, value: Value) -> Result<Option<Value>, Wrong> {
        let Some(cell) = head_hole(self.store().node_as_it_stands(value)) else {
            return Ok(None);
        };
        if !self.decided(cell) {
            return Ok(None);
        }
        self.opened(value).await
    }

    /// The value that waits on the hole `cell`, with the values `scope` of
    /// its scope and the eliminations `spine`, opened where the reading has
    /// it told: by what the run told it, where the run filled it, so the
    /// run reads its own solution, else read through its imitation. A hole
    /// the run told it is that hole, with the values of the same scope.
    /// `reader` reads the hole's term and its spine: the walk's own
    /// reading is folded (`hole_met`), so a call the term holds stays the
    /// call, and the walk opens it only where it cannot write it.
    #[waits]
    fn opened_hole(
        self,
        (cell, scope, spine): (Hole, Environment, Spine),
        reader: Reader<'w, 'b>,
    ) -> Result<Option<Value>, Wrong> {
        if !self.reading.told(cell) {
            return Ok(None);
        }
        let filled = match self
            .reading
            .filled(cell)
            .map(|solved| self.world.solution(solved))
        {
            Some(SolutionNode::Scoped(term, _)) => {
                reader
                    .evaluate(Source::Written, Instance::OWN, scope, term)
                    .await?
            }
            Some(SolutionNode::Hole(told)) => self.store().value(Node::Waits {
                head: Waiting::Hole { hole: told, scope },
                spine: Spine::NONE,
            }),
            _ => return Ok(Some(reader.hole_opened(cell, scope, spine).await?)),
        };
        Ok(Some(reader.eliminated(filled, spine).await?))
    }

    /// Whether the hole `cell` is decided by its rule alone: never solved
    /// or pruned, but waited on and read through once it has a head.
    fn decided(self, cell: Hole) -> bool {
        cell.decided().is_some()
    }
}

/// The kind hole of a pair met by what has a kind: a function type or a
/// function whose kind waits on it, against a function type or a
/// function, and the kind of that one.
fn kind_met(left: Node, right: Node) -> Option<(Hole, FunctionKind)> {
    match (left, right) {
        (
            Node::Waits {
                head: Waiting::KindHole { hole: cell, .. },
                ..
            },
            Node::FunctionType { kind, .. } | Node::Function { kind, .. },
        )
        | (
            Node::FunctionType { kind, .. } | Node::Function { kind, .. },
            Node::Waits {
                head: Waiting::KindHole { hole: cell, .. },
                ..
            },
        ) => Some((cell, kind)),
        _ => None,
    }
}

/// The hole at the head of `node`, where it waits on one.
fn head_hole(node: Node) -> Option<Hole> {
    match node {
        Node::Waits {
            head: Waiting::Hole { hole: cell, .. } | Waiting::KindHole { hole: cell, .. },
            ..
        } => Some(cell),
        _ => None,
    }
}

/// What the spine of a hole met writes (`spine_written`).
#[derive(Clone, Copy)]
enum Spined<'w> {
    Written(Term),
    /// Which arguments of its one application to keep: some argument holds
    /// rigidly a variable the inversion lacks.
    Kept(&'w [bool]),
    Waits(Blocked),
    Unwritable(&'static str),
}

/// The scope of the hole `prune` makes, and its type: the variables of
/// the pruned hole's scope it keeps, then those of the binders of its
/// type's spine it keeps, each of the type of the variable it keeps
/// renamed over the variables kept before it; its type the result of the
/// pruned hole's type, `type_`, written at the pruned hole's scope,
/// renamed over all it keeps. None where a type kept names a variable not
/// kept: no hole can be made over those variables. What the branches
/// around knew of a variable kept is kept with it, renamed over the
/// variables kept, where it names only those. Time: O(the variables
/// kept and the refinements, each an inversion and a rename).
#[waits]
pub(crate) fn pruned_scope<'w, 'b>(
    (prune, reading): (Prune, HolesRead<'w>),
    (scope, type_): (Scope, Option<Term>),
    world: &'w Elaborating<'b>,
) -> Result<Option<(Scope, Option<Term>)>, luminus_rules::Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(scope);
    let unifying = Unifying {
        reader: Reader::of(checker, under).in_run(region().await),
        prunings: &world.prunings,
        described: &world.described,
        renamings: &world.renamings,
        taught: false,
        reading,
        unfolded: false,
        folded: false,
        walked: None,
    };
    let pruned = passed(unifying.pruned_of(prune, type_).await)?;
    let pruned = pruned.map_err(|wrong| checker.member_fault(member, wrong))?;
    Ok(pruned.map(|(context, type_)| (checker.scope_under(scope, context), type_)))
}

impl<'w, 'b> Unifying<'w, 'b> {
    #[waits]
    fn pruned_of(
        self,
        prune: Prune,
        type_: Option<Term>,
    ) -> Result<Option<(Context, Option<Term>)>, Wrong> {
        let world = self.world;
        let store = self.store();
        let pruning: &'w Pruning = self.prunings.get(prune.0);
        let written = world.source(Source::Written);
        // The pruned hole's context, with a variable for each binder of
        // its type's spine, and the result of its type there.
        let mut context = self.context;
        let mut result = type_;
        if !pruning.spine().is_empty() {
            let Some(Form::FunctionType {
                binders,
                result: inside,
                ..
            }) = type_.map(|type_| written.form(type_))
            else {
                return Err(Wrong::Malformed);
            };
            if binders.len() != pruning.spine().len() {
                return Err(Wrong::Malformed);
            }
            for position in 0..binders.len() {
                let binder = binders.get(position);
                let value = self
                    .evaluate(
                        Source::Written,
                        Instance::OWN,
                        world.environment(context),
                        binder.type_,
                    )
                    .await?;
                context = world.bind(context, value, None);
            }
            result = Some(inside);
        }
        let around = world.depth(context);
        let result = match result {
            Some(result) => Some(
                self.evaluate(
                    Source::Written,
                    Instance::OWN,
                    world.environment(context),
                    result,
                )
                .await?,
            ),
            None => None,
        };
        let kept = {
            let kept: Vec<Value> = pruning
                .scope()
                .iter()
                .chain(pruning.spine())
                .enumerate()
                .filter(|&(_, &kept)| kept)
                .map(|(level, _)| store.variable(level as u32))
                .collect();
            self.region.freeze(&kept)
        };
        let mut pruned = Context::EMPTY;
        for place in 0..kept.len() {
            let Some(level) = store.level_as_it_stands(kept[place]) else {
                return Err(Wrong::Malformed);
            };
            let type_ = world
                .type_of(context, around - 1 - level)
                .ok_or(Wrong::Malformed)?;
            let before = self
                .invert((&kept[..place], &[]), around, pruning.hole())
                .ok_or(Wrong::Malformed)?;
            let Ok(term) = self.rename(type_, before).await? else {
                return Ok(None);
            };
            let value = self
                .evaluate(
                    Source::Written,
                    Instance::OWN,
                    world.environment(pruned),
                    term,
                )
                .await?;
            pruned = world.bind(pruned, value, None);
        }
        let all = self
            .invert((kept, &[]), around, pruning.hole())
            .ok_or(Wrong::Malformed)?;
        // What the branches around knew of the variables kept, and the
        // definitions the bindings around give them, renamed over them,
        // outermost first, each learned as it was.
        let known = self
            .region
            .freeze(&store.refinement_values(self.refinements));
        let mut refinements = Refinements::NONE;
        for index in 0..known.len() {
            let (level, value, learned) = known[index];
            let Some(binder) = binder_of(level, all, 0) else {
                continue;
            };
            let Ok(term) = self.rename(value, all).await? else {
                continue;
            };
            let value = self
                .evaluate(
                    Source::Written,
                    Instance::OWN,
                    world.environment(pruned),
                    term,
                )
                .await?;
            refinements = store.learn(refinements, (binder, value, learned));
        }
        pruned = world.refine(pruned, refinements);
        let type_ = match result {
            Some(result) => match self.rename(result, all).await? {
                Ok(term) => Some(term),
                Err(_) => return Ok(None),
            },
            None => None,
        };
        Ok(Some((pruned, type_)))
    }
}

/// What the rule for `Unify` is to do with its pair, as the two sides read
/// at their weak heads, no hole read, say (`scratchpad/kernel-on-machine/design.md`,
/// The rule for `Unify`).
#[derive(Clone, Copy, Debug)]
pub enum Unification {
    /// The two sides are one value.
    Same,
    /// Tell `hole` a function over the `spine` binders its spine applies,
    /// whose body is `body`, written under the hole's scope and those
    /// binders; with no binder, `body` alone. A pair is read at the depth
    /// its comparison reached, where the context lacks the variables the
    /// comparison bound: the binders' types are those of the hole's type.
    Solve { hole: Hole, spine: u32, body: Term },
    /// Tell `hole`, which a function type's kind waits on, `kind`.
    Kind { hole: Hole, kind: Kind },
    /// Both sides have a head, as they read with the holes told
    /// read through: compare these two again (`unify_rigid`).
    Rigid(Value, Value),
    /// No rule fits until one of these holes is told: the flexible hole,
    /// and the hole at the head of each value of a scope or a spine that
    /// is no variable. Once any is told, the pair is read again with it
    /// read through.
    Waits(Blocked),
    /// The hole solved, `hole`, has no solution: a variable escapes, or it
    /// occurs in what it would be.
    Conflict { hole: Hole },
    /// What the hole solved would be holds this form, which the store that
    /// grows does not write yet: not built, so no verdict of the program.
    Unwritten(&'static str),
    /// The pair is read under a refinement the scope of `hole` lacks: what
    /// a branch taught, which decides the hole only where nothing else
    /// does (`language/syntax.md`, The motive and Unification). The pair
    /// waits on the hole, and a trial of the last stage solves it so
    /// (`Taught`).
    Taught { hole: Hole },
    /// A hole met with variables the inversion lacks, or one hole met with
    /// two spines, is pruned: once its performer makes the hole it is
    /// pruned to and fills it, the pair is read again with it filled.
    /// Where no hole can be made over the variables kept (`pruned_scope`),
    /// the pair waits on the pruned hole and on `flexible`, the hole
    /// solved, as `Waits` does.
    Prune { prune: Prune, flexible: Hole },
}

/// What a pair says as it stands (`Unifying::shaped`).
enum Shaped {
    Says(Unification),
    /// Two holes at the heads, neither made under the other: neither may
    /// be solved as the other, as a hole made under a branch's refinement
    /// would stand where the refinement is not. Neither is told the
    /// other's value either, which would tell the hole told second what
    /// the one told first was, a value that follows the order: the pair
    /// waits until both are told, and compares them.
    Meet([Hole; 2]),
}

/// A side whose head is a hole.
#[derive(Clone, Copy, Debug)]
struct Flexible {
    cell: Hole,
    scope: Environment,
    spine: Spine,
}

fn flexible(node: Node) -> Option<Flexible> {
    match node {
        Node::Waits {
            head: Waiting::Hole { hole: cell, scope },
            spine,
        } => Some(Flexible { cell, scope, spine }),
        _ => None,
    }
}

/// The hole at the head of each side of the pair `question` asks to be
/// one, as the comparison that asked met it, where it is one.
pub(crate) fn heads_as_met(question: Unify, world: &Elaborating<'_>) -> [Option<Hole>; 2] {
    let checker = &world.world;
    let store = Reader::of(checker, checker.unified(question)).store();
    let (left, right) = checker.unified_sides(question);
    [left, right].map(|side| match store.node_as_it_stands(side) {
        Node::Waits {
            head: Waiting::Hole { hole: cell, .. } | Waiting::KindHole { hole: cell, .. },
            ..
        } => Some(cell),
        _ => None,
    })
}

/// What the rule for `Unify` is to do with the pair `question` asks to
/// be one, the holes told read through: the run of
/// `unification_of` where the pair is read.
#[waits]
pub(crate) fn unification<'w, 'b>(
    question: Unify,
    (taught, reading): (bool, HolesRead<'w>),
    world: &'w Elaborating<'b>,
) -> Result<Step, luminus_rules::Refusal> {
    let checker = &world.world;
    let pair = checker.unified(question);
    let comparison = checker.unify_comparison(question);
    let reader = Reader::of(checker, pair).in_run(region().await);
    // The walk is typed where the pair reads only variables its context
    // gives: a comparison that bound past the context gave them no type.
    let walked = (checker.depth(reader.context) == reader.depth).then_some(reader.context);
    let unifying = Unifying {
        reader,
        prunings: &world.prunings,
        described: &world.described,
        renamings: &world.renamings,
        taught,
        reading,
        unfolded: false,
        folded: false,
        walked,
    };
    let sides = pair.subject().pair();
    let said = passed(unifying.unification_of(sides, comparison).await)?;
    said.map_err(|wrong| checker.member_fault(checker.unify_member(question), wrong))
}

/// What a step of the rule for `Unify` says: what to do with the pair
/// (`said`), and the holes the pair as it stands waits on where it went
/// on through told holes to say it (`standing`), empty where it did not.
/// Going on through a told hole compares with what it was told and tells
/// nothing in place of what the pair as it stands would tell once those
/// holes are told: the rule ends only once none of them is left.
#[derive(Clone, Copy, Debug)]
pub struct Step {
    pub said: Unification,
    pub standing: Array<Hole>,
}

impl<'w, 'b> Unifying<'w, 'b> {
    /// What the rule for `Unify` is to do with `left` and `right`. What it
    /// tells comes from the pair as it stands, every hole at a head taken
    /// as flexible, told or not (`shaped`): a hole solved that is told meets
    /// what it was told in its class, taken apart by the engine or compared
    /// by the language's equation. Only where nothing is told of the pair as it
    /// stands (`Unification::Waits`, `Unification::Taught`) does it go on
    /// through the holes at its heads that the reading has told, and then
    /// again from the pair so read; what the pair as it stands waits on is
    /// said beside (`Step`). Time: O(the nodes written, and the values read
    /// to write them), for each hole gone through.
    #[waits]
    fn unification_of(
        self,
        (left, right): (Value, Value),
        comparison: Comparison,
    ) -> Result<Step, Wrong> {
        let (mut left, mut right) = (left, right);
        let mut standing: Option<Array<Hole>> = None;
        loop {
            let said = match self.shaped((left, right), comparison).await? {
                Shaped::Says(said) => said,
                // Neither is told the other: the pair goes on through both
                // at once, and before that waits on each not told.
                Shaped::Meet(holes) => {
                    let untold: Vec<Hole> = holes
                        .into_iter()
                        .filter(|&hole| !self.reading.told(hole))
                        .collect();
                    if !untold.is_empty() {
                        return Ok(Step {
                            said: Unification::Waits(Blocked::at_heads(Array::of(
                                untold, self.world,
                            ))),
                            standing: standing.unwrap_or_default(),
                        });
                    }
                    Unification::Waits(Blocked::at_heads(Array::of(holes, self.world)))
                }
            };
            let standing_now = standing.unwrap_or_default();
            // A solution the store cannot write tells nothing of the pair
            // as it stands: the step goes on through its told holes, as
            // where it waits.
            if !matches!(
                said,
                Unification::Waits(_) | Unification::Taught { .. } | Unification::Unwritten(_)
            ) {
                return Ok(Step {
                    said,
                    standing: standing_now,
                });
            }
            // Where nothing can be written, a hole its rule decides is read
            // through, its one value; a hole another step solves is not, as
            // a value told to it would be copied with the levels and the
            // sites of its own place.
            let further = match said {
                Unification::Unwritten(_) => (
                    self.opened_decided(left).await?,
                    self.opened_decided(right).await?,
                ),
                _ => (self.opened(left).await?, self.opened(right).await?),
            };
            if matches!(further, (None, None)) {
                return Ok(Step {
                    said,
                    standing: standing_now,
                });
            }
            if standing.is_none()
                && let Unification::Waits(holes) = said
            {
                standing = Some(holes.holes());
            }
            left = further.0.unwrap_or(left);
            right = further.1.unwrap_or(right);
        }
    }

    /// What the pair `left`, `right` tells as it stands: no hole is read
    /// as told. A hole at a head the run cannot solve, decided by its
    /// node's form or filled by the run, is waited on. Of two holes the one
    /// whose scope is deeper is solved, the other where its spine is no
    /// pattern; of two neither made under the other, neither (`Shaped`).
    #[waits]
    fn shaped(
        self,
        (left, right): (Value, Value),
        comparison: Comparison,
    ) -> Result<Shaped, Wrong> {
        Ok(Shaped::Says(
            match self.shaped_as(left, right, comparison).await? {
                Ok(said) => said,
                Err(holes) => return Ok(Shaped::Meet(holes)),
            },
        ))
    }

    /// `shaped`, two holes neither made under the other given apart.
    #[waits]
    fn shaped_as(
        self,
        left: Value,
        right: Value,
        comparison: Comparison,
    ) -> Result<Result<Unification, [Hole; 2]>, Wrong> {
        if left.identical(&right) {
            return Ok(Ok(Unification::Same));
        }
        let store = self.store();
        let one = self.solvable(store.node_as_it_stands(left)).await;
        let other = self.solvable(store.node_as_it_stands(right)).await;
        // A kind hole met by a function or a function type is told its
        // kind (`kind_met`); met by anything else it says nothing of the
        // other side, and the pair waits on it.
        let met = kind_met(
            store.node_as_it_stands(left),
            store.node_as_it_stands(right),
        );
        let unsolved = |side: Value, solvable: Option<Flexible>| match solvable {
            None => head_hole(store.node_as_it_stands(side)).filter(|&cell| {
                self.reading.filled(cell).is_some() || met.is_none_or(|(hole, _)| hole != cell)
            }),
            Some(_) => None,
        };
        let mut waits = Array::new();
        for hole in [unsolved(left, one), unsolved(right, other)]
            .into_iter()
            .flatten()
        {
            waits = waits.with(hole, self.world);
        }
        let said = match (one, other) {
            (Some(one), Some(other)) if one.cell == other.cell => self.two_spines(one, other).await,
            (Some(one), Some(other)) => {
                // A hole is solved with another only where it is made
                // under it: a hole made under a branch's refinement, where
                // the other is not, is solved, and never the other way.
                let one_under = self.made_under(one.cell, other.cell).await;
                let other_under = self.made_under(other.cell, one.cell).await;
                let depth = |side: Flexible| store.length(side.scope);
                let (first, second) = match (one_under, other_under) {
                    (true, false) => ((one, right), None),
                    (false, true) => ((other, left), None),
                    (false, false) => return Ok(Err([one.cell, other.cell])),
                    (true, true) => match depth(other) > depth(one) {
                        true => ((other, left), Some((one, right))),
                        false => ((one, right), Some((other, left))),
                    },
                };
                let (first, second) = match (self.pattern(first.0).await?.is_some(), second) {
                    (false, Some(second)) => (second, Some(first)),
                    (_, second) => (first, second),
                };
                // Either is a most general solution of the pair: where the
                // first is a form the store cannot write, the other is told.
                match (self.solve(first.0, first.1, comparison).await?, second) {
                    (Unification::Unwritten(_), Some(second)) => {
                        self.solve(second.0, second.1, comparison).await
                    }
                    (said, _) => Ok(said),
                }
            }
            // The side solved for is renamed as it stands, so that a
            // mention stays a mention where nothing below it must open.
            (Some(one), None) => self.solve(one, right, comparison).await,
            (None, Some(other)) => self.solve(other, left, comparison).await,
            (None, None) if !waits.is_empty() => Ok(Unification::Waits(Blocked::at_heads(waits))),
            (None, None) => {
                let told = met;
                // A hole met with a kind at a site of the block is told the
                // kind the block gives the site, unless its rule decides it
                // or the run told it: then the pair waits on it, and goes on
                // through it.
                let unsolved = match told {
                    Some((hole, _)) => self.reading.filled(hole).is_some() || self.decided(hole),
                    None => false,
                };
                Ok(match told {
                    Some((hole, _)) if unsolved => {
                        Unification::Waits(Blocked::at_heads(Array::of([hole], self.world)))
                    }
                    Some((hole, kind)) => Unification::Kind {
                        hole,
                        kind: self.kind(kind).await?,
                    },
                    None => Unification::Rigid(left, right),
                })
            }
        };
        said.map(Ok)
    }

    /// A side whose head is a hole the run may solve: neither decided by
    /// its node's form nor filled by the run.
    #[waits]
    fn solvable(self, node: Node) -> Option<Flexible> {
        let side = flexible(node)?;
        // In the trial of what a branch taught, a hole told is decided:
        // the trial compares with it.
        if self.reading.filled(side.cell).is_some()
            || (self.taught && self.reading.told(side.cell))
            || self.reading.waited.contains(&side.cell)
            || self.decided(side.cell)
        {
            return None;
        }
        Some(side)
    }

    /// The values of the scope of a flexible side, then the arguments of
    /// its spine, where its spine is none or one application.
    fn spine_values(self, side: Flexible) -> Option<(Vec<Value>, usize)> {
        let store = self.store();
        let mut values = store.environment_values(side.scope);
        let scope = values.len();
        match store.eliminations(side.spine)[..] {
            [] => {}
            [Elimination::Apply(arguments)] => values.extend_from_slice(store.list(arguments)),
            _ => return None,
        }
        Some((values, scope))
    }

    /// The inversion of a flexible side, where it is a pattern.
    #[waits]
    fn pattern(self, side: Flexible) -> Result<Option<Inversion<'w>>, Wrong> {
        let left_out = self.left_out(side.cell).await;
        let Some((values, _)) = self.spine_values(side) else {
            return Ok(None);
        };
        Ok(self.invert((&values, left_out), self.depth, side.cell))
    }

    /// Whether the pair is read under no refinement the scope of `hole`
    /// lacks: what holds where the hole stands.
    #[waits]
    fn sees(self, hole: Hole) -> bool {
        let own = entry_in(hole, self.described).await.under;
        self.world.refinements_extend(own, self.reader.refinements)
    }

    /// Whether the hole `inner` is made under the hole `outer`: its scope
    /// at least as deep, and every refinement the other was made under in
    /// force where it was (`HoleDescription::under`).
    #[waits]
    fn made_under(self, inner: Hole, outer: Hole) -> bool {
        let inner = entry_in(inner, self.described).await;
        let outer = entry_in(outer, self.described).await;
        self.world.scope_depth(inner.scope) >= self.world.scope_depth(outer.scope)
            && self.world.refinements_extend(inner.under, outer.under)
    }

    /// Which places of the scope of `hole` its inversion leaves out: those
    /// the scope defines, a binding's variable with its definition beside
    /// it (`luminus_checker`, `World::scope_defined`). Read off the scope
    /// alone: a place is left out by what the scope says, never by whether
    /// a hole is told. The inversion maps a place left out to the variable
    /// the mention gives it there, where it gives one (`invert`). O(the
    /// scope).
    #[waits]
    pub(crate) fn left_out(self, hole: Hole) -> &'w [bool] {
        let scope = entry_in(hole, self.described).await.scope;
        self.region.freeze(&self.world.scope_defined(scope))
    }

    /// The flexible side `side` solved as `value`, the holes told read
    /// through.
    #[waits]
    fn solve(
        self,
        side: Flexible,
        value: Value,
        comparison: Comparison,
    ) -> Result<Unification, Wrong> {
        if !self.taught && !self.sees(side.cell).await {
            return Ok(Unification::Taught { hole: side.cell });
        }
        // A told hole at the head of the other side that reads through,
        // told hole after told hole, to the hole solved makes the two sides
        // one hole: no occurrence. The pair goes on through the first,
        // where one hole met twice is one hole's two spines (`two_spines`).
        if let Some(first) = head_hole(self.store().node_as_it_stands(value))
            && first != side.cell
        {
            let mut through = value;
            while let Some(met) = head_hole(self.store().node_as_it_stands(through)) {
                if met == side.cell {
                    return Ok(Unification::Waits(Blocked::at_heads(Array::of(
                        [first],
                        self.world,
                    ))));
                }
                if !self.reading.told(met) {
                    break;
                }
                let Some(opened) = self.opened(through).await? else {
                    break;
                };
                through = opened;
            }
        }
        // A proof the checker is not shown: the pair is of two proofs of
        // one proposition, which are one value whatever the hole is told
        // (`language/theory.md`, Propositions). It holds, and tells
        // nothing: the hole is found by its own way, as a proposition left
        // out is (Rocq, `evar_conv_x`, `is_term_irrelevant`; Agda,
        // `compareIrrelevant`).
        if matches!(
            self.store().node_as_it_stands(value),
            Node::Proof { .. } | Node::Ap { .. }
        ) {
            return Ok(Unification::Same);
        }
        let left_out = self.left_out(side.cell).await;
        let Some((values, scope)) = self.spine_through(side, left_out).await? else {
            return Ok(self.waits(side.cell, &[]));
        };
        let Some(inversion) = self.invert((values, left_out), self.depth, side.cell) else {
            // No pattern until the hole solved, or a hole at the head of a
            // value of its scope or spine that is not left out, is told.
            let kept: Vec<Value> = values
                .iter()
                .enumerate()
                .filter(|&(place, _)| left_out.get(place) != Some(&true))
                .map(|(_, &value)| value)
                .collect();
            return Ok(self.waits(side.cell, &kept));
        };
        let renamed = match comparison {
            Comparison::Fits => self.widened(value, inversion).await?,
            Comparison::Same => self.rename(value, inversion).await?,
        };
        let body = match renamed {
            Ok(body) => body,
            // What a branch taught waits on the hole met alone.
            Err(Unrenamed::Waits(holes)) if self.taught => {
                return Ok(Unification::Waits(holes.first(self.world)));
            }
            // What the walk met and could not go past: the hole solved is
            // none of it (`blocked.rs`).
            Err(Unrenamed::Waits(holes)) => return Ok(Unification::Waits(holes)),
            Err(Unrenamed::Pruned(prune)) => {
                return Ok(Unification::Prune {
                    prune,
                    flexible: side.cell,
                });
            }
            Err(Unrenamed::Escapes | Unrenamed::Occurs) => {
                return Ok(Unification::Conflict { hole: side.cell });
            }
            Err(Unrenamed::Unwritable(form)) => {
                return Ok(Unification::Unwritten(form));
            }
        };
        Ok(Unification::Solve {
            hole: side.cell,
            spine: (values.len() - scope) as u32,
            body,
        })
    }

    /// The values of the scope of a flexible side, then the arguments of
    /// its spine, each that is no variable and not `left_out` opened with
    /// the holes told read through; none where its spine is more than
    /// one application.
    #[waits]
    fn spine_through(
        self,
        side: Flexible,
        left_out: &'w [bool],
    ) -> Result<Option<(&'w [Value], usize)>, Wrong> {
        let store = self.store();
        let Some((raw, scope)) = self
            .spine_values(side)
            .map(|(values, scope)| (self.region.freeze(&values), scope))
        else {
            return Ok(None);
        };
        let mut opened = Array::new();
        for place in luminus_rules::indices(0..raw.len()) {
            let value = raw[place];
            let value = match store.level_as_it_stands(value) {
                Some(_) => value,
                None if left_out.get(place) == Some(&true) => value,
                None => self.through(value).await?,
            };
            opened = opened.with(value, self.world);
        }
        Ok(Some((opened.read(self.world), scope)))
    }

    /// The values of `scope`, each that is no variable opened with the
    /// holes told read through.
    #[waits]
    fn scope_through(self, scope: Environment) -> Result<Environment, Wrong> {
        let store = self.store();
        let values = self.region.freeze(&store.environment_values(scope));
        if values
            .iter()
            .all(|&value| store.level_as_it_stands(value).is_some())
        {
            return Ok(scope);
        }
        let mut opened = Environment::EMPTY;
        for &value in values {
            let value = match store.level_as_it_stands(value) {
                Some(_) => value,
                None => self.through(value).await?,
            };
            opened = store.push(opened, value);
        }
        Ok(opened)
    }

    /// `value` with each hole at its head that the reading has told read
    /// through, and nothing else opened: where a variable is asked, a value
    /// of a scope or a spine the pair waits on.
    #[waits]
    fn through(self, value: Value) -> Result<Value, Wrong> {
        let mut at = value;
        loop {
            at = match self.opened(at).await? {
                Some(opened) => opened,
                None => return Ok(at),
            };
        }
    }

    /// `value` with each hole at its head read through and each variable a
    /// binding defines at its head opened to its definition: what a walk
    /// that waits on each hole writes (`HolesRead::waiting`). A variable
    /// whose definition reads back to itself, the name of a binding that
    /// gives a new value, stands for itself.
    #[waits]
    fn defined_through(self, value: Value) -> Result<Value, Wrong> {
        let mut at = value;
        loop {
            at = self.through(at).await?;
            let Some(opened) = self.definition_through(at).await? else {
                return Ok(at);
            };
            let read = self.through(opened).await?;
            if read.identical(&at) {
                return Ok(at);
            }
            at = read;
        }
    }

    /// What waits on `solved`: it, and the hole at the head of each of
    /// `values` that is no variable.
    fn waits(self, solved: Hole, values: &[Value]) -> Unification {
        Unification::Waits(Blocked::postponed(solved, self.heads(values), self.world))
    }

    /// One hole met with two spines: pruned to the places where the two
    /// are one variable, or waited on where a place holds no variable.
    /// A pruned hole is told the hole it was pruned to, so the pair waits
    /// on it, to be read again with it read through.
    #[waits]
    fn two_spines(self, one: Flexible, other: Flexible) -> Result<Unification, Wrong> {
        let (Some((first, scope)), Some((second, _))) = (
            self.spine_through(one, &[]).await?,
            self.spine_through(other, &[]).await?,
        ) else {
            return Ok(self.waits(one.cell, &[]));
        };
        let Some(apart) = self.pruned_apart(one, (first, second), scope) else {
            let both: Vec<Value> = first.iter().chain(second).copied().collect();
            return Ok(self.waits(one.cell, &both));
        };
        Ok(apart)
    }

    /// One hole met with two spines, the values `first` and `second` of
    /// its scope then its spine, `scope` of them its scope's: pruned to the
    /// places where the two are one variable, or the same where they are
    /// one at every place; none where a place holds no variable.
    fn pruned_apart(
        self,
        one: Flexible,
        (first, second): (&[Value], &[Value]),
        scope: usize,
    ) -> Option<Unification> {
        let store = self.store();
        if first.len() != second.len() {
            return None;
        }
        let mut kept = Vec::with_capacity(first.len());
        for (&a, &b) in first.iter().zip(second) {
            let (a, b) = (store.level_as_it_stands(a)?, store.level_as_it_stands(b)?);
            kept.push(a == b);
        }
        let spine = match store.eliminations(one.spine).is_empty() {
            true => Box::default(),
            false => kept[scope..].into(),
        };
        Some(
            match Pruning::dropping(one.cell, kept[..scope].into(), spine) {
                Some(pruning) => Unification::Prune {
                    prune: self.prune(pruning),
                    flexible: one.cell,
                },
                None => Unification::Same,
            },
        )
    }
}

/// The instance a member of `global`'s block is read under where it is
/// mentioned with no site from the block in work.
fn unsited(reader: Reader<'_, '_>, global: Global) -> Instance {
    match global.source {
        Source::Imported(_) => reader.store().instance(Instance::OWN, Source::Work, None),
        Source::Work | Source::Written => Instance::OWN,
    }
}

/// The binder of the solution the variable at `level` is, `inner`
/// binders inside it: one the inversion maps it to, or one bound inside
/// the value; always one of the binders the walk writes under, and none,
/// an escape, where the variable is past them. O(log n).
/// Where the inversion leaves `place` out and its scope holds `value`
/// there, the binder of the solution at it, none where it is past those
/// the inversion is written under; else nothing is kept.
fn bound_place(place: usize, value: &Value, inversion: Inversion<'_>) -> Option<Option<u32>> {
    let place = u32::try_from(place).ok()?;
    let at = inversion
        .bound
        .binary_search_by_key(&place, |&(place, _)| place)
        .ok()?;
    inversion.bound[at]
        .1
        .identical(value)
        .then_some((place < inversion.binders).then_some(place))
}

fn binder_of(level: u32, inversion: Inversion<'_>, inner: u32) -> Option<u32> {
    match level.checked_sub(inversion.around) {
        Some(inside) => (inside < inner).then_some(inversion.binders + inside),
        // An inversion written under fewer binders than its own
        // (`Inversion::under`) lacks those past them.
        None => inversion
            .levels
            .binary_search_by_key(&level, |&(level, _)| level)
            .ok()
            .map(|index| inversion.levels[index].1)
            .filter(|&binder| binder < inversion.binders),
    }
}

/// A write of the store that grows, which names only binders the walk
/// opened: past them is a fault of the walk, and past what a node holds
/// a bound.
fn written(term: Result<Term, Unwritten>) -> Result<Term, Wrong> {
    term.map_err(|unwritten| match unwritten {
        Unwritten::OutsideBinders => Wrong::Malformed,
        Unwritten::TooDeep => Wrong::Bound,
    })
}

#[cfg(test)]
mod tests {
    //! Values renamed under the scope of a hole: each test makes values
    //! where two or three variables stand, and renames one by the
    //! inversion of some of them.

    use luminus_checker::{
        Clock, Closure, Context, Environment, Global, Instance, Node, Reader, Refinements, Source,
        Spine, Store, Value, Values, Waiting, World, Wrong, for_words,
    };
    use luminus_rules::{Hole, waits};
    use luminus_structures::Interned;
    use luminus_terms::{Binder, Class, Default, Kind, Member, Target, Term, TermBuilder};

    use super::{Pruning, Unifying, Unrenamed};

    /// What renaming said, owned.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Said {
        Written(Term),
        Escapes,
        Occurs,
        Waits(Hole),
        Unwritable(&'static str),
        Pruned,
        NoPattern,
    }

    impl<'w, 'b> Unifying<'w, 'b> {
        /// `value` renamed by the inversion of `values`, `around`
        /// variables standing, for a solution of `solved`.
        #[waits]
        fn renamed_for_test(
            self,
            (value, values, around): (Value, Values, u32),
            solved: Hole,
        ) -> Result<Said, Wrong> {
            let Some(inversion) = self.invert((self.store().list(values), &[]), around, solved)
            else {
                return Ok(Said::NoPattern);
            };
            Ok(match self.rename(value, inversion).await? {
                Ok(term) => Said::Written(term),
                Err(Unrenamed::Escapes) => Said::Escapes,
                Err(Unrenamed::Occurs) => Said::Occurs,
                Err(Unrenamed::Waits(holes)) => Said::Waits(holes.holes().read(self.world)[0]),
                Err(Unrenamed::Unwritable(form)) => Said::Unwritable(form),
                Err(Unrenamed::Pruned(_)) => Said::Pruned,
            })
        }
    }

    fn cell(number: u32) -> Hole {
        Hole::raw(number, false)
    }

    /// The reader where `around` variables stand, in `context`, with what
    /// `refinements` knows of them, made outside a run.
    fn reader<'w, 'b>(
        world: &'w World<'b>,
        (refinements, context, around): (Refinements, Context, u32),
    ) -> Reader<'w, 'b, ()> {
        Reader {
            world,
            region: (),
            clock: Clock::FINISHED,
            refinements,
            context,
            depth: around,
            reading: luminus_checker::Reading::Opened,
        }
    }

    /// The store of values of `world`.
    fn store<'w>(world: &'w World<'_>) -> &'w Store {
        reader(world, (Refinements::NONE, Context::EMPTY, 0)).store()
    }

    /// A block of one declared member, `Type`.
    fn block() -> luminus_terms::Block {
        let mut builder = TermBuilder::new();
        let member = builder.reserve();
        let sort = builder.sort(Some(Class::Free), None);
        builder.external(member, sort);
        builder.freeze().expect("a block of one member")
    }

    /// What renaming `value`, where `around` variables stand, by the
    /// inversion of `scope` says; none where it asks a question, which
    /// only a prune does here.
    fn renamed(world: &World<'_>, (value, scope, around): (Value, &[Value], u32)) -> Option<Said> {
        let reader = reader(world, (Refinements::NONE, Context::EMPTY, around));
        let values = store(world).values(scope);
        let prunings = Interned::new();
        let described = Interned::new();
        let renamings = crate::rename::Renamings::default();
        for_words(|root| {
            let unifying = Unifying {
                reader: reader.in_run(root.region()),
                prunings: &prunings,
                described: &described,
                renamings: &renamings,
                taught: false,
                reading: super::HolesRead::default(),
                unfolded: false,
                folded: false,
                walked: None,
            };
            root.begin(unifying.renamed_for_test((value, values, around), cell(1)))
        })
    }

    fn binder(type_: Term) -> Binder {
        Binder {
            type_,
            name: None,
            mark: None,
            constant: false,
            default: Default::Written,
        }
    }

    #[test]
    fn a_pattern_is_written_by_its_inversion() {
        let block = block();
        let world = World::new(&block);
        let store = store(&world);
        let written = world.growing();
        let [x0, x1] = [0, 1].map(|level| store.variable(level));
        // `?a(x0, x1) = Type(x1, x0)`: the binders of the solution are
        // `x0` then `x1`.
        let member = Global {
            source: Source::Work,
            member: Member::of_index(0),
        };
        let applied = store.value(Node::Rigid {
            global: member,
            instance: Instance::OWN,
            arguments: store.values(&[x1, x0]),
        });
        let expected = written.application(
            written.mention_at(Target::Own(member.member), None),
            &[
                written.variable(2, 0).expect("under its binders"),
                written.variable(2, 1).expect("under its binders"),
            ],
        );
        assert_eq!(
            renamed(&world, (applied, &[x0, x1], 2)),
            Some(Said::Written(expected))
        );
        // Not a pattern: a variable twice, or a value that is no variable.
        assert_eq!(
            renamed(&world, (applied, &[x0, x0], 2)),
            Some(Said::NoPattern)
        );
        assert_eq!(
            renamed(&world, (applied, &[x0, applied], 2)),
            Some(Said::NoPattern)
        );
    }

    #[test]
    fn a_variable_the_inversion_lacks_escapes() {
        let block = block();
        let world = World::new(&block);
        let store = store(&world);
        let [x0, x1, x2] = [0, 1, 2].map(|level| store.variable(level));
        let pair = store.value(Node::Tuple(store.values(&[x0, x2])));
        assert_eq!(renamed(&world, (pair, &[x0, x1], 3)), Some(Said::Escapes));
    }

    #[test]
    fn a_closure_is_written_under_new_variables() {
        let block = block();
        let world = World::new(&block);
        let store = store(&world);
        let written = world.growing();
        let [x0, x1] = [0, 1].map(|level| store.variable(level));
        // `function (y: Type) -> x1`, read where `x0` and `x1` stand.
        let sort = written.sort_at(None, None);
        let body = written.variable(3, 1).expect("under its binders");
        let term = written.function(Kind::Runs, &[binder(sort)], body);
        let environment = store.push(store.push(Environment::EMPTY, x0), x1);
        let function = store.value(Node::Function {
            kind: luminus_checker::FunctionKind::Is(Kind::Runs),
            closure: Closure {
                source: Source::Written,
                instance: Instance::OWN,
                term,
                environment,
            },
        });
        // By the inversion of `x1` alone: `function (y: Type) -> x1`,
        // `x1` the one binder of the solution.
        let expected = written.function(
            Kind::Runs,
            &[binder(sort)],
            written.variable(2, 1).expect("under its binders"),
        );
        assert_eq!(
            renamed(&world, (function, &[x1], 2)),
            Some(Said::Written(expected))
        );
        assert_eq!(renamed(&world, (function, &[x0], 2)), Some(Said::Escapes));
    }

    #[test]
    fn a_hole_met_is_written_by_its_scope_or_pruned() {
        let block = block();
        let world = World::new(&block);
        let store = store(&world);
        let written = world.growing();
        let [x0, x1, x2] = [0, 1, 2].map(|level| store.variable(level));
        let waiting = |hole: Hole, scope: &[Value]| {
            let scope = scope
                .iter()
                .fold(Environment::EMPTY, |scope, &value| store.push(scope, value));
            store.value(Node::Waits {
                head: Waiting::Hole { hole, scope },
                spine: Spine::NONE,
            })
        };
        let [solved, other] = [1, 2].map(cell);
        // `?c[x1, x0]` by the inversion of `x0, x1`.
        assert_eq!(
            renamed(&world, (waiting(other, &[x1, x0]), &[x0, x1], 3)),
            Some(Said::Written(
                written
                    .unknown(2, other, &[0, 1])
                    .expect("under its binders")
            ))
        );
        // The hole solved, met again.
        assert_eq!(
            renamed(&world, (waiting(solved, &[x0]), &[x0, x1], 3)),
            Some(Said::Occurs)
        );
        // `?c[x0, x2]` by the inversion of `x0, x1`: pruned first, which
        // the rule for `Unify` does (`tests.rs` tests it).
        assert_eq!(
            renamed(&world, (waiting(other, &[x0, x2]), &[x0, x1], 3)),
            Some(Said::Pruned)
        );
        // A value of its scope that is no variable: no term, until the
        // hole or a hole of its scope is told.
        let pair = store.value(Node::Tuple(store.values(&[x0, x1])));
        assert_eq!(
            renamed(&world, (waiting(other, &[pair]), &[x0, x1], 3)),
            Some(Said::Waits(other))
        );
    }

    #[test]
    fn an_argument_of_a_hole_met_is_pruned_only_where_it_is_rigid() {
        let block = block();
        let world = World::new(&block);
        let store = store(&world);
        let [x0, x1, x2] = [0, 1, 2].map(|level| store.variable(level));
        let applied = |hole: Hole, arguments: &[Value]| {
            let scope = store.push(Environment::EMPTY, x0);
            let spine = store.extend(
                Spine::NONE,
                luminus_checker::Elimination::Apply(store.values(arguments)),
            );
            store.value(Node::Waits {
                head: Waiting::Hole { hole, scope },
                spine,
            })
        };
        let [other, inner] = [2, 3].map(cell);
        // `?c[x0]((x0, x2))` by the inversion of `x0, x1`: `x2` is met
        // rigid in the argument, so no solution of `?c` reads it.
        let pair = store.value(Node::Tuple(store.values(&[x0, x2])));
        assert_eq!(
            renamed(&world, (applied(other, &[pair]), &[x0, x1], 3)),
            Some(Said::Pruned)
        );
        // `?c[x0](?e[x0](x2))`: `x2` stands under `?e`, which may drop it,
        // and `?c` may drop the argument: nothing is pruned, and the pair
        // waits on `?c`.
        let under = applied(inner, &[x2]);
        assert_eq!(
            renamed(&world, (applied(other, &[under]), &[x0, x1], 3)),
            Some(Said::Waits(other))
        );
    }

    #[test]
    fn a_pruned_scope_keeps_what_the_branches_knew_of_the_variables_kept() {
        let block = block();
        let world = World::new(&block);
        let store = store(&world);
        let [x0, x1] = [0, 1].map(|level| store.variable(level));
        // `()`, which reads nothing of the block.
        let type_ = store.value(Node::TupleType(Closure {
            source: Source::Written,
            instance: Instance::OWN,
            term: world.growing().tuple_type(&[]),
            environment: Environment::EMPTY,
        }));
        // `x0, x1, x2, x3`, where a branch knew `x1 = x0`, `x2 = x0` and
        // `x3 = x1`; pruned to `x0, x2, x3`, it knows `x2 = x0` and
        // `x3 = x0`, at their new levels: `x1` is read as `x0`.
        let four = (0..4).fold(Context::EMPTY, |context, _| world.bound(context, type_));
        let known = [(1, x0), (2, x0), (3, x1)]
            .into_iter()
            .fold(Refinements::NONE, |known, (level, value)| {
                store.refine(known, level, value)
            });
        let four = world.refine(four, known);
        let reader = reader(&world, (known, four, 4));
        let prunings = Interned::new();
        let described = Interned::new();
        let renamings = crate::rename::Renamings::default();
        let pruned = for_words(|root| {
            let unifying = Unifying {
                reader: reader.in_run(root.region()),
                prunings: &prunings,
                described: &described,
                renamings: &renamings,
                taught: false,
                reading: super::HolesRead::default(),
                unfolded: false,
                folded: false,
                walked: None,
            };
            let prune = unifying.prune(
                Pruning::dropping(cell(1), [true, false, true, true].into(), Box::default())
                    .expect("a place is dropped"),
            );
            root.begin(unifying.pruned_of(prune, None))
        });
        let Some(Some((context, None))) = pruned else {
            panic!("a scope of variables kept: {pruned:?}");
        };
        assert_eq!(world.depth(context), 3);
        assert_eq!(
            world.refinements(context),
            store.refine(store.refine(Refinements::NONE, 1, x0), 2, x0)
        );
    }

    #[test]
    fn a_form_no_term_writes_is_refused() {
        let block = block();
        let world = World::new(&block);
        let store = store(&world);
        let x0 = store.variable(0);
        let proof = store.value(Node::Proof { proposition: x0 });
        assert_eq!(
            renamed(&world, (proof, &[x0], 1)),
            Some(Said::Unwritable("a proof the checker is not shown"))
        );
    }
}
