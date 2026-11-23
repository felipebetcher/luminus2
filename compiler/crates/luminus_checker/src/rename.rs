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
//! - **What is written is folded**: a definition that waits is written as
//!   its mention, applied. A closure is read by evaluating its form under
//!   new variables, binder by binder, and writing what that gives.
//! - **A variable the inversion lacks** where it stands rigid is a
//!   conflict (`Unrenamed::Escapes`), and so is **the hole solved, met
//!   again** (`Occurs`). Each is said only once the value at the head of
//!   a neutral around it is unfolded: what an unfolding drops is no
//!   conflict.
//! - **A hole met** is written as its mention, each variable of its scope
//!   sent through the inversion, applied to its spine. Where the inversion
//!   lacks some variables of its scope, or of the arguments of a spine of
//!   one application, all variables, the hole is pruned where it stands
//!   (the zoo's rule, of renamings only): the rule for `Unify` makes a
//!   hole over the variables it keeps and fills the pruned one with it
//!   (`Unification::Prune`), then reads the pair again, the pruned hole
//!   read through. A value of a hole's scope that is no variable leaves
//!   no term (`Unrenamed::Waits`).
//! - **No hole is read** but those the rule for `Unify` knows told, and
//!   passes as `told`: a pair no rule fits says each hole that may
//!   unblock it (`Unification::Waits`), the flexible hole and the hole at
//!   the head of each value of a scope or spine that is no variable, and
//!   is read again once any is told, with every hole it waited on read
//!   through. A pair read again never waits on a hole it reads through,
//!   so each reading waits on one hole more.
//! - **A level read under an instance** is written at the site of its
//!   path from the block in work, which the store names
//!   (`World::path_written`): a sort at the path of its site under the
//!   mentions of its instance, and a mention of a member of another block
//!   at the path of its own site, so the value written stands at the
//!   levels it was read at.
//! - **A pair met by `fits`** is solved by its most general solution
//!   (`widened`): each level where `fits` allows more than `same` is
//!   written at a site of the solved hole's own, and the rule for `Unify`
//!   then requires the pair to fit. `fits` allows more at a sort's level,
//!   down the result of a function type, and at the covariant levels of a
//!   `type` mentioned (`convert.rs`, `heads`). It also allows a sort of
//!   another class, and an array where the list of its cells is asked;
//!   neither has a most general solution among terms, so the solution
//!   keeps the class and the head of the term met.
//! - A form no term of the store that grows writes, or one this rule does
//!   not write yet, is refused (`Unrenamed::Unwritable`): a `cast`, a
//!   join point, a move, an array of one item repeated, a proof the
//!   checker is not shown, `ap`, a family, what an allocation made; an
//!   elimination by a `match`, a statement that takes a value apart or a
//!   field of a cell; a sort at a `max` or some steps above a level; a
//!   level read under a mention that writes no site; a member of the
//!   block in work read under a mention.
//!
//! Time: O(the nodes written, and the values read to write them), each
//! sort and mention of another block O(the depth of its instance); a
//! value renamed again after its head is unfolded is read again. Space:
//! the nodes written.

use luminus_rules::{Array, Cell, region, waits};
use luminus_terms::{
    Binder, Declaration, Default, Form, Kind, Kinded, Site, Target, Term, Unwritten,
};

use crate::convert::Comparison;
use crate::evaluate::Reader;
use crate::holes::Holes;
use crate::sources::Frozen;
use crate::universes::block_at;
use crate::values::{Closure, Elimination, Environment, Global, Head, Instance, Node, Value};
use crate::world::Wrong;

/// A hole pruned: a new hole over the variables of its scope that `scope`
/// keeps, then over the arguments of its spine, one application, that
/// `spine` keeps, as variables of its scope; the pruned hole told the new
/// one, under a function for its spine where it has one. Its answer is the
/// new hole. The checker gives it no rule: holes, and what is kept beside
/// each, are the elaborator's.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Prune(luminus_structures::Handle<Pruning>);

pub use pruning::Pruning;

mod pruning {
    use luminus_rules::Cell;

    /// What a `Prune` keeps: some place of the hole's scope or spine is
    /// dropped, since a prune that keeps every place makes a hole that is
    /// the one it prunes, which is met again as it was.
    #[derive(Clone, PartialEq, Eq, Hash, Debug)]
    pub struct Pruning {
        hole: Cell,
        scope: Box<[bool]>,
        spine: Box<[bool]>,
    }

    impl Pruning {
        /// `hole` pruned to the variables of its scope that `scope` keeps,
        /// outermost first, then the arguments of its spine that `spine`
        /// keeps, empty for a hole mentioned with no spine pruned; none
        /// where it keeps every one.
        pub fn dropping(hole: Cell, scope: Box<[bool]>, spine: Box<[bool]>) -> Option<Pruning> {
            (!scope.iter().chain(&spine).all(|&kept| kept)).then_some(Pruning {
                hole,
                scope,
                spine,
            })
        }

        pub fn hole(&self) -> Cell {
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

impl luminus_rules::Value for Prune {
    fn id(self) -> luminus_rules::ValueId {
        self.0.id()
    }
    fn of(id: luminus_rules::ValueId) -> Prune {
        Prune(luminus_structures::Handle::of(id))
    }
}

impl crate::World<'_> {
    pub(crate) fn prune(&self, pruning: Pruning) -> Prune {
        Prune(self.prunings.intern(pruning))
    }

    /// What a `Prune` keeps.
    pub fn pruning(&self, prune: Prune) -> &Pruning {
        self.prunings.get(prune.0)
    }
}

/// How a hole's solution names the variables of the values it is
/// renamed from.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Inversion<'w> {
    /// The level of each variable of the scope and the spine, with the
    /// binder of the solution it is, by level: sorted by the first.
    levels: &'w [(u32, u32)],
    /// The binders the solution stands under: the hole's scope, then one
    /// for each argument of its spine.
    binders: u32,
    /// How many variables stand around the values renamed: a variable at
    /// a level past them was bound inside one, while it was renamed.
    around: u32,
    /// The hole solved.
    solved: Cell,
    /// The holes known told, read through (`Unification::Waits`).
    told: &'w [Cell],
}

/// Why a value was not renamed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Unrenamed {
    /// A variable, by its level, the inversion lacks, where it stands
    /// rigid.
    Escapes(u32),
    /// The hole solved, met again.
    Occurs,
    /// A hole a value of whose scope is no variable, with the values of
    /// its scope.
    Waits { cell: Cell, scope: Environment },
    /// A form this rule does not write.
    Unwritable,
    /// A hole met whose scope or spine names variables the inversion
    /// lacks: it is pruned first (`Unification::Prune`).
    Pruned(Prune),
}

/// How a hole met is written.
#[derive(Clone, Copy)]
enum Met<'w> {
    /// As its mention, with the indices of its scope.
    Whole(&'w [u32]),
    /// Pruned first.
    Pruned(Prune),
}

/// A term written, or why none was.
pub(crate) type Renamed = Result<Term, Unrenamed>;

impl<'w, 'b> Reader<'w, 'b> {
    /// The inversion of `values`, the values of a hole's scope and then
    /// the arguments of its spine, read where `around` variables stand,
    /// for a solution of `solved`; none where they are not distinct
    /// variables. O(n log n).
    pub(crate) fn invert(
        self,
        values: &[Value],
        around: u32,
        solved: Cell,
    ) -> Option<Inversion<'w>> {
        let store = self.store();
        let mut levels = Vec::with_capacity(values.len());
        for (place, &value) in values.iter().enumerate() {
            let level = variable_level(store.node(value))?;
            levels.push((level, place as u32));
        }
        levels.sort_unstable_by_key(|&(level, _)| level);
        if levels.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return None;
        }
        Some(Inversion {
            levels: self.region.freeze(&levels),
            binders: values.len() as u32,
            around,
            solved,
            told: &[],
        })
    }

    /// `value` written under the binders of the solution `inversion` is
    /// for.
    #[waits]
    pub(crate) fn rename(self, value: Value, inversion: Inversion<'w>) -> Result<Renamed, Wrong> {
        self.renamed(value, inversion, 0).await
    }

    /// `value` written under the binders of the solution `inversion` is
    /// for, each level where `fits` allows more than `same` made new: the
    /// most general solution of a hole met by `fits` (`widened_at`).
    #[waits]
    pub(crate) fn widened(self, value: Value, inversion: Inversion<'w>) -> Result<Renamed, Wrong> {
        self.widened_at(value, inversion, 0).await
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
        let opened = self.opened_through(value, inversion.told).await?;
        let store = self.store();
        let written = &store.written;
        let (global, held, arguments) = match store.node(opened) {
            Node::Sort { class, .. } => {
                let site = written.told_site(inversion.solved, None);
                return Ok(Ok(written.sort_at(class, Some(site))));
            }
            Node::FunctionType { kind, closure } => {
                return self
                    .binding(closure, Kinded::Is(kind), inversion, inner, true)
                    .await;
            }
            Node::Rigid {
                global, arguments, ..
            } => match global.source {
                crate::values::Source::Imported(held) if store.held(held).has_levels() => {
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
        let Target::Imported(import) = written.import(store.held(held), global.member) else {
            return Ok(Err(Unrenamed::Unwritable));
        };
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
    /// or, where that meets a conflict, with the told holes at its head
    /// read through, and only then unfolded at its head: a call a told
    /// hole stands for is written as the call.
    #[waits]
    fn renamed(self, value: Value, inversion: Inversion<'w>, inner: u32) -> Result<Renamed, Wrong> {
        let written = self.renamed_as_it_stands(value, inversion, inner).await?;
        if !matches!(
            written,
            Err(Unrenamed::Escapes(_) | Unrenamed::Occurs | Unrenamed::Waits { .. })
        ) {
            return Ok(written);
        }
        let through = self.through_told(value, inversion.told).await?;
        if through != value {
            return self.renamed(through, inversion, inner).await;
        }
        let opened = self.opened_through(value, inversion.told).await?;
        if opened != value {
            return self.renamed(opened, inversion, inner).await;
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
        let written = &store.written;
        Ok(Ok(match store.node(value) {
            Node::Sort { class, level } => match store.atoms(level) {
                [] => written.sort_at(class, None),
                [atom] if atom.steps == 0 => match atom.at.and_then(|at| self.sort_written(at)) {
                    Some(site) => written.sort_at(class, Some(site)),
                    None => return Ok(Err(Unrenamed::Unwritable)),
                },
                _ => return Ok(Err(Unrenamed::Unwritable)),
            },
            Node::FunctionType { kind, closure } | Node::Function { kind, closure } => {
                return self
                    .binding(closure, Kinded::Is(kind), inversion, inner, false)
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
                    return Ok(Err(Unrenamed::Unwritable));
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
                head: Head::Hole { cell, scope },
                spine,
            } => return self.hole_met((cell, scope, spine), inversion, inner).await,
            Node::Waits { head, spine } => {
                let at = match head {
                    Head::Variable(level) => {
                        match self.variable_written(level, inversion, inner)? {
                            Ok(term) => term,
                            Err(unrenamed) => return Ok(Err(unrenamed)),
                        }
                    }
                    Head::Global(global, instance) => {
                        match self.mention_written(global, instance) {
                            Some(mention) => mention,
                            None => return Ok(Err(Unrenamed::Unwritable)),
                        }
                    }
                    Head::Hole { .. } => unreachable!("a hole's head is written by `hole_met`"),
                    Head::KindHole { cell, closure } => {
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
                    Head::Cast(_) | Head::Join(_) | Head::Repeated(_) | Head::Moved(_) => {
                        return Ok(Err(Unrenamed::Unwritable));
                    }
                };
                return self.applied_written(at, spine, inversion, inner).await;
            }
            Node::Natural { natural, magnitude } => {
                let Some(type_) = self.mention_written(natural, unsited(self, natural)) else {
                    return Ok(Err(Unrenamed::Unwritable));
                };
                written.number(type_, false, store.words(magnitude))
            }
            Node::Offset { natural, by, rest } => {
                let Some(type_) = self.mention_written(natural, unsited(self, natural)) else {
                    return Ok(Err(Unrenamed::Unwritable));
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
            Node::Proof { .. } | Node::Ap { .. } | Node::Family(_) | Node::Allocated { .. } => {
                return Ok(Err(Unrenamed::Unwritable));
            }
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
        kind: Kinded<Cell>,
        inversion: Inversion<'w>,
        inner: u32,
        widened: bool,
    ) -> Result<Renamed, Wrong> {
        let store = self.store();
        let written = &store.written;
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
        for position in 0..binders.len() {
            let binder = binders.get(position);
            let under = inner + position as u32;
            let type_ = self
                .evaluate(closure.source, closure.instance, environment, binder.type_)
                .await?;
            let type_ = match self.renamed(type_, inversion, under).await? {
                Ok(type_) => type_,
                Err(unrenamed) => return Ok(Err(unrenamed)),
            };
            let default = match binder.default {
                Default::Given(default) => {
                    let value = self
                        .evaluate(closure.source, closure.instance, environment, default)
                        .await?;
                    match self.renamed(value, inversion, under).await? {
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
        }
        let inner = inner + binders.len() as u32;
        let inside = match inside {
            Some(inside) => {
                let value = self
                    .evaluate(closure.source, closure.instance, environment, inside)
                    .await?;
                let inside = match widened {
                    true => self.widened_at(value, inversion, inner).await?,
                    false => self.renamed(value, inversion, inner).await?,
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
                    self.store().written.variable(depth, depth - 1 - binder),
                )?)
            }
            None => Err(Unrenamed::Escapes(level)),
        })
    }

    /// `at` written, applied to the eliminations of `spine` renamed.
    #[waits]
    fn applied_written(
        self,
        mut at: Term,
        spine: crate::values::Spine,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed, Wrong> {
        let store = self.store();
        let written = &store.written;
        let eliminations = self.region.freeze(&store.eliminations(spine));
        for &elimination in eliminations {
            at = match elimination {
                Elimination::Apply(arguments) => {
                    match self.each(store.list(arguments), inversion, inner).await? {
                        Ok(arguments) => written.application(at, arguments.read(self.world)),
                        Err(unrenamed) => return Ok(Err(unrenamed)),
                    }
                }
                Elimination::Project(field) => written.projection(at, field),
                Elimination::Match(_) | Elimination::Take(_) | Elimination::Field { .. } => {
                    return Ok(Err(Unrenamed::Unwritable));
                }
            };
        }
        Ok(Ok(at))
    }

    /// The value that waits on the hole `cell`, whose scope has the values
    /// `scope`, with the eliminations `spine`, written `inner` binders
    /// inside the solution: its mention by the inversion, applied to its
    /// spine; or, where the inversion lacks variables of its scope or of
    /// a spine of one application of variables, the mention of the hole
    /// it is pruned to, over the variables kept.
    #[waits]
    fn hole_met(
        self,
        (cell, scope, spine): (Cell, Environment, crate::values::Spine),
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed, Wrong> {
        if cell == inversion.solved {
            return Ok(Err(Unrenamed::Occurs));
        }
        // A hole known filled is read through: a hole pruned is filled
        // with the hole it was pruned to.
        if inversion.told.contains(&cell) {
            let opened = self.hole_opened(cell, scope, spine).await?;
            return self.renamed(opened, inversion, inner).await;
        }
        let store = self.store();
        let depth = inversion.binders + inner;
        let scope = self.scope_through(scope, inversion.told).await?;
        let Some(met) = self.pruning_of((cell, scope, spine), inversion, inner) else {
            return Ok(Err(Unrenamed::Waits { cell, scope }));
        };
        let (hole, indices, spine) = match met {
            Met::Whole(indices) => (cell, indices, Some(spine)),
            Met::Pruned(prune) => return Ok(Err(Unrenamed::Pruned(prune))),
        };
        let mention = written(store.written.unknown(depth, hole, indices))?;
        match spine {
            Some(spine) => self.applied_written(mention, spine, inversion, inner).await,
            None => Ok(Ok(mention)),
        }
    }

    /// How a hole met is written: whole, or pruned; none where a value of
    /// its scope is no variable. O(the scope and the spine, each a search
    /// of the inversion).
    fn pruning_of(
        self,
        (cell, scope, spine): (Cell, Environment, crate::values::Spine),
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Option<Met<'w>> {
        let store = self.store();
        let depth = inversion.binders + inner;
        // Each variable of the scope, then of the spine: whether the
        // inversion keeps it, and the index it is written as.
        let mut scope_kept = Vec::new();
        let mut indices = Vec::new();
        for value in store.environment_values(scope) {
            let binder = binder_of(variable_level(store.node(value))?, inversion, inner);
            scope_kept.push(binder.is_some());
            indices.extend(binder.map(|binder| depth - 1 - binder));
        }
        let mut spine_kept = Vec::new();
        if let [Elimination::Apply(arguments)] = store.eliminations(spine)[..] {
            for &argument in store.list(arguments) {
                let Some(level) = variable_level(store.node(argument)) else {
                    spine_kept.clear();
                    break;
                };
                spine_kept.push(binder_of(level, inversion, inner).is_some());
            }
        }
        Some(
            match Pruning::dropping(cell, scope_kept.into(), spine_kept.into()) {
                Some(pruning) => Met::Pruned(self.world.prune(pruning)),
                None => Met::Whole(self.region.freeze(&indices)),
            },
        )
    }

    /// The mention of `global` read under `instance`, where the store of
    /// terms that grows writes one: a member of the block in work read
    /// under no mention, or a member of another block, which the store
    /// imports, at the site of its path from the block in work
    /// (`World::path_written`), or at none where a mention on the way to
    /// it writes none.
    fn mention_written(self, global: Global, instance: Instance) -> Option<Term> {
        let store = self.store();
        let written = &store.written;
        Some(match global.source {
            crate::values::Source::Work | crate::values::Source::Written => written.mention_at(
                (instance == Instance::OWN).then_some(Target::Own(global.member))?,
                None,
            ),
            crate::values::Source::Imported(held) => {
                let target = written.import(store.held(held), global.member);
                let site = match self.world.instance_sites(instance) {
                    Some(sites) if !sites.is_empty() => {
                        let (site, holder) = self.world.path_written(&sites)?;
                        let (read, member) = block_at(holder, sites[sites.len() - 1]).ok()?;
                        let same = read.is(self.world.source(global.source).members())
                            && member == global.member;
                        Some(same.then_some(site)?)
                    }
                    _ => None,
                };
                written.mention_at(target, site)
            }
        })
    }

    /// The site of the store that grows a level read at `at` is written
    /// at: the site of its path from the block in work, where every
    /// mention on the way writes a site.
    fn sort_written(self, (source, instance, site): crate::values::At) -> Option<Site> {
        let mut sites = self.world.instance_sites(instance)?;
        sites.push(site);
        let (written, holder) = self.world.path_written(&sites)?;
        holder
            .is(self.world.source(source).members())
            .then_some(written)
    }
}

impl crate::World<'_> {
    /// The site of the store that grows a path from the block in work is
    /// written at, and the block that holds the last site of the path:
    /// the first site is one of the store's, and each after it is named
    /// as the path of it under the site before, with the member mentioned
    /// there imported. None where a mention on the way names no block.
    /// O(the sites of the path).
    pub(crate) fn path_written(&self, sites: &[Site]) -> Option<(Site, Frozen<'_>)> {
        let written = &self.store.written;
        let (&first, rest) = sites.split_first()?;
        let (mut site, mut mention, mut holder) = (first, first, self.work());
        for &inner in rest {
            holder = block_at(holder, mention).ok()?.0;
            let mentioned = match holder.of_site(inner).mentioned {
                Some(import) => {
                    let (block, member) = holder.imported(import);
                    let Target::Imported(import) = written.import(block, member) else {
                        return None;
                    };
                    Some(import)
                }
                None => None,
            };
            site = written.path(site, inner, mentioned);
            mention = inner;
        }
        Some((site, holder))
    }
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
#[luminus_rules::waits]
pub fn pruned_scope<'w, 'b>(
    prune: Prune,
    (scope, type_): (crate::holes::Scope, Option<Term>),
    world: &'w crate::World<'b>,
) -> Result<Option<(crate::holes::Scope, Option<Term>)>, luminus_rules::Refusal> {
    let (under, member) = world.scope_parts(scope);
    let reader = Reader::of(world, under).in_run(region().await);
    let pruned = crate::waiting::passed(reader.pruned_of(prune, type_).await)?;
    let pruned = pruned.map_err(|wrong| world.member_fault(member, wrong))?;
    Ok(pruned.map(|(context, type_)| {
        let under = crate::values::ReadUnder {
            subject: (),
            clock: under.clock,
            refinements: world.refinements(context),
            context,
            depth: world.depth(context),
        };
        (world.scope_of(under, member), type_)
    }))
}

impl<'w, 'b> Reader<'w, 'b> {
    #[waits]
    fn pruned_of(
        self,
        prune: Prune,
        type_: Option<Term>,
    ) -> Result<Option<(crate::world::Context, Option<Term>)>, Wrong> {
        let world = self.world;
        let store = self.store();
        let pruning: &'w Pruning = world.pruning(prune);
        let written = world.source(crate::values::Source::Written);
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
                        crate::values::Source::Written,
                        crate::values::Instance::OWN,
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
                    crate::values::Source::Written,
                    crate::values::Instance::OWN,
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
        let mut pruned = crate::world::Context::EMPTY;
        for place in 0..kept.len() {
            let Some(level) = variable_level(store.node(kept[place])) else {
                return Err(Wrong::Malformed);
            };
            let type_ = world
                .type_of(context, around - 1 - level)
                .ok_or(Wrong::Malformed)?;
            let before = self
                .invert(&kept[..place], around, pruning.hole())
                .ok_or(Wrong::Malformed)?;
            let Ok(term) = self.rename(type_, before).await? else {
                return Ok(None);
            };
            let value = self
                .evaluate(
                    crate::values::Source::Written,
                    crate::values::Instance::OWN,
                    world.environment(pruned),
                    term,
                )
                .await?;
            pruned = world.bind(pruned, value, None);
        }
        let all = self
            .invert(kept, around, pruning.hole())
            .ok_or(Wrong::Malformed)?;
        // What the branches around knew of the variables kept, renamed
        // over them, outermost refinement first.
        let known = {
            let mut known = Vec::new();
            let mut at = self.refinements;
            while let Some(id) = at.0 {
                let node = store.refinements.get(id);
                known.push((node.level, node.value));
                at = node.rest;
            }
            known.reverse();
            self.region.freeze(&known)
        };
        let mut refinements = crate::values::Refinements::NONE;
        for index in 0..known.len() {
            let (level, value) = known[index];
            let Some(binder) = binder_of(level, all, 0) else {
                continue;
            };
            let Ok(term) = self.rename(value, all).await? else {
                continue;
            };
            let value = self
                .evaluate(
                    crate::values::Source::Written,
                    crate::values::Instance::OWN,
                    world.environment(pruned),
                    term,
                )
                .await?;
            refinements = store.refine(refinements, binder, value);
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
    Solve { hole: Cell, spine: u32, body: Term },
    /// Tell `hole`, which a function type's kind waits on, `kind`.
    Kind { hole: Cell, kind: Kind },
    /// Both sides have a head, as they read with the holes known told
    /// read through: compare these two again (`unify_rigid`).
    Rigid(Value, Value),
    /// No rule fits until one of these holes is told: the flexible hole,
    /// and the hole at the head of each value of a scope or a spine that
    /// is no variable. Once any is told, the pair is read again with it
    /// read through.
    Waits(Array<Cell>),
    /// `hole` has no solution: a variable escapes, it occurs in what it
    /// would be, or what it would be is no term the store writes.
    Conflict { hole: Cell },
    /// A hole met with variables the inversion lacks, or one hole met with
    /// two spines, is pruned: once its performer makes the hole it is
    /// pruned to and fills it, the pair is read again with it filled.
    /// Where no hole can be made over the variables kept (`pruned_scope`),
    /// the pair waits on the pruned hole and on `flexible`, the hole
    /// solved, as `Waits` does.
    Prune { prune: Prune, flexible: Cell },
}

/// A side whose head is a hole.
#[derive(Clone, Copy, Debug)]
struct Flexible {
    cell: Cell,
    scope: Environment,
    spine: crate::values::Spine,
}

fn flexible(node: Node) -> Option<Flexible> {
    match node {
        Node::Waits {
            head: Head::Hole { cell, scope },
            spine,
        } => Some(Flexible { cell, scope, spine }),
        _ => None,
    }
}

/// What the rule for `Unify` is to do with the pair `question` asks to
/// be one, the holes `told` read through, each known told: the run of
/// `unification_of` where the pair is read.
#[luminus_rules::waits]
pub fn unification<'w, 'b>(
    question: crate::features::conversion::Unify,
    told: &'w [Cell],
    world: &'w crate::World<'b>,
) -> Result<Unification, luminus_rules::Refusal> {
    let pair = world.unified(question);
    let comparison = world.unify_comparison(question);
    let reader = Reader::of(world, pair).in_run(region().await);
    let sides = pair.subject;
    let said = crate::waiting::passed(reader.unification_of(sides, told, comparison).await)?;
    said.map_err(|wrong| world.member_fault(world.unify_member(question), wrong))
}

impl<'w, 'b> Reader<'w, 'b> {
    /// What the rule for `Unify` is to do with `left` and `right`, the
    /// holes `told` read through. Of two holes, the one whose scope is
    /// deeper is solved, the other where its spine is no pattern. Time:
    /// O(the nodes written, and the values read to write them).
    #[waits]
    fn unification_of(
        self,
        (written_left, written_right): (Value, Value),
        told: &'w [Cell],
        comparison: Comparison,
    ) -> Result<Unification, Wrong> {
        // Each side is read with the told holes at its head read through,
        // and opened no further: a side at a hole is solved with the other
        // as it stands, and two rigid sides are compared by the stages of
        // a comparison, as written first, which open what they need. So a
        // call is not unfolded here, which for a recursive definition on a
        // variable would not end.
        let left = self.through_told(written_left, told).await?;
        let right = self.through_told(written_right, told).await?;
        if left == right {
            return Ok(Unification::Same);
        }
        let store = self.store();
        match (flexible(store.node(left)), flexible(store.node(right))) {
            (Some(one), Some(other)) if one.cell == other.cell => {
                self.two_spines(one, other, told).await
            }
            (Some(one), Some(other)) => {
                let depth = |side: Flexible| store.length(side.scope);
                let (first, second) = match depth(other) > depth(one) {
                    true => ((other, left), (one, right)),
                    false => ((one, right), (other, left)),
                };
                match self.pattern(first.0).is_some() {
                    true => self.solve(first.0, first.1, told, comparison).await,
                    false => self.solve(second.0, second.1, told, comparison).await,
                }
            }
            // The side solved for is renamed as it was given, so that a
            // mention stays a mention where nothing below it must open.
            (Some(one), None) => self.solve(one, written_right, told, comparison).await,
            (None, Some(other)) => self.solve(other, written_left, told, comparison).await,
            (None, None) => Ok(match (store.node(left), store.node(right)) {
                (
                    Node::Waits {
                        head: Head::KindHole { cell, .. },
                        ..
                    },
                    Node::FunctionType { kind, .. } | Node::Function { kind, .. },
                )
                | (
                    Node::FunctionType { kind, .. } | Node::Function { kind, .. },
                    Node::Waits {
                        head: Head::KindHole { cell, .. },
                        ..
                    },
                ) => Unification::Kind { hole: cell, kind },
                _ => Unification::Rigid(left, right),
            }),
        }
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
    fn pattern(self, side: Flexible) -> Option<Inversion<'w>> {
        let (values, _) = self.spine_values(side)?;
        self.invert(&values, self.depth, side.cell)
    }

    /// The flexible side `side` solved as `value`, the holes `told` read
    /// through.
    #[waits]
    fn solve(
        self,
        side: Flexible,
        value: Value,
        told: &'w [Cell],
        comparison: Comparison,
    ) -> Result<Unification, Wrong> {
        let Some((values, scope)) = self.spine_through(side, told).await? else {
            return Ok(self.waits(side.cell, &[]));
        };
        let Some(inversion) = self.invert(values, self.depth, side.cell) else {
            // No pattern until the hole solved, or a hole at the head of a
            // value of its scope or spine, is told.
            return Ok(self.waits(side.cell, values));
        };
        let inversion = Inversion { told, ..inversion };
        let renamed = match comparison {
            Comparison::Fits => self.widened(value, inversion).await?,
            Comparison::Same => self.rename(value, inversion).await?,
        };
        let body = match renamed {
            Ok(body) => body,
            Err(Unrenamed::Waits { cell, scope }) => {
                let met = self.store().environment_values(scope);
                let blocking = self.waits(side.cell, &met);
                return Ok(match blocking {
                    Unification::Waits(holes) => Unification::Waits(holes.with(cell, self.world)),
                    other => other,
                });
            }
            Err(Unrenamed::Pruned(prune)) => {
                return Ok(Unification::Prune {
                    prune,
                    flexible: side.cell,
                });
            }
            Err(Unrenamed::Escapes(_) | Unrenamed::Occurs | Unrenamed::Unwritable) => {
                return Ok(Unification::Conflict { hole: side.cell });
            }
        };
        Ok(Unification::Solve {
            hole: side.cell,
            spine: (values.len() - scope) as u32,
            body,
        })
    }

    /// The values of the scope of a flexible side, then the arguments of
    /// its spine, each that is no variable opened with the holes `told`
    /// read through; none where its spine is more than one application.
    #[waits]
    fn spine_through(
        self,
        side: Flexible,
        told: &'w [Cell],
    ) -> Result<Option<(&'w [Value], usize)>, Wrong> {
        let store = self.store();
        let Some((raw, scope)) = self
            .spine_values(side)
            .map(|(values, scope)| (self.region.freeze(&values), scope))
        else {
            return Ok(None);
        };
        let mut opened = Array::new();
        for &value in raw {
            let value = match variable_level(store.node(value)) {
                Some(_) => value,
                None => self.through_told(value, told).await?,
            };
            opened = opened.with(value, self.world);
        }
        Ok(Some((opened.read(self.world), scope)))
    }

    /// The values of `scope`, each that is no variable opened with the
    /// holes `told` read through.
    #[waits]
    fn scope_through(self, scope: Environment, told: &'w [Cell]) -> Result<Environment, Wrong> {
        let store = self.store();
        let values = self.region.freeze(&store.environment_values(scope));
        if values
            .iter()
            .all(|&value| variable_level(store.node(value)).is_some())
        {
            return Ok(scope);
        }
        let mut opened = Environment::EMPTY;
        for &value in values {
            let value = match variable_level(store.node(value)) {
                Some(_) => value,
                None => self.through_told(value, told).await?,
            };
            opened = store.push(opened, value);
        }
        Ok(opened)
    }

    /// `value` with each hole at its head that is among `told` read
    /// through, and nothing else opened.
    #[waits]
    fn through_told(self, value: Value, told: &'w [Cell]) -> Result<Value, Wrong> {
        let mut at = value;
        loop {
            at = match self.store().node(at) {
                Node::Waits {
                    head: Head::Hole { cell, scope },
                    spine,
                } if told.contains(&cell) => self.hole_opened(cell, scope, spine).await?,
                Node::Waits {
                    head: Head::KindHole { cell, closure },
                    spine,
                } if told.contains(&cell) => self.kind_opened(cell, closure, spine).await?,
                _ => return Ok(at),
            };
        }
    }

    /// `value` opened at its weak head, reading no hole but those of
    /// `told`, which are told: a hole at its head that is not one of them
    /// stops it.
    #[waits]
    fn opened_through(self, value: Value, told: &'w [Cell]) -> Result<Value, Wrong> {
        let mut at = self.weak_head_where(value, Holes::Require).await?;
        loop {
            let next = match self.store().node(at) {
                Node::Waits {
                    head: Head::Hole { cell, scope },
                    spine,
                } if told.contains(&cell) => self.hole_opened(cell, scope, spine).await?,
                Node::Waits {
                    head: Head::KindHole { cell, closure },
                    spine,
                } if told.contains(&cell) => self.kind_opened(cell, closure, spine).await?,
                _ => return Ok(at),
            };
            at = self.weak_head_where(next, Holes::Require).await?;
        }
    }

    /// What waits on `solved`: it, and the hole at the head of each of
    /// `values` that is no variable.
    fn waits(self, solved: Cell, values: &[Value]) -> Unification {
        let store = self.store();
        let mut holes = Array::new().with(solved, self.world);
        for &value in values {
            if let Node::Waits {
                head: Head::Hole { cell, .. } | Head::KindHole { cell, .. },
                ..
            } = store.node(value)
            {
                holes = holes.with(cell, self.world);
            }
        }
        Unification::Waits(holes)
    }

    /// One hole met with two spines: pruned to the places where the two
    /// are one variable, or waited on where a place holds no variable.
    /// A pruned hole is told the hole it was pruned to, so the pair waits
    /// on it, to be read again with it read through.
    #[waits]
    fn two_spines(
        self,
        one: Flexible,
        other: Flexible,
        told: &'w [Cell],
    ) -> Result<Unification, Wrong> {
        let (Some((first, scope)), Some((second, _))) = (
            self.spine_through(one, told).await?,
            self.spine_through(other, told).await?,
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
            variable_level(store.node(a))?;
            variable_level(store.node(b))?;
            kept.push(a == b);
        }
        let spine = match store.eliminations(one.spine).is_empty() {
            true => Box::default(),
            false => kept[scope..].into(),
        };
        Some(
            match Pruning::dropping(one.cell, kept[..scope].into(), spine) {
                Some(pruning) => Unification::Prune {
                    prune: self.world.prune(pruning),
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
        crate::values::Source::Imported(_) => reader.store().instance(Instance::OWN, None),
        crate::values::Source::Work | crate::values::Source::Written => Instance::OWN,
    }
}

/// The level of a value that is a variable and nothing more.
fn variable_level(node: Node) -> Option<u32> {
    match node {
        Node::Waits {
            head: Head::Variable(level),
            spine: crate::values::Spine::NONE,
        } => Some(level),
        _ => None,
    }
}

/// The binder of the solution the variable at `level` is, `inner`
/// binders inside it: one the inversion maps it to, or one bound inside
/// the value. O(log n).
fn binder_of(level: u32, inversion: Inversion<'_>, inner: u32) -> Option<u32> {
    match level.checked_sub(inversion.around) {
        Some(inside) => (inside < inner).then_some(inversion.binders + inside),
        None => inversion
            .levels
            .binary_search_by_key(&level, |&(level, _)| level)
            .ok()
            .map(|index| inversion.levels[index].1),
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

    use luminus_rules::{Cell, waits};
    use luminus_terms::{Binder, Class, Default, Kind, Member, Target, Term, TermBuilder};

    use super::Unrenamed;
    use crate::World;
    use crate::evaluate::Reader;
    use crate::values::tests::cell;
    use crate::values::{
        Closure, Environment, Global, Head, Instance, Node, Refinements, Source, Spine, Value,
        Values,
    };
    use crate::waiting::for_words;
    use crate::world::{Clock, Context, Wrong};

    /// What renaming said, owned.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Said {
        Written(Term),
        Escapes(u32),
        Occurs,
        Waits(Cell),
        Unwritable,
        Pruned,
        NoPattern,
    }

    impl<'w, 'b> Reader<'w, 'b> {
        /// `value` renamed by the inversion of `values`, `around`
        /// variables standing, for a solution of `solved`.
        #[waits]
        fn renamed_for_test(
            self,
            (value, values, around): (Value, Values, u32),
            solved: Cell,
        ) -> Result<Said, Wrong> {
            let Some(inversion) = self.invert(self.store().list(values), around, solved) else {
                return Ok(Said::NoPattern);
            };
            Ok(match self.rename(value, inversion).await? {
                Ok(term) => Said::Written(term),
                Err(Unrenamed::Escapes(level)) => Said::Escapes(level),
                Err(Unrenamed::Occurs) => Said::Occurs,
                Err(Unrenamed::Waits { cell, .. }) => Said::Waits(cell),
                Err(Unrenamed::Unwritable) => Said::Unwritable,
                Err(Unrenamed::Pruned(_)) => Said::Pruned,
            })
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

    /// What renaming `value`, where `around` variables stand, by the
    /// inversion of `scope` says; none where it asks a question, which
    /// only a prune does here.
    fn renamed(world: &World<'_>, (value, scope, around): (Value, &[Value], u32)) -> Option<Said> {
        let reader = Reader {
            world,
            region: (),
            clock: Clock::FINISHED,
            refinements: Refinements::NONE,
            context: Context::EMPTY,
            depth: around,
        };
        let values = world.store.values(scope);
        for_words(|root| {
            let reader = reader.in_run(root.region());
            root.begin(reader.renamed_for_test((value, values, around), cell(1)))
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
        let world = World::new(&block, luminus_rules::Order::Any);
        let store = &world.store;
        let written = &store.written;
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
        let world = World::new(&block, luminus_rules::Order::Any);
        let store = &world.store;
        let [x0, x1, x2] = [0, 1, 2].map(|level| store.variable(level));
        let pair = store.value(Node::Tuple(store.values(&[x0, x2])));
        assert_eq!(
            renamed(&world, (pair, &[x0, x1], 3)),
            Some(Said::Escapes(2))
        );
    }

    #[test]
    fn a_closure_is_written_under_new_variables() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        let store = &world.store;
        let written = &store.written;
        let [x0, x1] = [0, 1].map(|level| store.variable(level));
        // `function (y: Type) -> x1`, read where `x0` and `x1` stand.
        let sort = written.sort_at(None, None);
        let body = written.variable(3, 1).expect("under its binders");
        let term = written.function(Kind::Runs, &[binder(sort)], body);
        let environment = store.push(store.push(Environment::EMPTY, x0), x1);
        let function = store.value(Node::Function {
            kind: Kind::Runs,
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
        assert_eq!(
            renamed(&world, (function, &[x0], 2)),
            Some(Said::Escapes(1))
        );
    }

    #[test]
    fn a_hole_met_is_written_by_its_scope_or_pruned() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        let store = &world.store;
        let written = &store.written;
        let [x0, x1, x2] = [0, 1, 2].map(|level| store.variable(level));
        let waiting = |hole: Cell, scope: &[Value]| {
            let scope = scope
                .iter()
                .fold(Environment::EMPTY, |scope, &value| store.push(scope, value));
            store.value(Node::Waits {
                head: Head::Hole { cell: hole, scope },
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
        // the rule for `Unify` does (`luminus_elaboration` tests it).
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
    fn a_pruned_scope_keeps_what_the_branches_knew_of_the_variables_kept() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        let store = &world.store;
        let [x0, x1] = [0, 1].map(|level| store.variable(level));
        // `()`, which reads nothing of the block.
        let type_ = store.value(Node::TupleType(Closure {
            source: Source::Written,
            instance: Instance::OWN,
            term: store.written.tuple_type(&[]),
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
        let prune = world.prune(
            super::Pruning::dropping(cell(1), [true, false, true, true].into(), Box::default())
                .expect("a place is dropped"),
        );
        let reader = Reader {
            world: &world,
            region: (),
            clock: Clock::FINISHED,
            refinements: known,
            context: four,
            depth: 4,
        };
        let pruned = for_words(|root| {
            let reader = reader.in_run(root.region());
            root.begin(reader.pruned_of(prune, None))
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
        let world = World::new(&block, luminus_rules::Order::Any);
        let store = &world.store;
        let x0 = store.variable(0);
        let proof = store.value(Node::Proof { proposition: x0 });
        assert_eq!(renamed(&world, (proof, &[x0], 1)), Some(Said::Unwritable));
    }
}
