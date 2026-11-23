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
//! - **A place a binding gives a value is left out** of the inversion
//!   (`left_out`): the checker reads the name as its value, so the value
//!   at that place where the hole is mentioned is the binding's, which
//!   need not be a variable, and a solution names it through the
//!   variables the value names. The hole's scope says which places these
//!   are: it binds such a name to the hole of what its binding gives
//!   (`Stands::Binding`), read through, the variable itself where the
//!   binding gives a new value. Reading it waits until the binding is
//!   checked.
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
//!   no term (`Unrenamed::Waits`). A hole known told is written as its
//!   mention too, and read through only where its mention cannot be
//!   written, so a hole's value stands in one place and no solution holds
//!   a copy of it read before the hole settled.
//! - **No hole is read** but those the rule for `Unify` knows told, and
//!   passes as `told`: a pair no rule fits says each hole that may
//!   unblock it (`Unification::Waits`), the flexible hole and the hole at
//!   the head of each value of a scope or spine that is no variable, and
//!   is read again once any is told, with every hole it waited on read
//!   through. A pair read again never waits on a hole it reads through,
//!   so each reading waits on one hole more.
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
//! - A form no term of the store that grows writes, or one this rule does
//!   not write yet, is refused by its name (`Unrenamed::Unwritable`), which
//!   the rule for `Unify` counts apart and never takes for a conflict: a
//!   `cast`, a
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

use luminus_checker::{
    Closure, Comparison, Context, Elimination, Environment, Global, Head, Holes, Instance, Node,
    Reader, Refinements, Scope, Source, Spine, Unify, Value, Wrong, passed,
};
use luminus_rules::{Array, Cell, region, waits};
use luminus_structures::{Identity as _, Interned};
use luminus_terms::{Binder, Declaration, Default, Form, Kind, Kinded, Target, Term, Unwritten};

use crate::Elaborating;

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
    described: &'w Interned<crate::holes::Hole>,
    /// Whether a hole may be solved by a pair read under a refinement its
    /// scope lacks: only in the last stage (`Unification::Taught`).
    taught: bool,
}

impl<'w, 'b> std::ops::Deref for Unifying<'w, 'b> {
    type Target = Reader<'w, 'b>;

    fn deref(&self) -> &Reader<'w, 'b> {
        &self.reader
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

/// A sort at a `max` or some steps above a level, or at a level read
/// under a mention that writes no site: no term of the store that grows.
const SORT: &str = "a sort at a level no site writes";

/// A member of the block in work read under a mention, or a mention read
/// where a mention on the way writes no site.
const MENTION: &str = "a mention under a mention that writes no site";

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
    /// A form the store that grows does not write yet, by its name: no
    /// fault of the program, so the rule for `Unify` counts it apart
    /// (`Unification::Unwritten`).
    Unwritable(&'static str),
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

impl<'w, 'b> Unifying<'w, 'b> {
    /// The inversion of `values`, the values of a hole's scope and then
    /// the arguments of its spine, read where `around` variables stand,
    /// for a solution of `solved`, but the places of its scope `left_out`
    /// says; none where the others are not distinct variables. O(n log n).
    pub(crate) fn invert(
        self,
        (values, left_out): (&[Value], &[bool]),
        around: u32,
        solved: Cell,
    ) -> Option<Inversion<'w>> {
        let store = self.store();
        let mut levels = Vec::with_capacity(values.len());
        for (place, &value) in values.iter().enumerate() {
            if left_out.get(place) == Some(&true) {
                continue;
            }
            let level = store.variable_level(value)?;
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
        let written = self.world.growing();
        let (global, held, arguments) = match store.node(opened) {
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
        if !through.identical(&value) {
            return self.renamed(through, inversion, inner).await;
        }
        let opened = self.opened_through(value, inversion.told).await?;
        if !opened.identical(&value) {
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
        let written = self.world.growing();
        Ok(Ok(match store.node(value) {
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
                            None => return Ok(Err(Unrenamed::Unwritable(MENTION))),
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
                    Head::Cast(_) => return Ok(Err(Unrenamed::Unwritable("a cast"))),
                    Head::Join(_) => return Ok(Err(Unrenamed::Unwritable("a join point"))),
                    Head::Repeated(_) => {
                        return Ok(Err(Unrenamed::Unwritable("an array of one item repeated")));
                    }
                    Head::Moved(_) => return Ok(Err(Unrenamed::Unwritable("a move"))),
                };
                return self.applied_written(at, spine, inversion, inner).await;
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
                    self.world.growing().variable(depth, depth - 1 - binder),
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
        spine: Spine,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed, Wrong> {
        let store = self.store();
        let written = self.world.growing();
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
                Elimination::Match(_) => {
                    return Ok(Err(Unrenamed::Unwritable("an elimination by a `match`")));
                }
                Elimination::Take(_) => {
                    return Ok(Err(Unrenamed::Unwritable(
                        "an elimination by a statement that takes a value apart",
                    )));
                }
                Elimination::Field { .. } => {
                    return Ok(Err(Unrenamed::Unwritable("a field of a cell")));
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
    /// it is pruned to, over the variables kept, or, for a hole known
    /// told, its value written.
    #[waits]
    fn hole_met(
        self,
        (cell, scope, spine): (Cell, Environment, Spine),
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed, Wrong> {
        if cell == inversion.solved {
            return Ok(Err(Unrenamed::Occurs));
        }
        let depth = inversion.binders + inner;
        let scope = self.scope_through(scope, inversion.told).await?;
        // What a branch taught is written of the final values of the holes
        // it holds: a hole met is read through once told, and never written
        // as its mention or pruned, so the trial follows from what holds at
        // the last stage alone.
        if self.taught && !inversion.told.contains(&cell) {
            return Ok(Err(Unrenamed::Waits { cell, scope }));
        }
        let indices = match self.pruning_of((cell, scope, spine), inversion, inner) {
            Some(Met::Whole(indices)) => indices,
            // A hole known told whose mention cannot be written is read
            // through: a hole pruned is told the hole it was pruned to.
            _ if inversion.told.contains(&cell) => {
                let opened = self.hole_opened(cell, scope, spine).await?;
                return self.renamed(opened, inversion, inner).await;
            }
            None => return Ok(Err(Unrenamed::Waits { cell, scope })),
            Some(Met::Pruned(prune)) => return Ok(Err(Unrenamed::Pruned(prune))),
        };
        let mention = written(self.world.growing().unknown(depth, cell, indices))?;
        self.applied_written(mention, spine, inversion, inner).await
    }

    /// How a hole met is written: whole, or pruned; none where a value of
    /// its scope is no variable. O(the scope and the spine, each a search
    /// of the inversion).
    fn pruning_of(
        self,
        (cell, scope, spine): (Cell, Environment, Spine),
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
            let binder = binder_of(store.variable_level(value)?, inversion, inner);
            scope_kept.push(binder.is_some());
            indices.extend(binder.map(|binder| depth - 1 - binder));
        }
        let mut spine_kept = Vec::new();
        if let [Elimination::Apply(arguments)] = store.eliminations(spine)[..] {
            for &argument in store.list(arguments) {
                let Some(level) = store.variable_level(argument) else {
                    spine_kept.clear();
                    break;
                };
                spine_kept.push(binder_of(level, inversion, inner).is_some());
            }
        }
        Some(
            match Pruning::dropping(cell, scope_kept.into(), spine_kept.into()) {
                Some(pruning) => Met::Pruned(self.prune(pruning)),
                None => Met::Whole(self.region.freeze(&indices)),
            },
        )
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
#[waits]
pub(crate) fn pruned_scope<'w, 'b>(
    prune: Prune,
    (scope, type_): (Scope, Option<Term>),
    world: &'w Elaborating<'b>,
) -> Result<Option<(Scope, Option<Term>)>, luminus_rules::Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(scope);
    let unifying = Unifying {
        reader: Reader::of(checker, under).in_run(region().await),
        prunings: &world.prunings,
        described: &world.described,
        taught: false,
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
            let Some(level) = store.variable_level(kept[place]) else {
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
        // What the branches around knew of the variables kept, renamed
        // over them, outermost refinement first.
        let known = self
            .region
            .freeze(&store.refinement_values(self.refinements));
        let mut refinements = Refinements::NONE;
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
                    Source::Written,
                    Instance::OWN,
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
    /// The hole solved has no solution: a variable escapes, or it occurs
    /// in what it would be.
    Conflict,
    /// What the hole solved would be holds this form, which the store that
    /// grows does not write yet: not built, so no verdict of the program.
    Unwritten(&'static str),
    /// The pair is read under a refinement the scope of `hole` lacks: what
    /// a branch taught, which decides the hole only where nothing else
    /// does (`language/syntax.md`, The motive and Unification). The pair
    /// waits on the hole, and a trial of the last stage solves it so
    /// (`Taught`).
    Taught { hole: Cell },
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
    spine: Spine,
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

/// The hole at the head of each side of the pair `question` asks to be
/// one, as the comparison that asked met it, where it is one.
pub(crate) fn heads_as_met(question: Unify, world: &Elaborating<'_>) -> [Option<Cell>; 2] {
    let checker = &world.world;
    let store = Reader::of(checker, checker.unified(question)).store();
    let (left, right) = checker.unified_sides(question);
    [left, right].map(|side| match store.node(side) {
        Node::Waits {
            head: Head::Hole { cell, .. } | Head::KindHole { cell, .. },
            ..
        } => Some(cell),
        _ => None,
    })
}

/// What the rule for `Unify` is to do with the pair `question` asks to
/// be one, the holes `told` read through, each known told: the run of
/// `unification_of` where the pair is read.
#[waits]
pub(crate) fn unification<'w, 'b>(
    question: Unify,
    (told, taught): (&'w [Cell], bool),
    world: &'w Elaborating<'b>,
) -> Result<Unification, luminus_rules::Refusal> {
    let checker = &world.world;
    let pair = checker.unified(question);
    let comparison = checker.unify_comparison(question);
    let unifying = Unifying {
        reader: Reader::of(checker, pair).in_run(region().await),
        prunings: &world.prunings,
        described: &world.described,
        taught,
    };
    let sides = pair.subject().pair();
    let said = passed(unifying.unification_of(sides, told, comparison).await)?;
    said.map_err(|wrong| checker.member_fault(checker.unify_member(question), wrong))
}

impl<'w, 'b> Unifying<'w, 'b> {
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
        if left.identical(&right) {
            return Ok(Unification::Same);
        }
        let store = self.store();
        match (flexible(store.node(left)), flexible(store.node(right))) {
            (Some(one), Some(other)) if one.cell == other.cell => {
                self.two_spines(one, other, told).await
            }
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
                    (false, false) => {
                        let waits = Array::of([one.cell, other.cell], self.world);
                        return Ok(Unification::Waits(waits));
                    }
                    (true, true) => match depth(other) > depth(one) {
                        true => ((other, left), Some((one, right))),
                        false => ((one, right), Some((other, left))),
                    },
                };
                match (self.pattern(first.0).await?.is_some(), second) {
                    (false, Some(second)) => self.solve(second.0, second.1, told, comparison).await,
                    _ => self.solve(first.0, first.1, told, comparison).await,
                }
            }
            // The side solved for is renamed as it was given, so that a
            // mention stays a mention where nothing below it must open.
            (Some(one), None) => self.solve(one, written_right, told, comparison).await,
            (None, Some(other)) => self.solve(other, written_left, told, comparison).await,
            (None, None) => {
                let told = match (store.node(left), store.node(right)) {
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
                    ) => Some((cell, kind)),
                    _ => None,
                };
                Ok(match told {
                    // A hole met with a kind at a site of the block is told
                    // the kind the block gives the site.
                    Some((hole, kind)) => Unification::Kind {
                        hole,
                        kind: self.kind(kind).await?,
                    },
                    None => Unification::Rigid(left, right),
                })
            }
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
    #[waits]
    fn pattern(self, side: Flexible) -> Result<Option<Inversion<'w>>, Wrong> {
        let left_out = self.left_out(side.cell).await?;
        let Some((values, _)) = self.spine_values(side) else {
            return Ok(None);
        };
        Ok(self.invert((&values, left_out), self.depth, side.cell))
    }

    /// Which places of the scope of the hole `cell` its inversion leaves
    /// out: those a binding gives a value
    /// (`scratchpad/kernel-on-machine/design.md`, a hole under a binding).
    /// A place is kept where its value in the hole's scope, the hole of
    /// what a binding gives read through, is the variable of that place,
    /// which no binding gives a value; a solution names any other through
    /// the variables that value names, as the checker reads the name. It
    /// waits on the hole of each binding until the binding is checked.
    /// None is left out of a hole the space does not describe. O(the
    /// scope).
    /// Whether the pair is read under no refinement the scope of `hole`
    /// lacks: what holds where the hole stands. A hole the space does not
    /// describe sees every pair.
    #[waits]
    fn sees(self, hole: Cell) -> bool {
        let described: Option<luminus_structures::Handle<crate::holes::Hole>> =
            luminus_rules::description(hole).await;
        match described {
            Some(described) => {
                let own = self.described.get(described).under;
                self.world.refinements_extend(own, self.reader.refinements)
            }
            None => true,
        }
    }

    /// Whether the hole `inner` is made under the hole `outer`: its scope
    /// at least as deep, and every refinement the other was made under in
    /// force where it was (`Hole::under`); a hole the space does not describe is
    /// under every other, as its scope is not known to lack anything.
    #[waits]
    fn made_under(self, inner: Cell, outer: Cell) -> bool {
        let inner: Option<luminus_structures::Handle<crate::holes::Hole>> =
            luminus_rules::description(inner).await;
        let outer: Option<luminus_structures::Handle<crate::holes::Hole>> =
            luminus_rules::description(outer).await;
        let hole = |described| *self.described.get(described);
        match (inner.map(hole), outer.map(hole)) {
            (Some(inner), Some(outer)) => {
                self.world.scope_depth(inner.scope) >= self.world.scope_depth(outer.scope)
                    && self.world.refinements_extend(inner.under, outer.under)
            }
            _ => true,
        }
    }

    #[waits]
    fn left_out(self, cell: Cell) -> Result<&'w [bool], Wrong> {
        let described: Option<luminus_structures::Handle<crate::holes::Hole>> =
            luminus_rules::description(cell).await;
        let Some(described) = described else {
            return Ok(&[]);
        };
        let scope = self.described.get(described).scope;
        let store = self.store();
        let values = self
            .region
            .freeze(&store.environment_values(self.world.scope_environment(scope)));
        let mut left_out = Array::new();
        for place in luminus_rules::indices(0..values.len()) {
            let mut value = values[place];
            if let Node::Waits {
                head: Head::Hole { cell, scope },
                spine,
            } = store.node(value)
            {
                value = self.hole_opened(cell, scope, spine).await?;
            }
            let kept = store.variable_level(value) == Some(place as u32);
            left_out = left_out.with(!kept, self.world);
        }
        Ok(left_out.read(self.world))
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
        if !self.taught && !self.sees(side.cell).await {
            return Ok(Unification::Taught { hole: side.cell });
        }
        let left_out = self.left_out(side.cell).await?;
        let Some((values, scope)) = self.spine_through(side, told, left_out).await? else {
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
        let inversion = Inversion { told, ..inversion };
        let renamed = match comparison {
            Comparison::Fits => self.widened(value, inversion).await?,
            Comparison::Same => self.rename(value, inversion).await?,
        };
        let body = match renamed {
            Ok(body) => body,
            // What a branch taught waits on the hole met alone.
            Err(Unrenamed::Waits { cell, .. }) if self.taught => {
                return Ok(Unification::Waits(Array::of([cell], self.world)));
            }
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
            Err(Unrenamed::Escapes(_) | Unrenamed::Occurs) => {
                return Ok(Unification::Conflict);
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
    /// the holes `told` read through; none where its spine is more than
    /// one application.
    #[waits]
    fn spine_through(
        self,
        side: Flexible,
        told: &'w [Cell],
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
            let value = match store.variable_level(value) {
                Some(_) => value,
                None if left_out.get(place) == Some(&true) => value,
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
            .all(|&value| store.variable_level(value).is_some())
        {
            return Ok(scope);
        }
        let mut opened = Environment::EMPTY;
        for &value in values {
            let value = match store.variable_level(value) {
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
            self.spine_through(one, told, &[]).await?,
            self.spine_through(other, told, &[]).await?,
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
            let (a, b) = (store.variable_level(a)?, store.variable_level(b)?);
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
        Source::Imported(_) => reader.store().instance(Instance::OWN, None),
        Source::Work | Source::Written => Instance::OWN,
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

    use luminus_checker::{
        Clock, Closure, Context, Environment, Global, Head, Instance, Node, Reader, Refinements,
        Source, Spine, Store, Value, Values, World, Wrong, for_words,
    };
    use luminus_rules::{Cell, Value as _, waits};
    use luminus_structures::Interned;
    use luminus_terms::{Binder, Class, Default, Kind, Member, Target, Term, TermBuilder};

    use super::{Pruning, Unifying, Unrenamed};

    /// What renaming said, owned.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Said {
        Written(Term),
        Escapes(u32),
        Occurs,
        Waits(Cell),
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
            solved: Cell,
        ) -> Result<Said, Wrong> {
            let Some(inversion) = self.invert((self.store().list(values), &[]), around, solved)
            else {
                return Ok(Said::NoPattern);
            };
            Ok(match self.rename(value, inversion).await? {
                Ok(term) => Said::Written(term),
                Err(Unrenamed::Escapes(level)) => Said::Escapes(level),
                Err(Unrenamed::Occurs) => Said::Occurs,
                Err(Unrenamed::Waits { cell, .. }) => Said::Waits(cell),
                Err(Unrenamed::Unwritable(form)) => Said::Unwritable(form),
                Err(Unrenamed::Pruned(_)) => Said::Pruned,
            })
        }
    }

    fn cell(word: u32) -> Cell {
        Cell::of(word.id())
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
        for_words(|root| {
            let unifying = Unifying {
                reader: reader.in_run(root.region()),
                prunings: &prunings,
                described: &described,
                taught: false,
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
        let world = World::new(&block, luminus_rules::Order::Any);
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
        let world = World::new(&block, luminus_rules::Order::Any);
        let store = store(&world);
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
        assert_eq!(
            renamed(&world, (function, &[x0], 2)),
            Some(Said::Escapes(1))
        );
    }

    #[test]
    fn a_hole_met_is_written_by_its_scope_or_pruned() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        let store = store(&world);
        let written = world.growing();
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
    fn a_pruned_scope_keeps_what_the_branches_knew_of_the_variables_kept() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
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
        let pruned = for_words(|root| {
            let unifying = Unifying {
                reader: reader.in_run(root.region()),
                prunings: &prunings,
                described: &described,
                taught: false,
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
        let world = World::new(&block, luminus_rules::Order::Any);
        let store = store(&world);
        let x0 = store.variable(0);
        let proof = store.value(Node::Proof { proposition: x0 });
        assert_eq!(
            renamed(&world, (proof, &[x0], 1)),
            Some(Said::Unwritable("a proof the checker is not shown"))
        );
    }
}
