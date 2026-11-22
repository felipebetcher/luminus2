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
//!   sent through the inversion. Where the inversion lacks some, the hole
//!   is pruned (the zoo's rule, of renamings only): the caller makes a
//!   hole over the variables it keeps (`Unrenamed::Prune`), tells the
//!   pruned one that hole by that renaming, and renames again with the
//!   pair in `Inversion::pruned`, where the mention is written of the new
//!   hole. A value of a hole's scope that is no variable waits on the
//!   hole (`Unrenamed::Waits`).
//! - A form no term of the store that grows writes, or one this rule does
//!   not write yet, is refused (`Unrenamed::Unwritable`): a `cast`, a
//!   join point, a move, an array of one item repeated, a proof the
//!   checker is not shown, `ap`, a family, what an allocation made; an
//!   elimination by a `match`, a statement that takes a value apart or a
//!   field of a cell; a sort at a level that is no site of the block in
//!   work; a mention of a member of another block the block in work does
//!   not import, or read under a mention with levels.
//!
//! Time: O(the nodes written, and the values read to write them), each
//! mention of another block O(the imports of the block in work); a value
//! renamed again after its head is unfolded is read again. Space: the
//! nodes written.

use luminus_rules::{Array, Cell, waits};
use luminus_terms::{Binder, Default, Form, Kinded, Target, Term, Unwritten};

use crate::evaluate::Reader;
use crate::holes::Holes;
use crate::values::{Closure, Elimination, Environment, Global, Head, Instance, Node, Value};
use crate::world::Wrong;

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
    /// Each hole pruned so far, with the hole it was pruned to.
    pruned: &'w [(Cell, Cell)],
}

/// Why a value was not renamed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Unrenamed<'w> {
    /// A variable, by its level, the inversion lacks, where it stands
    /// rigid.
    Escapes(u32),
    /// The hole solved, met again.
    Occurs,
    /// A hole whose mention names variables the inversion lacks: whether
    /// the inversion keeps each variable of its scope.
    Prune { hole: Cell, keeps: &'w [bool] },
    /// A hole a value of whose scope is no variable.
    Waits(Cell),
    /// A form this rule does not write.
    Unwritable,
}

/// A term written, or why none was.
pub(crate) type Renamed<'w> = Result<Term, Unrenamed<'w>>;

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
        pruned: &[(Cell, Cell)],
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
            pruned: self.region.freeze(pruned),
        })
    }

    /// `value` written under the binders of the solution `inversion` is
    /// for.
    #[waits]
    pub(crate) fn rename(
        self,
        value: Value,
        inversion: Inversion<'w>,
    ) -> Result<Renamed<'w>, Wrong> {
        self.renamed(value, inversion, 0).await
    }

    /// `value` written `inner` binders inside the solution, as it stands,
    /// or, where that meets a conflict, unfolded at its head.
    #[waits]
    fn renamed(
        self,
        value: Value,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed<'w>, Wrong> {
        let written = self.renamed_as_it_stands(value, inversion, inner).await?;
        if let Err(Unrenamed::Escapes(_) | Unrenamed::Occurs) = written {
            let opened = self.weak_head_where(value, Holes::Require).await?;
            if opened != value {
                return self.renamed(opened, inversion, inner).await;
            }
        }
        Ok(written)
    }

    #[waits]
    fn renamed_as_it_stands(
        self,
        value: Value,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed<'w>, Wrong> {
        let store = self.store();
        let written = &store.written;
        Ok(Ok(match store.node(value) {
            Node::Sort { class, level } => match store.atoms(level) {
                [] => written.sort(class, None),
                [atom] if atom.steps == 0 => match atom.at {
                    Some((source, Instance::OWN, site))
                        if source.members() == crate::values::Source::Work =>
                    {
                        written.sort(class, Some(site))
                    }
                    _ => return Ok(Err(Unrenamed::Unwritable)),
                },
                _ => return Ok(Err(Unrenamed::Unwritable)),
            },
            Node::FunctionType { kind, closure } | Node::Function { kind, closure } => {
                return self
                    .binding(closure, Kinded::Is(kind), inversion, inner)
                    .await;
            }
            Node::TupleType(closure) => {
                return self
                    .binding(
                        closure,
                        Kinded::Is(luminus_terms::Kind::Runs),
                        inversion,
                        inner,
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
            Node::Waits { head, spine } => {
                let mut at = match head {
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
                    Head::Hole { cell, scope } => {
                        match self.hole_written(cell, scope, inversion, inner)? {
                            Ok(term) => term,
                            Err(unrenamed) => return Ok(Err(unrenamed)),
                        }
                    }
                    Head::KindHole { cell, closure } => {
                        if cell == inversion.solved {
                            return Ok(Err(Unrenamed::Occurs));
                        }
                        match self
                            .binding(closure, Kinded::Waits(cell), inversion, inner)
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
                let eliminations = self.region.freeze(&store.eliminations(spine));
                for &elimination in eliminations {
                    at = match elimination {
                        Elimination::Apply(arguments) => {
                            match self.each(store.list(arguments), inversion, inner).await? {
                                Ok(arguments) => {
                                    written.application(at, arguments.read(self.world))
                                }
                                Err(unrenamed) => return Ok(Err(unrenamed)),
                            }
                        }
                        Elimination::Project(field) => written.projection(at, field),
                        Elimination::Match(_)
                        | Elimination::Take(_)
                        | Elimination::Field { .. } => return Ok(Err(Unrenamed::Unwritable)),
                    };
                }
                at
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
    ) -> Result<Result<Array<Term>, Unrenamed<'w>>, Wrong> {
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
    /// under one for each.
    #[waits]
    fn binding(
        self,
        closure: Closure,
        kind: Kinded<Cell>,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed<'w>, Wrong> {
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
                    let default = self
                        .evaluate(closure.source, closure.instance, environment, default)
                        .await?;
                    match self.renamed(default, inversion, under).await? {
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
                match self.renamed(value, inversion, inner).await? {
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
    ) -> Result<Renamed<'w>, Wrong> {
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

    /// A mention of the hole `cell`, whose scope has the values `scope`,
    /// written `inner` binders inside the solution.
    fn hole_written(
        self,
        cell: Cell,
        scope: Environment,
        inversion: Inversion<'w>,
        inner: u32,
    ) -> Result<Renamed<'w>, Wrong> {
        if cell == inversion.solved {
            return Ok(Err(Unrenamed::Occurs));
        }
        let store = self.store();
        let depth = inversion.binders + inner;
        let mut indices = Vec::new();
        let mut keeps = Vec::new();
        for value in store.environment_values(scope) {
            let Some(level) = variable_level(store.node(value)) else {
                return Ok(Err(Unrenamed::Waits(cell)));
            };
            let binder = binder_of(level, inversion, inner);
            keeps.push(binder.is_some());
            if let Some(binder) = binder {
                indices.push(depth - 1 - binder);
            }
        }
        let hole = match keeps.iter().all(|&kept| kept) {
            true => cell,
            false => match inversion.pruned.iter().find(|(pruned, _)| *pruned == cell) {
                Some(&(_, to)) => to,
                None => {
                    return Ok(Err(Unrenamed::Prune {
                        hole: cell,
                        keeps: self.region.freeze(&keeps),
                    }));
                }
            },
        };
        Ok(Ok(written(store.written.unknown(depth, hole, &indices))?))
    }

    /// The mention of `global` read under `instance`, where the store of
    /// terms that grows writes one: a member of the block in work, or one
    /// it imports, read under no mention.
    fn mention_written(self, global: Global, instance: Instance) -> Option<Term> {
        let store = self.store();
        let target = match global.source {
            crate::values::Source::Work | crate::values::Source::Written => {
                (instance == Instance::OWN).then_some(Target::Own(global.member))?
            }
            crate::values::Source::Imported(held) => {
                if instance != store.instance(Instance::OWN, None) {
                    return None;
                }
                let block = store.held(held);
                Target::Imported(self.world.block.import_of(block, global.member)?)
            }
        };
        Some(store.written.mention(target, None))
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

    use luminus_rules::{Cell, Value as _, waits};
    use luminus_terms::{Binder, Class, Default, Kind, Member, Target, Term, TermBuilder};

    use super::Unrenamed;
    use crate::World;
    use crate::evaluate::Reader;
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
        /// The hole, and whether each variable of its scope is kept, a bit
        /// each.
        Prune(Cell, u64),
        Waits(Cell),
        Unwritable,
        NoPattern,
    }

    impl<'w, 'b> Reader<'w, 'b> {
        /// `value` renamed by the inversion of `values`, `around`
        /// variables standing, for a solution of `solved`, with `pruned`.
        #[waits]
        fn renamed_for_test(
            self,
            (value, values, around): (Value, Values, u32),
            (solved, pruned): (Cell, Option<(Cell, Cell)>),
        ) -> Result<Said, Wrong> {
            let pruned: &[(Cell, Cell)] = match &pruned {
                Some(pair) => std::slice::from_ref(pair),
                None => &[],
            };
            let Some(inversion) = self.invert(self.store().list(values), around, solved, pruned)
            else {
                return Ok(Said::NoPattern);
            };
            Ok(match self.rename(value, inversion).await? {
                Ok(term) => Said::Written(term),
                Err(Unrenamed::Escapes(level)) => Said::Escapes(level),
                Err(Unrenamed::Occurs) => Said::Occurs,
                Err(Unrenamed::Prune { hole, keeps }) => Said::Prune(
                    hole,
                    keeps
                        .iter()
                        .enumerate()
                        .map(|(place, &kept)| u64::from(kept) << place)
                        .sum(),
                ),
                Err(Unrenamed::Waits(hole)) => Said::Waits(hole),
                Err(Unrenamed::Unwritable) => Said::Unwritable,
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

    fn cell(word: u32) -> Cell {
        Cell::of(word.id())
    }

    /// What renaming `value`, where `around` variables stand, by the
    /// inversion of `scope` says.
    fn renamed(
        world: &World<'_>,
        (value, scope, around): (Value, &[Value], u32),
        pruned: Option<(Cell, Cell)>,
    ) -> Said {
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
            root.begin(reader.renamed_for_test((value, values, around), (cell(1), pruned)))
        })
        .expect("renaming waits on nothing here")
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
            written.mention(Target::Own(member.member), None),
            &[
                written.variable(2, 0).expect("under its binders"),
                written.variable(2, 1).expect("under its binders"),
            ],
        );
        assert_eq!(
            renamed(&world, (applied, &[x0, x1], 2), None),
            Said::Written(expected)
        );
        // Not a pattern: a variable twice, or a value that is no variable.
        assert_eq!(
            renamed(&world, (applied, &[x0, x0], 2), None),
            Said::NoPattern
        );
        assert_eq!(
            renamed(&world, (applied, &[x0, applied], 2), None),
            Said::NoPattern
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
            renamed(&world, (pair, &[x0, x1], 3), None),
            Said::Escapes(2)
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
        let sort = written.sort(None, None);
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
            renamed(&world, (function, &[x1], 2), None),
            Said::Written(expected)
        );
        assert_eq!(
            renamed(&world, (function, &[x0], 2), None),
            Said::Escapes(1)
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
        let [solved, other, pruned] = [1, 2, 3].map(cell);
        // `?c[x1, x0]` by the inversion of `x0, x1`.
        assert_eq!(
            renamed(&world, (waiting(other, &[x1, x0]), &[x0, x1], 3), None),
            Said::Written(
                written
                    .unknown(2, other, &[0, 1])
                    .expect("under its binders")
            )
        );
        // The hole solved, met again.
        assert_eq!(
            renamed(&world, (waiting(solved, &[x0]), &[x0, x1], 3), None),
            Said::Occurs
        );
        // `?c[x0, x2]` by the inversion of `x0, x1`: pruned to `x0`, and
        // once pruned, written as the hole it was pruned to.
        let mention = waiting(other, &[x0, x2]);
        assert_eq!(
            renamed(&world, (mention, &[x0, x1], 3), None),
            Said::Prune(other, 0b01)
        );
        assert_eq!(
            renamed(&world, (mention, &[x0, x1], 3), Some((other, pruned))),
            Said::Written(written.unknown(2, pruned, &[1]).expect("under its binders"))
        );
        // A value of its scope that is no variable: it waits on the hole.
        let pair = store.value(Node::Tuple(store.values(&[x0, x1])));
        assert_eq!(
            renamed(&world, (waiting(other, &[pair]), &[x0, x1], 3), None),
            Said::Waits(other)
        );
    }

    #[test]
    fn a_form_no_term_writes_is_refused() {
        let block = block();
        let world = World::new(&block, luminus_rules::Order::Any);
        let store = &world.store;
        let x0 = store.variable(0);
        let proof = store.value(Node::Proof { proposition: x0 });
        assert_eq!(renamed(&world, (proof, &[x0], 1), None), Said::Unwritable);
    }
}
