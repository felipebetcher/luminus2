//! Conversion (`language/theory.md`, Conversion and equality): whether two
//! values are one, and whether a type fits where another is asked.
//!
//! Two calls of one definition are first compared as written: they are
//! one where their arguments are and their two mentions are one, which
//! needs their levels to be as the comparison asks (`language/theory.md`,
//! Universes; `universes.rs`). Otherwise both values
//! are read at their weak heads and compared by their heads, then part by
//! part; a function is compared with any value by eta.
//!
//! **Levels.** A comparison meets facts about levels: `lower <= upper`,
//! which makes two sorts one, and two mentions of one member that are
//! one where their levels are. It says them as needs (`Need`), which the
//! rule that asked tells the block (`features/conversion.rs`, `table.rs`),
//! or, for what is at every level, holds them all (`Levels::Aside`;
//! `language/theory.md`, Universes). A comparison that fails needs
//! nothing. That is the one way two comparisons differ. Whether two
//! mentions whose levels it relates are one is the block's choice, an
//! answer it reads (`Wanted::One`, `features/levels.rs`): where they are
//! not, two calls unfold, so the ways after the calls as written wait
//! behind it.
//!
//! **Properties.** What a comparison reads of a type it reads as the
//! reply its rule received (`waiting.rs`): two values are one where
//! their type has one value, and two marks written differently on one
//! binder are one where they hold a value of its type alike, which the
//! class of the type says (`language/theory.md`, The class). A class is
//! asked in the context of the comparison, which goes under each binder,
//! and each field two branches bind, with its type, so that the context
//! reaches every variable a type read there mentions. Where it does not
//! (a field of a value whose type is not found, a variable the caller
//! made past its context), no class is known, and two marks are one only
//! where they are written alike. An equality of two function types or
//! tuple types whose marks differ reads the classes the same way
//! (`equality.rs`).
//!
//! **Waiting.** A way of comparing that reads an answer not given yet (a
//! head that waits on it, a property of a type) does not fail there: it
//! stops, and the comparison of the two values waits on the answer, kept
//! where it stopped (`Stopped`: the two values, the way, all it reads
//! under). Parts that must all hold stop at the first that waits, and the
//! parts after it wait behind it (`Rest`): they are compared once it
//! holds, and not before. The ways are tried in order past one that
//! waits as past one that fails; where some wait, the comparison waits
//! on the first of them that holds, a way after them that holds coming
//! last (`Residual`), so what it needs does not follow what was
//! answered first. The rule that
//! asked for the comparison asks what each waits on and takes it up
//! where it stopped (`features/conversion.rs`, `Comparing`). A way that
//! stops where a step of it decides by a part that waits (two join
//! points, two casts, the binders of two types, two sequences taken
//! apart, two linear forms) is taken again from its start. A computation
//! that reads only whether two values are one (`compare`) reads one that
//! waits as not one: the step it runs in wants the answer, and is taken
//! again with it.
//!
//! Time: O(the parts compared), with the computation each weak head
//! costs; a question of a class for each binder whose two marks differ,
//! and the type of the value two branches take apart, each read once.

use crate::World;
use crate::evaluate::Reader;
use crate::features::properties::Property;
use crate::universes::Pairing;
use crate::values::{
    Closure, Elimination, Global, Head, Instance, Level, Node, ReadUnder, Spine, Statement, Value,
};
use crate::waiting::Wanted;
use crate::waiting::Work;
use crate::world::{Missing, Wrong};
use luminus_terms::{Branch, Declaration, Form, OneKind, Read as _, SequenceStatement};

/// A fact about levels a comparison needs: `lower` at most `upper`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct AtMost {
    pub lower: Level,
    pub upper: Level,
}

/// A fact about levels a comparison needs to hold: the rule that asked
/// for the comparison tells it to the block's table.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Need {
    /// A fact about levels.
    Level(AtMost),
    /// That two mentions of `global`, under two instances, are one as
    /// `kind` asks: their levels equal, or the left ones at most the right
    /// ones, by the variance of each (`universes.rs`).
    One {
        global: Global,
        left: Instance,
        right: Instance,
        kind: OneKind,
    },
}

/// Two mentions of `global`, under two instances, compared as `kind`
/// asks: whether they are one is the block's choice (`features/levels.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Pair {
    pub global: Global,
    pub left: Instance,
    pub right: Instance,
    pub kind: OneKind,
}

/// What a comparison does with the facts about levels it meets.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Levels {
    /// It needs them (`Need`).
    Told,
    /// Every one holds, and two mentions of one member are one at any
    /// levels: for what is at every level (`language/theory.md`,
    /// Universes).
    Aside,
}

/// What a comparison says: the two values are one, they are not, or
/// whether they are waits on answers not given yet.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum Same {
    Yes,
    No,
    Waits(Residual),
}

impl Same {
    fn of(same: bool) -> Same {
        if same { Same::Yes } else { Same::No }
    }

    /// Whether the two are one, for a step that decides by it: one that
    /// waits stops the stage it is in (`Missing::Asked`).
    pub(crate) fn decided(self) -> Result<bool, Wrong> {
        match self {
            Same::Yes => Ok(true),
            Same::No => Ok(false),
            Same::Waits(_) => Err(Wrong::Missing(Missing::Asked)),
        }
    }
}

/// What a comparison that waits holds by once the answers it waits on
/// are given: the needs of the parts that hold, and each comparison that
/// stopped, kept where it stopped.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum Residual {
    /// Holds where every part holds, with all they need.
    All(Vec<Residual>),
    /// Holds where a part holds, the first in order, with what it needs.
    Any(Vec<Residual>),
    /// Holds, with what it needs.
    Needs(Vec<Need>),
    Stopped(Box<Stopped>),
    Rest(Box<Rest>),
}

impl Residual {
    /// What a comparison said, with what it needs where it holds.
    pub(crate) fn of_same(same: Same, needs: Vec<Need>) -> Residual {
        match same {
            Same::Yes => Residual::Needs(needs),
            Same::No => Residual::Any(Vec::new()),
            Same::Waits(residual) => residual,
        }
    }

    /// The parts together, as `All` or `Any` makes them: one part alone
    /// is itself.
    fn of(mut parts: Vec<Residual>, every: bool) -> Residual {
        if parts.len() == 1 {
            return parts.pop().expect("one part");
        }
        if every {
            Residual::All(parts)
        } else {
            Residual::Any(parts)
        }
    }
}

/// All a comparison in work reads under, kept to take it up later.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Under {
    read: ReadUnder<()>,
    levels: Levels,
    rows: Vec<(Value, Value)>,
}

impl Under {
    fn converting<'w, 'b>(&self, world: &'w World<'b>) -> Converting<'w, 'b> {
        Converting {
            reader: Reader::of(world, self.read),
            needs: Vec::new(),
            levels: self.levels,
            rows: self.rows.clone(),
            captured: 0,
        }
    }
}

/// A comparison stopped at a stage for the answer of `question`: the two
/// values, and all it was read under, to take it up from that stage once
/// the answer is given.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Stopped {
    pub(crate) question: Wanted,
    left: Value,
    right: Value,
    depth: u32,
    comparison: Comparison,
    stage: Stage,
    under: Under,
}

impl Stopped {
    /// The comparison taken up where it stopped, and what it needs where
    /// it holds.
    pub(crate) fn resume(
        &self,
        world: &World<'_>,
        work: &mut Work<'_>,
    ) -> (Result<Same, Wrong>, Vec<Need>) {
        let mut converting = self.under.converting(world);
        let same = converting.compared_from(
            work,
            self.depth,
            (self.left, self.right),
            self.comparison,
            self.stage,
        );
        (same, converting.needs())
    }
}

/// A part of a comparison whose parts must all hold, read at its depth.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Part {
    Values(Value, Value),
    /// Two `match`es that wait on one value, the first.
    Matches(Value, Closure, Closure),
    /// Two sequences stopped at a statement that takes one value apart,
    /// the first.
    Takes(Value, Statement, Statement),
    /// A branch of each of two `match`es.
    Branches(Arm, (Closure, Branch), (Closure, Branch)),
}

/// What two branches take apart: the value, and the constructor they
/// are for, none for a default branch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Arm {
    taken: Value,
    constructor: Option<u32>,
}

/// The parts of a comparison after one that waits: they are compared
/// once it holds, and not before.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Rest {
    parts: Vec<Part>,
    depth: u32,
    under: Under,
}

impl Rest {
    /// The parts compared, and what they need where they hold.
    pub(crate) fn resume(
        &self,
        world: &World<'_>,
        work: &mut Work<'_>,
    ) -> (Result<Same, Wrong>, Vec<Need>) {
        let mut converting = self.under.converting(world);
        let same = converting.parts_same(work, self.depth, &self.parts);
        (same, converting.needs())
    }
}

/// The ways two values are shown one, tried in this order: as written,
/// by their heads, as linear forms, by what an `Equal` stands for, as two
/// proofs, and as values of a type of one value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Stage {
    Written,
    Heads,
    Linear,
    Equalities,
    Proofs,
    OneValue,
}

const STAGES: [Stage; 6] = [
    Stage::Written,
    Stage::Heads,
    Stage::Linear,
    Stage::Equalities,
    Stage::Proofs,
    Stage::OneValue,
];

/// How two values are compared.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Comparison {
    /// One value.
    Same,
    /// The left fits where the right is asked: a sort at a level as low
    /// or lower, a function type by its result.
    Fits,
}

/// A comparison in work: what it reads, what it needs, and the pairs of
/// equalities it is comparing by their rows.
pub struct Converting<'w, 'b> {
    pub reader: Reader<'w, 'b>,
    /// What the comparisons made need.
    needs: Vec<Need>,
    levels: Levels,
    rows: Vec<(Value, Value)>,
    /// How many reads of answers not given yet the parts that waited or
    /// held read: a stage that fails having read more failed for want of
    /// an answer, and waits.
    captured: u64,
}

impl<'w, 'b> Converting<'w, 'b> {
    /// A comparison read by `reader`, which does with the facts about
    /// levels it meets what `levels` says.
    pub fn new(reader: Reader<'w, 'b>, levels: Levels) -> Self {
        Converting {
            reader,
            needs: Vec::new(),
            levels,
            rows: Vec::new(),
            captured: 0,
        }
    }

    /// What the comparisons made need.
    pub fn needs(self) -> Vec<Need> {
        self.needs
    }
}

impl Converting<'_, '_> {
    /// Whether `left` and `right`, read at `depth` variables, compare as
    /// `comparison` asks: a comparison that waits on an answer not given
    /// yet does not, here, and its reads are noted in `work`.
    pub fn compare(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Value,
        right: Value,
        comparison: Comparison,
    ) -> Result<bool, Wrong> {
        Ok(self.same(work, depth, left, right, comparison)? == Same::Yes)
    }

    /// Whether `left` and `right`, read at `depth` variables, compare as
    /// `comparison` asks, or what that waits on.
    pub(crate) fn same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Value,
        right: Value,
        comparison: Comparison,
    ) -> Result<Same, Wrong> {
        if left == right {
            return Ok(Same::Yes);
        }
        self.compared_from(work, depth, (left, right), comparison, Stage::Written)
    }

    /// The comparison of two values by each way from `first` on, in
    /// order, until one shows them one. Where none does and some wait, it
    /// waits on the first that holds of them.
    fn compared_from(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        (left, right): (Value, Value),
        comparison: Comparison,
        first: Stage,
    ) -> Result<Same, Wrong> {
        let (waited, captured) = (work.waited(), self.captured);
        let kept = self.kept();
        let mut waits = Vec::new();
        let mut same = Same::No;
        for stage in STAGES.into_iter().skip_while(|stage| *stage != first) {
            self.reader.depth = depth;
            match self.stage(work, stage, depth, (left, right), comparison)? {
                Same::Yes => {
                    same = Same::Yes;
                    break;
                }
                Same::No => {}
                // Two calls unfold only where they are not one: the ways
                // after wait behind whether they are.
                Same::Waits(residual) => {
                    let on_one = stage == Stage::Written
                        && matches!(&residual, Residual::Stopped(stopped)
                            if matches!(stopped.question, Wanted::One(_)));
                    waits.push(residual);
                    if on_one {
                        self.forget(kept);
                        break;
                    }
                }
            }
            self.forget(kept);
        }
        // A way that holds after ways that wait holds where none of them
        // does: which holds first is known once they are taken up.
        if !waits.is_empty() {
            if same == Same::Yes {
                waits.push(Residual::Needs(self.needs.split_off(kept)));
            }
            same = Same::Waits(Residual::of(waits, false));
        }
        if same != Same::No {
            self.captured = captured + (work.waited() - waited);
        }
        Ok(same)
    }

    /// One way two values may be shown one. Where it does not show them
    /// one having read an answer not given yet, or a step of it decided by
    /// a part that waits, it stops there, and waits.
    fn stage(
        &mut self,
        work: &mut Work<'_>,
        stage: Stage,
        depth: u32,
        (left, right): (Value, Value),
        comparison: Comparison,
    ) -> Result<Same, Wrong> {
        let (waited, captured) = (work.waited(), self.captured);
        let read = self.reader;
        let same = match stage {
            Stage::Written => work.nested(|work| self.written_same(work, depth, left, right)),
            Stage::Heads => work.nested(|work| self.heads(work, depth, left, right, comparison)),
            Stage::Linear => work
                .nested(|work| self.linear_same(work, depth, left, right))
                .map(Same::of),
            Stage::Equalities => work.nested(|work| self.equalities(work, depth, left, right)),
            // Two proofs of one proposition.
            Stage::Proofs => self
                .known_proof(work, left)
                .and_then(|left| Ok(left && self.known_proof(work, right)?))
                .map(Same::of),
            // Two values of a type of one value.
            Stage::OneValue => self.one_value(work, left, right).map(Same::of),
        };
        let unread = work.waited() - waited > self.captured - captured;
        let stopped = match same {
            Err(Wrong::Bound) => return Err(Wrong::Bound),
            Err(Wrong::Missing(Missing::Asked)) => true,
            Ok(Same::No) | Err(_) => unread,
            Ok(_) => false,
        };
        if !stopped {
            return same;
        }
        let Some(question) = work.last_wanted() else {
            return Ok(Same::No);
        };
        Ok(Same::Waits(Residual::Stopped(Box::new(Stopped {
            question,
            left,
            right,
            depth,
            comparison,
            stage,
            under: self.under(read),
        }))))
    }

    /// All this comparison reads under, read by `reader`.
    fn under(&self, reader: Reader<'_, '_>) -> Under {
        Under {
            read: reader.under(()),
            levels: self.levels,
            rows: self.rows.clone(),
        }
    }

    /// Whether every part holds, in order: one that waits holds the rest
    /// back, to be compared once it holds (`Rest`).
    fn parts_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        parts: &[Part],
    ) -> Result<Same, Wrong> {
        let kept = self.kept();
        for (at, part) in parts.iter().enumerate() {
            let same = match *part {
                Part::Values(left, right) => {
                    self.same(work, depth, left, right, Comparison::Same)?
                }
                Part::Matches(taken, left, right) => {
                    work.nested(|work| self.matches_same(work, depth, taken, left, right))?
                }
                Part::Takes(taken, left, right) => {
                    work.nested(|work| self.takes_same(work, depth, taken, left, right))?
                }
                Part::Branches(arm, left, right) => work.nested(|work| {
                    let (left_block, right_block) = (
                        self.reader.world.source(left.0.source),
                        self.reader.world.source(right.0.source),
                    );
                    self.branches_same(
                        work,
                        depth,
                        arm,
                        (left.0, left_block.branch_form(left.1)),
                        (right.0, right_block.branch_form(right.1)),
                    )
                })?,
            };
            let residual = match same {
                Same::Yes => continue,
                Same::No => return Ok(Same::No),
                Same::Waits(residual) => residual,
            };
            let mut all = Vec::with_capacity(3);
            if self.needs.len() > kept {
                all.push(Residual::Needs(self.needs.split_off(kept)));
            }
            all.push(residual);
            if at + 1 < parts.len() {
                all.push(Residual::Rest(Box::new(Rest {
                    parts: parts[at + 1..].to_vec(),
                    depth,
                    under: self.under(self.reader),
                })));
            }
            return Ok(Same::Waits(Residual::of(all, true)));
        }
        Ok(Same::Yes)
    }

    /// Whether two values are of a type of one value (`language/theory.md`,
    /// Eta and Tokens): the type of either, where it is found, as the
    /// property answered (`waiting.rs`). A type not found has more.
    fn one_value(&self, work: &mut Work<'_>, left: Value, right: Value) -> Result<bool, Wrong> {
        for side in [left, right] {
            let type_ = match self.reader.type_of(work, side) {
                Ok(Some(type_)) => type_,
                Err(Wrong::Bound) => return Err(Wrong::Bound),
                Ok(None) | Err(_) => continue,
            };
            let question = self.reader.world.property(
                Property::OneValue,
                type_,
                self.reader.context,
                self.reader.clock,
            );
            if self.reader.answered(work, Wanted::Property(question)) == Some(1) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Two values of which one at least is an `Equal`, by what each
    /// stands for (`equality.rs`): two equalities that did not compare as
    /// written by their rows, and an equality and any other value by its
    /// row. Two equalities met again inside their own rows are one: the
    /// rows are unfoldings, and no finite depth tells them apart.
    fn equalities(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Value,
        right: Value,
    ) -> Result<Same, Wrong> {
        let left = self.reader.weak_head(work, left)?;
        let right = self.reader.weak_head(work, right)?;
        self.both_read(left, right)?;
        let (one, other) = (
            self.reader.as_equality(left),
            self.reader.as_equality(right),
        );
        if one.is_none() && other.is_none() {
            return Ok(Same::No);
        }
        if self.rows.contains(&(left, right)) {
            return Ok(Same::Yes);
        }
        // What a side stands for: a side that is no equality, or whose
        // row does not open, as it is.
        let mut row = |side, equality| match equality {
            Some(equality) => Ok(self.reader.row(work, equality)?.unwrap_or(side)),
            None => Ok::<_, Wrong>(side),
        };
        let (left_row, right_row) = (row(left, one)?, row(right, other)?);
        if (left_row, right_row) == (left, right) {
            return Ok(Same::No);
        }
        self.rows.push((left, right));
        let same = self.same(work, depth, left_row, right_row, Comparison::Same);
        self.rows.pop();
        same
    }

    /// Stops where either of two heads waits on an answer not given yet:
    /// what they are is not known.
    pub(crate) fn both_read(&self, left: Value, right: Value) -> Result<(), Wrong> {
        let store = self.reader.store();
        if store.unanswered(left).is_some() || store.unanswered(right).is_some() {
            return Err(Wrong::Missing(Missing::Asked));
        }
        Ok(())
    }

    /// Whether a value is known to be a proof; a value whose type is not
    /// found is not.
    fn known_proof(&self, work: &mut Work<'_>, value: Value) -> Result<bool, Wrong> {
        match self.reader.is_proof(work, value) {
            Err(Wrong::Bound) => Err(Wrong::Bound),
            Err(_) => Ok(false),
            answer => answer,
        }
    }

    /// How many needs the comparisons so far made.
    fn kept(&self) -> usize {
        self.needs.len()
    }

    /// Drops the needs a comparison that failed made past `kept`.
    fn forget(&mut self, kept: usize) {
        self.needs.truncate(kept);
    }

    /// Two calls of one definition, as written: one where their
    /// arguments are one and their two mentions are one. A comparison
    /// that does not show it, or stops, leaves them to be unfolded.
    fn written_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Value,
        right: Value,
    ) -> Result<Same, Wrong> {
        let store = self.reader.store();
        let (
            Node::Waits {
                head: Head::Global(left_global, left_instance),
                spine: left_spine,
            },
            Node::Waits {
                head: Head::Global(right_global, right_instance),
                spine: right_spine,
            },
        ) = (store.node(left), store.node(right))
        else {
            return Ok(Same::No);
        };
        if left_global != right_global
            || !self.mentions_one(
                work,
                left_global,
                (left_instance, left_spine),
                (right_instance, right_spine),
            )?
        {
            return Ok(Same::No);
        }
        match self.spines_same(
            work,
            depth,
            Head::Global(left_global, left_instance),
            left_spine,
            right_spine,
        ) {
            Err(Wrong::Missing(Missing::Asked)) => Err(Wrong::Missing(Missing::Asked)),
            Err(_) => Ok(Same::No),
            same => same,
        }
    }

    /// Whether two mentions of a definition, under two instances and each
    /// with what eliminates it, are one: as two calls where both are
    /// called, binder levels aside.
    fn mentions_one(
        &mut self,
        work: &mut Work<'_>,
        global: Global,
        (left, left_spine): (Instance, Spine),
        (right, right_spine): (Instance, Spine),
    ) -> Result<bool, Wrong> {
        let store = self.reader.store();
        let called = |spine: Spine| {
            matches!(
                store.eliminations(spine).first(),
                Some(Elimination::Apply(_))
            )
        };
        let kind = if called(left_spine) && called(right_spine) {
            OneKind::Calls
        } else {
            OneKind::Mentions
        };
        self.one(work, global, left, right, kind)
    }

    /// Whether two mentions of `global`, under `left` and `right`, are one
    /// as `kind` asks, and what that needs: a pair whose levels the
    /// comparison relates is one where the block chose it so
    /// (`Wanted::One`, `features/levels.rs`), and then needs its levels to
    /// be as the kind asks.
    fn one(
        &mut self,
        work: &mut Work<'_>,
        global: Global,
        left: Instance,
        right: Instance,
        kind: OneKind,
    ) -> Result<bool, Wrong> {
        if self.levels == Levels::Aside || left == right {
            return Ok(true);
        }
        Ok(
            match self.reader.world.mentions_one(global, left, right, kind)? {
                Pairing::Free => true,
                Pairing::Named => {
                    let pair = self.reader.world.pairs.intern(Pair {
                        global,
                        left,
                        right,
                        kind,
                    });
                    match self.reader.answered(work, Wanted::One(pair)) {
                        None => return Err(Wrong::Missing(Missing::Asked)),
                        Some(0) => false,
                        Some(_) => {
                            self.needs.push(Need::One {
                                global,
                                left,
                                right,
                                kind,
                            });
                            true
                        }
                    }
                }
                Pairing::Unnamed => false,
            },
        )
    }

    /// `compare`, one level down: the two values at their weak heads.
    fn heads(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Value,
        right: Value,
        comparison: Comparison,
    ) -> Result<Same, Wrong> {
        let left = self.reader.weak_head(work, left)?;
        let right = self.reader.weak_head(work, right)?;
        if left == right {
            return Ok(Same::Yes);
        }
        self.both_read(left, right)?;
        // An array fits the list of its cells (`language/memory.md`,
        // Arrays).
        if comparison == Comparison::Fits
            && let Some((array, instance, [held, _])) = self.reader.array_parts(work, left)?
            && self.reader.array_parts(work, right)?.is_none()
            && let Some(cells) = self.reader.cells_type(work, array, instance, held)?
        {
            return self.same(work, depth, cells, right, Comparison::Same);
        }
        let store = self.reader.store();
        match (store.node(left), store.node(right)) {
            (
                Node::Sort {
                    class: left_class,
                    level: left_level,
                },
                Node::Sort {
                    class: right_class,
                    level: right_level,
                },
            ) => {
                // A type belongs to a marked sort by its class, which the
                // rule that places it asks (`language/theory.md`, The
                // class): where a type is asked, a sort fits by its level.
                if comparison == Comparison::Same && left_class != right_class {
                    return Ok(Same::No);
                }
                if self.levels == Levels::Told {
                    self.needs.push(Need::Level(AtMost {
                        lower: left_level,
                        upper: right_level,
                    }));
                    if comparison == Comparison::Same {
                        self.needs.push(Need::Level(AtMost {
                            lower: right_level,
                            upper: left_level,
                        }));
                    }
                }
                Ok(Same::Yes)
            }
            (
                Node::FunctionType {
                    kind: left_kind,
                    closure: left_closure,
                },
                Node::FunctionType {
                    kind: right_kind,
                    closure: right_closure,
                },
            ) => {
                if left_kind != right_kind {
                    return Ok(Same::No);
                }
                let kept = self.reader;
                let (binders, variables) =
                    self.binders_same(work, depth, left_closure, right_closure)?;
                let same = if binders.decided()? {
                    let left_result = self.reader.result(work, left_closure, &variables)?;
                    let right_result = self.reader.result(work, right_closure, &variables)?;
                    self.same(
                        work,
                        depth + variables.len() as u32,
                        left_result,
                        right_result,
                        comparison,
                    )?
                } else {
                    Same::No
                };
                self.reader = kept;
                Ok(same)
            }
            (Node::TupleType(left_closure), Node::TupleType(right_closure)) => {
                let kept = self.reader;
                let (same, _) = self.binders_same(work, depth, left_closure, right_closure)?;
                self.reader = kept;
                Ok(same)
            }
            (Node::Function { closure, .. }, _) => {
                self.eta(work, depth, closure, left, right, false)
            }
            (_, Node::Function { closure, .. }) => {
                self.eta(work, depth, closure, right, left, true)
            }
            (Node::Tuple(left_fields), Node::Tuple(right_fields)) => {
                let left_fields = store.list(left_fields).to_vec();
                let right_fields = store.list(right_fields).to_vec();
                self.all_same(work, depth, &left_fields, &right_fields)
            }
            (Node::Tuple(fields), Node::Waits { .. }) => {
                self.tuple_eta(work, depth, store.list(fields).to_vec(), right)
            }
            (Node::Waits { .. }, Node::Tuple(fields)) => {
                self.tuple_eta(work, depth, store.list(fields).to_vec(), left)
            }
            (
                Node::Rigid {
                    global, arguments, ..
                },
                Node::Waits { .. },
            ) => self.record_eta(work, depth, global, store.list(arguments).to_vec(), right),
            (
                Node::Waits { .. },
                Node::Rigid {
                    global, arguments, ..
                },
            ) => self.record_eta(work, depth, global, store.list(arguments).to_vec(), left),
            (
                Node::Word {
                    type_: left_type,
                    negative: left_negative,
                    magnitude: left_magnitude,
                },
                Node::Word {
                    type_: right_type,
                    negative: right_negative,
                    magnitude: right_magnitude,
                },
            ) => {
                if left_negative != right_negative || left_magnitude != right_magnitude {
                    return Ok(Same::No);
                }
                self.same(work, depth, left_type, right_type, Comparison::Same)
            }
            (
                Node::Proof {
                    proposition: left_proposition,
                },
                Node::Proof {
                    proposition: right_proposition,
                },
            ) => self.same(
                work,
                depth,
                left_proposition,
                right_proposition,
                Comparison::Same,
            ),
            (
                Node::Rigid {
                    global: left_global,
                    instance: left_instance,
                    arguments: left_arguments,
                },
                Node::Rigid {
                    global: right_global,
                    instance: right_instance,
                    arguments: right_arguments,
                },
            ) => {
                if left_global != right_global {
                    return Ok(Same::No);
                }
                let left_arguments = store.list(left_arguments).to_vec();
                let right_arguments = store.list(right_arguments).to_vec();
                // An equality is at every level (`language/theory.md`,
                // Universes): two are one at any levels.
                if self.reader.as_equality(left).is_some() {
                    let kept = std::mem::replace(&mut self.levels, Levels::Aside);
                    let same = self.all_same(work, depth, &left_arguments, &right_arguments);
                    self.levels = kept;
                    return same;
                }
                // A `type` fits another where its covariant levels are at
                // most the other's; a constructor is one with another.
                let former = matches!(
                    self.reader
                        .world
                        .source(left_global.source)
                        .declaration(left_global.member),
                    Some(Declaration::Former { .. })
                );
                let kind = if comparison == Comparison::Fits && former {
                    OneKind::Fits
                } else {
                    OneKind::Mentions
                };
                if !self.one(work, left_global, left_instance, right_instance, kind)? {
                    return Ok(Same::No);
                }
                self.all_same(work, depth, &left_arguments, &right_arguments)
            }
            (
                Node::Waits {
                    head: left_head,
                    spine: left_spine,
                },
                Node::Waits {
                    head: right_head,
                    spine: right_spine,
                },
            ) => {
                // Two mentions of one member are one where their levels
                // are (`language/theory.md`, Universes).
                let same_head = match (left_head, right_head) {
                    (
                        Head::Global(left_global, left_instance),
                        Head::Global(right_global, right_instance),
                    ) => {
                        left_global == right_global
                            && self.mentions_one(
                                work,
                                left_global,
                                (left_instance, left_spine),
                                (right_instance, right_spine),
                            )?
                    }
                    (Head::Join(left), Head::Join(right)) => {
                        self.statements_same(work, depth, left, right)?.decided()?
                    }
                    // Two casts that wait, by their types and their
                    // values: no rule reads the proof.
                    (Head::Cast(left), Head::Cast(right)) => {
                        self.same(work, depth, left.from, right.from, Comparison::Same)?
                            .decided()?
                            && self
                                .same(work, depth, left.to, right.to, Comparison::Same)?
                                .decided()?
                            && self
                                .same(work, depth, left.value, right.value, Comparison::Same)?
                                .decided()?
                    }
                    (left, right) => left == right,
                };
                if !same_head {
                    return self.proofs_matched(
                        work,
                        depth,
                        (left_head, left_spine),
                        (right_head, right_spine),
                    );
                }
                self.spines_same(work, depth, left_head, left_spine, right_spine)
            }
            _ => Ok(Same::No),
        }
    }

    /// The binders of two function or tuple types compared one by one,
    /// each under a variable for those before it, by its type and its
    /// mark, and the variables.
    fn binders_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Closure,
        right: Closure,
    ) -> Result<(Same, Vec<Value>), Wrong> {
        let count = self.reader.binders(left);
        if count != self.reader.binders(right) {
            return Ok((Same::No, Vec::new()));
        }
        let mut variables = Vec::with_capacity(count);
        for index in 0..count {
            let left_type = self.reader.binder_type(work, left, &variables)?;
            let right_type = self.reader.binder_type(work, right, &variables)?;
            let at = depth + index as u32;
            let same = self.same(work, at, left_type, right_type, Comparison::Same)?;
            if !same.decided()? {
                return Ok((Same::No, variables));
            }
            self.reader.depth = at;
            let marks = (
                self.reader.binder_mark(left, index),
                self.reader.binder_mark(right, index),
            );
            // Two marks are one where they hold a value of the type
            // alike, which the class of the type says.
            if marks.0 != marks.1
                && !self
                    .reader
                    .class_at_depth(work, left_type)?
                    .is_some_and(|class| class.alike(marks.0, marks.1))
            {
                return Ok((Same::No, variables));
            }
            let (inside, variable) = self.reader.bound(left_type);
            self.reader = inside;
            variables.push(variable);
        }
        Ok((Same::Yes, variables))
    }

    /// A function compared with a value by eta: both applied to new
    /// variables.
    fn eta(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        closure: Closure,
        function: Value,
        other: Value,
        swapped: bool,
    ) -> Result<Same, Wrong> {
        let kept = self.reader;
        self.reader.depth = depth;
        let (inside, variables) = self.reader.under_binders(work, closure)?;
        self.reader = inside;
        let count = variables.len() as u32;
        let applied = self.reader.apply(work, function, &variables)?;
        let other = self.reader.apply(work, other, &variables)?;
        let (left, right) = if swapped {
            (other, applied)
        } else {
            (applied, other)
        };
        let same = self.same(work, depth + count, left, right, Comparison::Same);
        self.reader = kept;
        same
    }

    fn tuple_eta(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        fields: Vec<Value>,
        other: Value,
    ) -> Result<Same, Wrong> {
        let mut parts = Vec::with_capacity(fields.len());
        for (index, field) in fields.into_iter().enumerate() {
            let projected = self.reader.project(work, other, index as u32)?;
            parts.push(Part::Values(field, projected));
        }
        self.parts_same(work, depth, &parts)
    }

    /// A value of a record compared with a value that waits: field by
    /// field with its projections. A constructor of any other `type` is
    /// no value that waits.
    fn record_eta(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        constructor: crate::values::Global,
        arguments: Vec<Value>,
        other: Value,
    ) -> Result<Same, Wrong> {
        let Some(fields) = self.reader.record_fields(constructor) else {
            return Ok(Same::No);
        };
        if fields == 0 || fields > arguments.len() {
            return Ok(Same::No);
        }
        let first = arguments.len() - fields;
        let mut parts = Vec::with_capacity(fields);
        for (index, field) in arguments[first..].iter().enumerate() {
            let projected = self.reader.project(work, other, index as u32)?;
            parts.push(Part::Values(*field, projected));
        }
        self.parts_same(work, depth, &parts)
    }

    /// Two statements of sequences, each under the names before it: one
    /// where they are the same statement of one term and the values of
    /// what the term can read of its scope are one. A join point or the
    /// rest of a sequence of two terms is another.
    fn statements_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Statement,
        right: Statement,
    ) -> Result<Same, Wrong> {
        if left == right {
            return Ok(Same::Yes);
        }
        let store = self.reader.store();
        let (left, right) = (
            store.statement_closure(left),
            store.statement_closure(right),
        );
        if left.closure.source != right.closure.source
            || left.closure.term.structure() != right.closure.term.structure()
            || left.cursor != right.cursor
            || left.before != right.before
        {
            return Ok(Same::No);
        }
        let block = self.reader.world.source(left.closure.source);
        let range = block.free_range(left.closure.term) + left.before;
        let mut parts = Vec::with_capacity(range as usize);
        for index in 0..range {
            let (Some(one), Some(other)) = (
                store.lookup(left.closure.environment, index),
                store.lookup(right.closure.environment, index),
            ) else {
                return Err(Wrong::Malformed);
            };
            parts.push(Part::Values(one, other));
        }
        self.parts_same(work, depth, &parts)
    }

    /// Two sequences stopped at a statement that takes apart one value.
    /// Of one statement of one term, they are one where they read the
    /// same of their scope; of two terms, where they take the value apart
    /// for the same constructor and have branches for the same others,
    /// and each pair of branches, and the two rests, give one value over
    /// the same new variables.
    fn takes_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        taken: Value,
        left: Statement,
        right: Statement,
    ) -> Result<Same, Wrong> {
        if self.statements_same(work, depth, left, right)?.decided()? {
            return Ok(Same::Yes);
        }
        let store = self.reader.store();
        let (left, right) = (
            store.statement_closure(left),
            store.statement_closure(right),
        );
        let (left_block, right_block) = (
            self.reader.world.source(left.closure.source),
            self.reader.world.source(right.closure.source),
        );
        let (
            Form::Sequence {
                statements: left_statements,
                ..
            },
            Form::Sequence {
                statements: right_statements,
                ..
            },
        ) = (
            left_block.form(left.closure.term),
            right_block.form(right.closure.term),
        )
        else {
            return Err(Wrong::Malformed);
        };
        let (
            Some((
                SequenceStatement::Take {
                    constructor: left_constructor,
                    names: left_names,
                    hypotheses: left_hypotheses,
                    others: left_others,
                    default: left_default,
                    ..
                },
                left_next,
            )),
            Some((
                SequenceStatement::Take {
                    constructor: right_constructor,
                    names: right_names,
                    hypotheses: right_hypotheses,
                    others: right_others,
                    default: right_default,
                    ..
                },
                right_next,
            )),
        ) = (
            left_statements.read(left_statements.at(left.cursor)),
            right_statements.read(right_statements.at(right.cursor)),
        )
        else {
            return Err(Wrong::Malformed);
        };
        let arms = |others: luminus_terms::Branches<'_>, default: Option<luminus_terms::Branch>| {
            others
                .iter()
                .map(|(number, branch)| (Some(number), branch))
                .chain(default.map(|branch| (None, branch)))
                .collect::<Vec<_>>()
        };
        let left_arms = arms(left_others, left_default);
        let right_arms = arms(right_others, right_default);
        // A statement binds its fields, then a proof of each hypothesis.
        let fields = |names: usize, hypotheses: luminus_terms::Terms<'_>| {
            names.checked_sub(hypotheses.len()).ok_or(Wrong::Malformed)
        };
        let left_fields = fields(left_names.len(), left_hypotheses)?;
        if left_constructor != right_constructor
            || left_fields != fields(right_names.len(), right_hypotheses)?
            || left_arms.len() != right_arms.len()
        {
            return Ok(Same::No);
        }
        for ((left_number, left_arm), (right_number, right_arm)) in
            left_arms.into_iter().zip(right_arms)
        {
            if left_number != right_number {
                return Ok(Same::No);
            }
            let arm = Arm {
                taken,
                constructor: left_number,
            };
            let same = self.branches_same(
                work,
                depth,
                arm,
                (left.closure, left_block.branch_form(left_arm)),
                (right.closure, right_block.branch_form(right_arm)),
            )?;
            if !same.decided()? {
                return Ok(Same::No);
            }
        }
        let (inside, variables) = Reader {
            depth,
            ..self.reader
        }
        .under_fields(work, taken, Some(left_constructor), left_fields)?;
        let rest = |statement: crate::values::StatementClosure,
                    (hypotheses, names): (luminus_terms::Terms<'_>, usize),
                    next: luminus_terms::StatementCursor,
                    work: &mut Work<'_>| {
            let environment = self.reader.fields_and_proofs(
                work,
                statement.closure,
                &variables,
                left_fields,
                hypotheses,
            )?;
            self.reader.sequence_from(
                work,
                Closure {
                    environment,
                    ..statement.closure
                },
                (next.word(), statement.before + names as u32),
                None,
            )
        };
        let one = rest(left, (left_hypotheses, left_names.len()), left_next, work)?;
        let other = rest(
            right,
            (right_hypotheses, right_names.len()),
            right_next,
            work,
        )?;
        let kept = std::mem::replace(&mut self.reader, inside);
        let same = self.same(
            work,
            depth + left_fields as u32,
            one,
            other,
            Comparison::Same,
        );
        self.reader = kept;
        Ok(Same::of(same?.decided()?))
    }

    /// Two `match`es that wait on one value (`language/theory.md`,
    /// Conversion and equality). Of one term, they are one where they read
    /// the same of their scope: each variable its branches read, and a
    /// variable read only through fields at those fields. Of two terms,
    /// where they have branches for the same constructors and each pair of
    /// branches gives one value over the same new variables (`branches_same`).
    fn matches_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        taken: Value,
        left: Closure,
        right: Closure,
    ) -> Result<Same, Wrong> {
        if left.source == right.source && left.term.structure() == right.term.structure() {
            let block = self.reader.world.source(left.source);
            let store = self.reader.store();
            let mut parts = Vec::new();
            for (index, field) in branches_read(block, left.term) {
                let (Some(mut one), Some(mut other)) = (
                    store.lookup(left.environment, index),
                    store.lookup(right.environment, index),
                ) else {
                    return Err(Wrong::Malformed);
                };
                if let Some(field) = field {
                    one = self.reader.project(work, one, field)?;
                    other = self.reader.project(work, other, field)?;
                }
                parts.push(Part::Values(one, other));
            }
            return self.parts_same(work, depth, &parts);
        }
        self.arms_same(work, depth, taken, left, right)
    }

    /// Two branches, each read as evaluation reads a branch taken: its
    /// fields new variables, one for one, bound with their types where
    /// those are found (`Reader::under_fields`), and each hypothesis a
    /// proof of what it states, which no rule reads.
    fn branches_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        arm: Arm,
        (left, left_form): (Closure, luminus_terms::BranchForm<'_>),
        (right, right_form): (Closure, luminus_terms::BranchForm<'_>),
    ) -> Result<Same, Wrong> {
        let fields = left_form.fields();
        if fields != right_form.fields() {
            return Ok(Same::No);
        }
        let (inside, variables) = Reader {
            depth,
            ..self.reader
        }
        .under_fields(work, arm.taken, arm.constructor, fields)?;
        let read = |closure: Closure, form: luminus_terms::BranchForm<'_>, work: &mut Work<'_>| {
            let environment = self.reader.fields_and_proofs(
                work,
                closure,
                &variables,
                fields,
                form.hypotheses,
            )?;
            self.reader.evaluate(
                work,
                closure.source,
                closure.instance,
                environment,
                form.body,
            )
        };
        let one = read(left, left_form, work)?;
        let other = read(right, right_form, work)?;
        let kept = std::mem::replace(&mut self.reader, inside);
        let same = self.same(work, depth + fields as u32, one, other, Comparison::Same);
        self.reader = kept;
        same
    }

    /// Two `match`es of two terms, branch by branch.
    fn arms_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        taken: Value,
        left: Closure,
        right: Closure,
    ) -> Result<Same, Wrong> {
        let left_block = self.reader.world.source(left.source);
        let right_block = self.reader.world.source(right.source);
        let (
            Form::Match {
                branches: left_branches,
                default: left_default,
                ..
            },
            Form::Match {
                branches: right_branches,
                default: right_default,
                ..
            },
        ) = (left_block.form(left.term), right_block.form(right.term))
        else {
            return Err(Wrong::Malformed);
        };
        let left_arms: Vec<(Option<u32>, luminus_terms::Branch)> = left_branches
            .iter()
            .map(|(number, branch)| (Some(number), branch))
            .chain(left_default.map(|branch| (None, branch)))
            .collect();
        let right_arms: Vec<(Option<u32>, luminus_terms::Branch)> = right_branches
            .iter()
            .map(|(number, branch)| (Some(number), branch))
            .chain(right_default.map(|branch| (None, branch)))
            .collect();
        if left_arms.len() != right_arms.len() {
            return Ok(Same::No);
        }
        let mut parts = Vec::with_capacity(left_arms.len());
        for ((left_number, left_arm), (right_number, right_arm)) in
            left_arms.into_iter().zip(right_arms)
        {
            if left_number != right_number {
                return Ok(Same::No);
            }
            let arm = Arm {
                taken,
                constructor: left_number,
            };
            parts.push(Part::Branches(arm, (left, left_arm), (right, right_arm)));
        }
        self.parts_same(work, depth, &parts)
    }

    fn all_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: &[Value],
        right: &[Value],
    ) -> Result<Same, Wrong> {
        if left.len() != right.len() {
            return Ok(Same::No);
        }
        let parts: Vec<Part> = left
            .iter()
            .zip(right)
            .map(|(left, right)| Part::Values(*left, *right))
            .collect();
        self.parts_same(work, depth, &parts)
    }

    /// Two `match`es on proofs of one proposition, by their motives and
    /// branches only: each value that waits at its first `match` on a
    /// proof, and what is done to each after it.
    fn proofs_matched(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        (left_head, left_spine): (Head, Spine),
        (right_head, right_spine): (Head, Spine),
    ) -> Result<Same, Wrong> {
        let store = self.reader.store();
        let left = store.eliminations(left_spine);
        let right = store.eliminations(right_spine);
        let first = |eliminations: &[Elimination]| {
            eliminations
                .iter()
                .position(|elimination| matches!(elimination, Elimination::Match(_)))
        };
        let (Some(left_at), Some(right_at)) = (first(&left), first(&right)) else {
            return Ok(Same::No);
        };
        let before = |eliminations: &[Elimination]| {
            eliminations.iter().fold(Spine::NONE, |spine, elimination| {
                store.extend(spine, *elimination)
            })
        };
        let (left_before, right_before) = (before(&left[..left_at]), before(&right[..right_at]));
        let scrutinee = |head, spine| store.value(Node::Waits { head, spine });
        if !self.known_proof(work, scrutinee(left_head, left_before))?
            || !self.known_proof(work, scrutinee(right_head, right_before))?
        {
            return Ok(Same::No);
        }
        self.eliminations_same(
            work,
            depth,
            (left_head, left_before),
            &left[left_at..],
            &right[right_at..],
        )
    }

    /// Two spines of two values that wait, the left on `head`.
    fn spines_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        head: Head,
        left: Spine,
        right: Spine,
    ) -> Result<Same, Wrong> {
        let store = self.reader.store();
        let left = store.eliminations(left);
        let right = store.eliminations(right);
        self.eliminations_same(work, depth, (head, Spine::NONE), &left, &right)
    }

    /// Two lists of eliminations, one for one; the left one done to the
    /// value that waits on `head` with `spine` done to it, which each
    /// `match` and each statement that takes a value apart takes apart
    /// as it stands there.
    fn eliminations_same(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        (head, mut spine): (Head, Spine),
        left: &[Elimination],
        right: &[Elimination],
    ) -> Result<Same, Wrong> {
        let store = self.reader.store();
        if left.len() != right.len() {
            return Ok(Same::No);
        }
        let eliminations = left;
        let mut parts = Vec::new();
        // The value each elimination is done to, made only where one
        // takes it apart: `spine` holds the eliminations before `built`.
        let mut built = 0;
        let mut taken = |at: usize| {
            for elimination in &eliminations[built..at] {
                spine = store.extend(spine, *elimination);
            }
            built = at;
            store.value(Node::Waits { head, spine })
        };
        for (at, (&left, &right)) in left.iter().zip(right).enumerate() {
            let one = match (left, right) {
                (Elimination::Apply(left), Elimination::Apply(right))
                    if store.list(left).len() == store.list(right).len() =>
                {
                    let pairs = store.list(left).iter().zip(store.list(right));
                    parts.extend(pairs.map(|(left, right)| Part::Values(*left, *right)));
                    true
                }
                (Elimination::Project(left), Elimination::Project(right)) => left == right,
                (
                    Elimination::Field { field: left, .. },
                    Elimination::Field { field: right, .. },
                ) => left == right,
                (Elimination::Match(left), Elimination::Match(right)) => {
                    parts.push(Part::Matches(taken(at), left, right));
                    true
                }
                (Elimination::Take(left), Elimination::Take(right)) => {
                    parts.push(Part::Takes(taken(at), left, right));
                    true
                }
                _ => false,
            };
            // The parts before two that differ are compared, and then
            // the two are not one.
            if !one {
                self.parts_same(work, depth, &parts)?;
                return Ok(Same::No);
            }
        }
        self.parts_same(work, depth, &parts)
    }
}

/// The variables of its scope the branches of a `match` read, by index
/// from the innermost, each with the one field it is read at where every
/// read of it is a projection of that field. The scrutinee is not walked:
/// its value is compared as what the `match` waits on, and the motive is
/// no part of the value. A walk of the branches on a stack of its own,
/// flat.
///
/// Time: O(the nodes of the branches). Space: the variables read.
fn branches_read(
    block: &luminus_terms::Block,
    term: luminus_terms::Term,
) -> Vec<(u32, Option<u32>)> {
    let mut pending: Vec<(luminus_terms::Term, u32)> = Vec::new();
    if let Form::Match {
        branches, default, ..
    } = block.form(term)
    {
        for branch in branches.iter().map(|(_, branch)| branch).chain(default) {
            pending.extend(block.branch_form(branch).parts());
        }
    }
    // The field each variable is read at, or none where it is read whole.
    let mut read: Vec<(u32, Option<u32>)> = Vec::new();
    let mut note =
        |index: u32, field: Option<u32>| match read.iter_mut().find(|(at, _)| *at == index) {
            Some((_, kept)) if *kept != field => *kept = None,
            Some(_) => {}
            None => read.push((index, field)),
        };
    while let Some((term, under)) = pending.pop() {
        match block.form(term) {
            Form::Variable(index) if index >= under => note(index - under, None),
            Form::Projection { value, field } => match block.form(value) {
                Form::Variable(index) if index >= under => note(index - under, Some(field)),
                _ => pending.push((value, under)),
            },
            form => form.parts(|branch| block.branch_form(branch), &mut |part, inside| {
                pending.push((part, under + inside));
            }),
        }
    }
    read.sort_unstable();
    read
}
