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
//! rule that asked tells the block's table (`features/conversion.rs`,
//! `table.rs`), or, for what is at every level, holds them all
//! (`Levels::Aside`; `language/theory.md`, Universes). A comparison that
//! fails needs nothing. That is the one way two comparisons differ.
//!
//! **Kinds.** The kind of a function type that writes none is a site of
//! its block, which the block whole decides (`KindAt`). A comparison that
//! says its needs does not read it: two function types are one where
//! their kinds are, and it needs that of the block's end, as a fact about
//! levels (`Need::KindIs`, `Need::KindsOne`), which checks it against the
//! kinds found and blames the member that needed it
//! (`features/block.rs`, `settle`). One that holds its facts reads the
//! kinds (`Reader::kind`).
//!
//! **Holes.** A comparison that requires (`Holes::Require`) opens each
//! side no further than a hole at its head; where it meets one, it needs
//! the two sides to compare as it compares there (`Need::Unify`), which
//! the rule that asked requires as `Unify`, and goes on: it solves
//! nothing itself. So does it with a pair that mentions a hole anywhere,
//! but the pair the rule for `Unify` compares in its own task: a part of
//! the pair may wait on a hole's value, and a wait inside the comparison
//! would hold every other part of it, which may be what tells the hole.
//! The rule for `Unify` takes the pair apart one layer, and each part
//! that mentions a hole is a `Unify` of its own, as Agda postpones each
//! argument of a rigid pair that blocks apart from the others. A
//! comparison that tests (`Holes::Wait`) reads the hole's head and waits
//! until the hole is told (`holes.rs`). Two calls are compared as
//! written by a test where either mentions a hole: a value written with
//! holes waits on them wherever it is read, told or not, so a shortcut
//! that refused them would unfold every call the elaborator writes, and
//! one of a recursive definition on a variable without end.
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
//! **Waiting.** Each function that may read an answer is a waiting
//! function (`#[waits]`): a comparison that reads an answer its rule
//! holds no reply to waits there in place for it (`waiting.rs`), and
//! goes on with it. A comparison is a `Copy` value (`Comparing`): what it
//! reads, and what it does with the facts about levels. The needs it
//! makes are a persistent array of the world (`Array`), handed down and
//! given back extended where a comparison holds: a way that fails
//! gives back none, and what it pushed is dropped. The pairs of
//! equalities it compares by their rows are a slice frozen in the run's
//! region, handed down.
//!
//! Time: O(the parts compared), with the computation each weak head
//! costs; a question of a class for each binder whose two marks differ,
//! and the type of the value two branches take apart, each read once.

use luminus_rules::{Array, ContentOrder, FrozenArray, InRun, Region, waits};
use luminus_structures::Identity as _;
use luminus_terms::{
    Branch, Declaration, Form, OneKind, SequenceStatement, StatementCursor, Terms,
};

use crate::evaluate::Reader;
use crate::features::properties::{Answered, Property};
use crate::holes::Holes;
use crate::universes::Pairing;
use crate::values::{
    Closure, Elimination, FunctionKind, Global, Head, Instance, Level, Node, ReadUnder, Sides,
    Spine, Statement, StatementClosure, Value, Waiting, WeakHead,
};
use crate::waiting::{Wanted, caught};
use crate::world::Wrong;

/// A fact about levels a comparison needs: `lower` at most `upper`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct AtMost {
    pub lower: Level,
    pub upper: Level,
}

/// A fact about levels a comparison needs to hold: the rule that asked
/// for the comparison tells it to the block's table.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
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
    /// That the kind at a site of the block (`KindAt`), which a
    /// comparison that keeps what it needs does not read, is `kind`: the
    /// block's end checks it, as it reads the facts about levels.
    KindIs(luminus_rules::Name, luminus_terms::Kind),
    /// That the kinds at two sites of the block are one.
    KindsOne(luminus_rules::Name, luminus_rules::Name),
    /// That two values, one at least a hole whose head was not read,
    /// compare as the comparison did where it met them (`holes.rs`), in its
    /// mode and with its levels: each as it stands, so that what is
    /// written of it keeps its folded form; the reader opens it as the
    /// comparison did, by the clock it carries.
    Unify(ReadUnder<Sides>, Comparison, Levels),
}

/// What a comparison does with the facts about levels it meets, and
/// with the kinds at sites of the block.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub enum Levels {
    /// It needs them (`Need`): a kind at a site too, which it does not
    /// read, as the block whole decides it.
    Told,
    /// Every one holds, and two mentions of one member are one at any
    /// levels: for what is at every level (`language/theory.md`,
    /// Universes). A kind at a site is read (`KindAt`).
    Aside,
}

/// A part of a comparison whose parts must all hold, read at its depth.
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub(crate) enum Part {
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
#[derive(Clone, Copy, Debug, luminus_rules::Identity)]
pub(crate) struct Arm {
    taken: Value,
    constructor: Option<u32>,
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub enum Comparison {
    /// One value.
    Same,
    /// The left fits where the right is asked: a sort at a level as low
    /// or lower, a function type by its result.
    Fits,
}

/// A comparison in work: what it reads, and what it does with the facts
/// about levels it meets. What it needs and the pairs of equalities it
/// compares by their rows are handed to each call.
#[derive(Clone, Copy)]
pub(crate) struct Comparing<'w, 'b> {
    pub(crate) reader: Reader<'w, 'b>,
    levels: Levels,
    holes: Holes,
    /// The pair the rule for `Unify` compares in its own task, where it
    /// is that rule's comparison (`same`).
    own: Option<(Value, Value)>,
}

impl<'w, 'b> Reader<'w, 'b> {
    /// Whether `left` and `right`, read at `depth` variables, compare as
    /// `comparison` asks, every fact about levels aside.
    #[waits]
    pub fn compare(
        self,
        depth: u32,
        left: Value,
        right: Value,
        comparison: Comparison,
    ) -> Result<bool, Wrong> {
        if left.identical(&right) {
            return Ok(true);
        }
        let comparing = Comparing::new(self, Levels::Aside, Holes::Wait);
        let same = comparing
            .same(Array::new(), &[], depth, (left, right), comparison)
            .await?;
        Ok(same.is_some())
    }
}

impl<'w> InRun<'w> for Comparing<'w, '_> {
    fn region(self) -> Region<'w> {
        self.reader.region
    }
}

impl<'w, 'b> Comparing<'w, 'b> {
    /// A comparison read by `reader`, which does with the facts about
    /// levels it meets what `levels` says, and with the holes it meets
    /// what `holes` says.
    pub(crate) fn new(reader: Reader<'w, 'b>, levels: Levels, holes: Holes) -> Self {
        Comparing {
            reader,
            levels,
            holes,
            own: None,
        }
    }

    /// This comparison, as the rule for `Unify` makes it of the pair
    /// `own`, which it compares in its own task.
    pub(crate) fn of_own(self, own: (Value, Value)) -> Self {
        Comparing {
            own: Some(own),
            ..self
        }
    }

    /// This comparison, read by `reader`.
    fn reading(self, reader: Reader<'w, 'b>) -> Self {
        Comparing { reader, ..self }
    }

    /// Whether `left` and `right`, read at `depth` variables, compare as
    /// `comparison` asks: by each way, in order, until one shows them
    /// one. Where one does, `needs` extended with what it needs; none
    /// where none does. `rows` are the pairs of equalities compared
    /// around it by their rows.
    #[waits]
    pub(crate) fn same(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        (left, right): (Value, Value),
        comparison: Comparison,
    ) -> Result<Option<Array<Need>>, Wrong> {
        if left.identical(&right) {
            return Ok(Some(needs));
        }
        let comparing = self.reading(Reader {
            depth,
            ..self.reader
        });
        // A side at a hole is given to `Unify` with the other as it
        // stands. Two calls of one definition are compared as written
        // before either is opened, and a side is opened only after, so a
        // call is not unfolded where it is met with a hole or with a call
        // of the same definition: for a recursive definition on a
        // variable, that would not end.
        if self.holes == Holes::Require {
            let reader = comparing.reader;
            if at_hole(reader, left) || at_hole(reader, right) {
                let unify = Need::Unify(reader.under(Sides(left, right)), comparison, self.levels);
                return Ok(Some(needs.with(unify, &reader.world.kept)));
            }
            // A pair that mentions a hole is given to `Unify` as a pair of
            // its own, but the pair that rule compares in its own task
            // (`own`): a part of it may read a hole's value, and a wait
            // there would hold every other part, which may be what tells
            // the hole.
            let world = reader.world;
            let own = self
                .own
                .is_some_and(|(one, other)| one.identical(&left) && other.identical(&right));
            if !own && (world.mentions_hole(left) || world.mentions_hole(right)) {
                let unify = Need::Unify(reader.under(Sides(left, right)), comparison, self.levels);
                return Ok(Some(needs.with(unify, &world.kept)));
            }
            let written = comparing
                .stage(
                    needs,
                    rows,
                    Stage::Written,
                    depth,
                    (left, right),
                    comparison,
                )
                .await?;
            if written.is_some() {
                return Ok(written);
            }
            // A hole met behind a side is given with that side opened to
            // it, the other as it stands.
            let opened = reader.weak_head_where(left, Holes::Require).await?;
            let met = match at_hole(reader, opened) {
                true => Some((opened, right)),
                false => {
                    let opened = reader.weak_head_where(right, Holes::Require).await?;
                    at_hole(reader, opened).then_some((left, opened))
                }
            };
            if let Some(pair) = met {
                let unify =
                    Need::Unify(reader.under(Sides(pair.0, pair.1)), comparison, self.levels);
                return Ok(Some(needs.with(unify, &reader.world.kept)));
            }
        }
        // Where it requires, the first way was tried above.
        let first = match self.holes {
            Holes::Require => 1,
            Holes::Wait => 0,
        };
        for index in first..STAGES.len() {
            // A way that fails gives back none: what it pushed to `needs`
            // is no part of the array the next way extends.
            let same = comparing
                .stage(needs, rows, STAGES[index], depth, (left, right), comparison)
                .await?;
            if same.is_some() {
                return Ok(same);
            }
        }
        Ok(None)
    }

    /// One way two values may be shown one; a way that fails having
    /// met a fault does not show them one.
    #[waits]
    fn stage(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        stage: Stage,
        depth: u32,
        (left, right): (Value, Value),
        comparison: Comparison,
    ) -> Result<Option<Array<Need>>, Wrong> {
        let same = match stage {
            Stage::Written => self.written_same(needs, rows, depth, left, right).await,
            Stage::Heads => {
                self.heads(needs, rows, depth, (left, right), comparison)
                    .await
            }
            Stage::Linear => self.linear_same(needs, rows, depth, left, right).await,
            Stage::Equalities => self.equalities(needs, rows, depth, left, right).await,
            // Two proofs of one proposition.
            Stage::Proofs => match self.known_proof(left).await {
                Ok(true) => self.known_proof(right).await,
                other => other,
            }
            .map(|holds| holds.then_some(needs)),
            // Two values of a type of one value.
            Stage::OneValue => self
                .one_value(left, right)
                .await
                .map(|holds| holds.then_some(needs)),
        };
        Ok(caught(same)?.unwrap_or(None))
    }

    /// Whether every part holds, in order.
    #[waits]
    fn parts_same(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        parts: &'w [Part],
    ) -> Result<Option<Array<Need>>, Wrong> {
        let mut needs = needs;
        for index in 0..parts.len() {
            let same = match parts[index] {
                Part::Values(left, right) => {
                    self.same(needs, rows, depth, (left, right), Comparison::Same)
                        .await?
                }
                Part::Matches(taken, left, right) => {
                    self.matches_same(needs, rows, depth, taken, (left, right))
                        .await?
                }
                Part::Takes(taken, left, right) => {
                    self.takes_same(needs, rows, depth, taken, (left, right))
                        .await?
                }
                Part::Branches(arm, left, right) => {
                    self.branches_same(needs, rows, depth, arm, (left, right))
                        .await?
                }
            };
            match same {
                Some(extended) => needs = extended,
                None => return Ok(None),
            }
        }
        Ok(Some(needs))
    }

    /// Whether two values are of a type of one value (`language/theory.md`,
    /// Eta and Tokens): the type of either, where it is found, as the
    /// property answered (`waiting.rs`). A type not found has more.
    #[waits]
    fn one_value(self, left: Value, right: Value) -> Result<bool, Wrong> {
        let reader = self.reader;
        for index in 0..2 {
            let side = [left, right][index];
            let found = reader.type_of(side).await;
            let Ok(Some(type_)) = caught(found)? else {
                continue;
            };
            let question =
                reader
                    .world
                    .property(Property::OneValue, type_, reader.context, reader.clock);
            let answer: Answered = reader.reply(Wanted::Property(question)).await?;
            if answer.0 == 1 {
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
    #[waits]
    fn equalities(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        left: Value,
        right: Value,
    ) -> Result<Option<Array<Need>>, Wrong> {
        let reader = self.reader;
        let left = reader.weak_head(left).await?;
        let right = reader.weak_head(right).await?;
        let (one, other) = (reader.as_equality(left), reader.as_equality(right));
        if one.is_none() && other.is_none() {
            return Ok(None);
        }
        if rows
            .iter()
            .any(|(one, other)| one.identical(&left.value()) && other.identical(&right.value()))
        {
            return Ok(Some(needs));
        }
        // What a side stands for: a side that is no equality, or whose
        // row does not open, as it is.
        let left_row = match one {
            Some(equality) => reader.row(equality).await?.unwrap_or(left.value()),
            None => left.value(),
        };
        let right_row = match other {
            Some(equality) => reader.row(equality).await?.unwrap_or(right.value()),
            None => right.value(),
        };
        if left_row.identical(&left.value()) && right_row.identical(&right.value()) {
            return Ok(None);
        }
        let inside = self.with(rows, (left.value(), right.value()));
        self.same(
            needs,
            inside,
            depth,
            (left_row, right_row),
            Comparison::Same,
        )
        .await
    }

    /// Whether two kinds of function types are one. A kind at a site of
    /// the block is read where the comparison keeps nothing it needs,
    /// and needed of the block's end where it keeps them (`Levels`).
    #[waits]
    fn kinds_same(
        self,
        needs: Array<Need>,
        left: FunctionKind,
        right: FunctionKind,
    ) -> Result<Option<Array<Need>>, Wrong> {
        let kept = &self.reader.world.kept;
        if self.levels == Levels::Aside {
            let left = self.reader.kind(left).await?;
            let right = self.reader.kind(right).await?;
            return Ok((left == right).then_some(needs));
        }
        Ok(kinds_one(left, right).map(|need| match need {
            Some(need) => needs.with(need, kept),
            None => needs,
        }))
    }

    /// Whether a value is known to be a proof; a value whose type is not
    /// found is not.
    #[waits]
    fn known_proof(self, value: Value) -> Result<bool, Wrong> {
        let reader = self.reader;
        let proof = reader.is_proof(value).await;
        Ok(caught(proof)?.unwrap_or(false))
    }

    /// Two calls of one definition, as written: one where their
    /// arguments are one and their two mentions are one. A comparison
    /// that does not show it leaves them to be unfolded.
    #[waits]
    fn written_same(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        left: Value,
        right: Value,
    ) -> Result<Option<Array<Need>>, Wrong> {
        // A test reads each hole at a head through first, so two calls
        // written with holes are compared as the calls they were told.
        let (left, right) = match self.holes {
            Holes::Wait => (
                self.reader.holes_read(left).await?.value(),
                self.reader.holes_read(right).await?.value(),
            ),
            Holes::Require => (left, right),
        };
        let store = self.reader.store();
        let (
            Node::Waits {
                head: Waiting::Head(Head::Global(left_global, left_instance)),
                spine: left_spine,
            },
            Node::Waits {
                head: Waiting::Head(Head::Global(right_global, right_instance)),
                spine: right_spine,
            },
        ) = (
            store.node_as_it_stands(left),
            store.node_as_it_stands(right),
        )
        else {
            return Ok(None);
        };
        if left_global != right_global {
            return Ok(None);
        }
        // A call that never opens, of an `external`, is compared by its
        // arguments where heads are compared, which gives a pair met at a
        // hole to `Unify`: a declared former is injective
        // (`language/theory.md`, Declared formers). The shortcut is for a
        // call that would open, and would wait on such a hole.
        if !matches!(
            self.reader.declaration_whole(left_global).await?,
            Some((Declaration::Definition { .. }, _))
        ) {
            return Ok(None);
        }
        // The shortcut never decides a hole (`holes.rs`): where a side
        // mentions one, it tests, reading each hole it meets once told.
        let world = self.reader.world;
        let comparing = match world.mentions_hole(left) || world.mentions_hole(right) {
            true => Comparing {
                holes: Holes::Wait,
                ..self
            },
            false => self,
        };
        let Some(needs) = self.mentions_one(
            needs,
            left_global,
            (left_instance, left_spine),
            (right_instance, right_spine),
        )?
        else {
            return Ok(None);
        };
        let same = comparing
            .spines_same(
                needs,
                rows,
                depth,
                Head::Global(left_global, left_instance),
                (left_spine, right_spine),
            )
            .await;
        Ok(caught(same)?.unwrap_or(None))
    }

    /// Whether two mentions of a definition, under two instances and each
    /// with what eliminates it, are one: as two calls where both are
    /// called, binder levels aside. Where they are, `needs` extended with
    /// what that needs.
    fn mentions_one(
        self,
        needs: Array<Need>,
        global: Global,
        (left, left_spine): (Instance, Spine),
        (right, right_spine): (Instance, Spine),
    ) -> Result<Option<Array<Need>>, Wrong> {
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
        self.one(needs, global, (left, right), kind)
    }

    /// Whether two mentions of `global`, under `left` and `right`, are one
    /// as `kind` asks, and `needs` extended with what that needs: a pair
    /// whose levels the comparison relates is one where the block's levels
    /// make it so, which the block's table holds or refuses (`table.rs`).
    fn one(
        self,
        needs: Array<Need>,
        global: Global,
        (left, right): (Instance, Instance),
        kind: OneKind,
    ) -> Result<Option<Array<Need>>, Wrong> {
        if self.levels == Levels::Aside || left == right {
            return Ok(Some(needs));
        }
        Ok(
            match self.reader.world.mentions_one(global, left, right, kind)? {
                Pairing::Free => Some(needs),
                Pairing::Named => {
                    let need = Need::One {
                        global,
                        left,
                        right,
                        kind,
                    };
                    Some(needs.with(need, &self.reader.world.kept))
                }
                Pairing::Unnamed => None,
            },
        )
    }

    /// `same`, one level down: the two values at their weak heads.
    #[waits]
    fn heads(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        (left, right): (Value, Value),
        comparison: Comparison,
    ) -> Result<Option<Array<Need>>, Wrong> {
        let reader = self.reader;
        let left = reader.weak_head(left).await?;
        let right = reader.weak_head(right).await?;
        if left.value().identical(&right.value()) {
            return Ok(Some(needs));
        }
        // A variable a binding defines is opened where the other side is
        // not that variable: what it stands for is needed only there
        // (`holes.rs`, form C).
        if let Some(opened) = reader.definition_opened(left, right).await? {
            return self
                .same(needs, rows, depth, (opened, right.value()), comparison)
                .await;
        }
        if let Some(opened) = reader.definition_opened(right, left).await? {
            return self
                .same(needs, rows, depth, (left.value(), opened), comparison)
                .await;
        }
        // A call held shut that is no number is opened one step
        // (`computation.rs`, `held_shut`).
        if let Some(held) = reader.held_definition(left)
            && let Some(opened) = self.held_step(held, right.value()).await?
        {
            return self
                .same(needs, rows, depth, (opened, right.value()), comparison)
                .await;
        }
        if let Some(held) = reader.held_definition(right)
            && let Some(opened) = self.held_step(held, left.value()).await?
        {
            return self
                .same(needs, rows, depth, (left.value(), opened), comparison)
                .await;
        }
        // An array fits the list of its cells (`language/memory.md`,
        // Arrays).
        if comparison == Comparison::Fits
            && let Some((array, instance, [held, _])) = reader.array_parts(left.value()).await?
            && reader.array_parts(right.value()).await?.is_none()
            && let Some(cells) = reader.cells_type(array, instance, held).await?
        {
            return self
                .same(needs, rows, depth, (cells, right.value()), Comparison::Same)
                .await;
        }
        if let Some(peeled) = self.successors_peeled(left, right) {
            return match peeled {
                Some(pair) => self.same(needs, rows, depth, pair, comparison).await,
                None => Ok(None),
            };
        }
        let store = reader.store();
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
                    return Ok(None);
                }
                let mut needs = needs;
                if self.levels == Levels::Told {
                    let kept = &reader.world.kept;
                    let at_most = |lower, upper| Need::Level(AtMost { lower, upper });
                    needs = needs.with(at_most(left_level, right_level), kept);
                    if comparison == Comparison::Same {
                        needs = needs.with(at_most(right_level, left_level), kept);
                    }
                }
                Ok(Some(needs))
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
                let Some(needs) = self.kinds_same(needs, left_kind, right_kind).await? else {
                    return Ok(None);
                };
                let Some((needs, inside, variables)) = self
                    .binders_same(needs, rows, depth, (left_closure, right_closure))
                    .await?
                else {
                    return Ok(None);
                };
                let left_result = inside.result(left_closure, variables).await?;
                let right_result = inside.result(right_closure, variables).await?;
                self.reading(inside)
                    .same(
                        needs,
                        rows,
                        depth + variables.len() as u32,
                        (left_result, right_result),
                        comparison,
                    )
                    .await
            }
            (Node::TupleType(left_closure), Node::TupleType(right_closure)) => {
                let same = self
                    .binders_same(needs, rows, depth, (left_closure, right_closure))
                    .await?;
                Ok(same.map(|(needs, _, _)| needs))
            }
            (Node::Function { closure, .. }, _) => {
                self.eta(
                    needs,
                    rows,
                    depth,
                    closure,
                    (left.value(), right.value()),
                    false,
                )
                .await
            }
            (_, Node::Function { closure, .. }) => {
                self.eta(
                    needs,
                    rows,
                    depth,
                    closure,
                    (right.value(), left.value()),
                    true,
                )
                .await
            }
            (Node::Tuple(left_fields), Node::Tuple(right_fields)) => {
                self.all_same(
                    needs,
                    rows,
                    depth,
                    store.list(left_fields),
                    store.list(right_fields),
                )
                .await
            }
            (Node::Tuple(fields), Node::Waits { .. }) => {
                self.tuple_eta(needs, rows, depth, store.list(fields), right.value())
                    .await
            }
            (Node::Waits { .. }, Node::Tuple(fields)) => {
                self.tuple_eta(needs, rows, depth, store.list(fields), left.value())
                    .await
            }
            (
                Node::Rigid {
                    global, arguments, ..
                },
                Node::Waits { .. },
            ) => {
                self.record_eta(
                    needs,
                    rows,
                    depth,
                    global,
                    store.list(arguments),
                    right.value(),
                )
                .await
            }
            (
                Node::Waits { .. },
                Node::Rigid {
                    global, arguments, ..
                },
            ) => {
                self.record_eta(
                    needs,
                    rows,
                    depth,
                    global,
                    store.list(arguments),
                    left.value(),
                )
                .await
            }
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
                    return Ok(None);
                }
                self.same(
                    needs,
                    rows,
                    depth,
                    (left_type, right_type),
                    Comparison::Same,
                )
                .await
            }
            (
                Node::Proof {
                    proposition: left_proposition,
                },
                Node::Proof {
                    proposition: right_proposition,
                },
            ) => {
                self.same(
                    needs,
                    rows,
                    depth,
                    (left_proposition, right_proposition),
                    Comparison::Same,
                )
                .await
            }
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
                    return Ok(None);
                }
                let (left_arguments, right_arguments) =
                    (store.list(left_arguments), store.list(right_arguments));
                // An equality is at every level (`language/theory.md`,
                // Universes): two are one at any levels.
                if reader.as_equality(left).is_some() {
                    let aside = Comparing {
                        levels: Levels::Aside,
                        ..self
                    };
                    return aside
                        .all_same(needs, rows, depth, left_arguments, right_arguments)
                        .await;
                }
                // A `type` fits another where its covariant levels are at
                // most the other's; a constructor is one with another.
                let former = matches!(
                    reader.declaration_whole(left_global).await?,
                    Some((Declaration::Former { .. }, _))
                );
                let kind = if comparison == Comparison::Fits && former {
                    OneKind::Fits
                } else {
                    OneKind::Mentions
                };
                let Some(needs) =
                    self.one(needs, left_global, (left_instance, right_instance), kind)?
                else {
                    return Ok(None);
                };
                self.all_same(needs, rows, depth, left_arguments, right_arguments)
                    .await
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
                        if left_global == right_global {
                            self.mentions_one(
                                needs,
                                left_global,
                                (left_instance, left_spine),
                                (right_instance, right_spine),
                            )?
                        } else {
                            None
                        }
                    }
                    (Head::Join(left), Head::Join(right)) => {
                        self.statements_same(needs, rows, depth, (left, right))
                            .await?
                    }
                    // Two casts that wait, by their types and their
                    // values: no rule reads the proof.
                    (Head::Cast(left), Head::Cast(right)) => {
                        let pairs = [
                            (left.from, right.from),
                            (left.to, right.to),
                            (left.value, right.value),
                        ];
                        let mut same = Some(needs);
                        for index in 0..pairs.len() {
                            let Some(needs) = same else {
                                break;
                            };
                            same = self
                                .same(needs, rows, depth, pairs[index], Comparison::Same)
                                .await?;
                        }
                        same
                    }
                    (left, right) => (left == right).then_some(needs),
                };
                let Some(needs) = same_head else {
                    return self
                        .proofs_matched(
                            needs,
                            rows,
                            depth,
                            (left_head, left_spine),
                            (right_head, right_spine),
                        )
                        .await;
                };
                self.spines_same(needs, rows, depth, left_head, (left_spine, right_spine))
                    .await
            }
            _ => Ok(None),
        }
    }

    /// Two numbers of one `Natural`, one at least more than a value, as
    /// the constructors they stand for (`number_values.rs`, `rigid_parts`):
    /// `.Successor` is injective, so the closed part they share is dropped
    /// from both at once, and the two are compared by what is left; none
    /// where one is `.Zero` and the other is not. Not for a pair of other
    /// values. O(the words of the two closed parts).
    fn successors_peeled(self, left: WeakHead, right: WeakHead) -> Option<Option<(Value, Value)>> {
        let reader = self.reader;
        let store = reader.store();
        let parts = |head: WeakHead| match store.node(head) {
            Node::Natural { natural, magnitude } => Some((natural, magnitude, None)),
            Node::Offset { natural, by, rest } => Some((natural, by, Some(rest))),
            _ => None,
        };
        let ((natural, left_by, left_rest), (other, right_by, right_rest)) =
            (parts(left)?, parts(right)?);
        if natural != other || (left_rest.is_none() && right_rest.is_none()) {
            return None;
        }
        let (left_by, right_by) = (store.words(left_by), store.words(right_by));
        let shared = match luminus_structures::natural::compare(left_by, right_by) {
            std::cmp::Ordering::Greater => right_by,
            _ => left_by,
        };
        if shared.is_empty() {
            return Some(None);
        }
        let less = |by: &[u32], rest: Option<Value>| {
            let by = luminus_structures::natural::difference(by, shared).unwrap_or_default();
            match rest {
                Some(rest) => reader.more(natural, &by, rest),
                None => reader.natural_number(natural, &by),
            }
        };
        Some(Some((less(left_by, left_rest), less(right_by, right_rest))))
    }

    /// The call of a held definition at the bottom of `held`, a value at
    /// its weak head, opened one step against `other`: a call of a number
    /// system's type is an atom of Arithmetic on open arguments, which
    /// conversion never opens, so two are one where their arguments are
    /// (`written_same`); a call of any other type converts as any call
    /// does, its arguments compared as written first, then opened
    /// (`language/theory.md`, Conversion and equality). The call is read by
    /// its own type, never by what eliminates it nor by the other side, so
    /// conversion stays transitive. None where it is not opened, or
    /// `other` stands at a hole.
    #[waits]
    fn held_step(
        self,
        (global, instance, spine): (Global, Instance, Spine),
        other: Value,
    ) -> Result<Option<Value>, Wrong> {
        let reader = self.reader;
        if at_hole(reader, other) {
            return Ok(None);
        }
        let store = reader.store();
        let Some(&called @ Elimination::Apply(_)) = store.eliminations(spine).first() else {
            return Ok(None);
        };
        let call = store.value(Node::Waits {
            head: Waiting::Head(Head::Global(global, instance)),
            spine: store.extend(Spine::NONE, called),
        });
        if reader.of_number_system(call).await? {
            return Ok(None);
        }
        reader.call_opened(global, instance, spine, true).await
    }

    /// The binders of two function or tuple types compared one by one,
    /// each under a variable for those before it, by its type and its
    /// mark. Where they are one, `needs` extended with what that needs,
    /// the reader under them and their variables; none where they are
    /// not.
    #[waits]
    fn binders_same(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        (left, right): (Closure, Closure),
    ) -> Result<Option<(Array<Need>, Reader<'w, 'b>, &'w [Value])>, Wrong> {
        let count = self.reader.binders(left);
        if count != self.reader.binders(right) {
            return Ok(None);
        }
        let mut reader = self.reader;
        let mut needs = needs;
        let mut variables = FrozenArray::new();
        for index in 0..count {
            let left_type = reader.binder_type(left, variables.read()).await?;
            let right_type = reader.binder_type(right, variables.read()).await?;
            let at = depth + index as u32;
            let same = self
                .reading(reader)
                .same(needs, rows, at, (left_type, right_type), Comparison::Same)
                .await?;
            let Some(extended) = same else {
                return Ok(None);
            };
            needs = extended;
            reader.depth = at;
            let marks = (
                reader.binder_mark(left, index),
                reader.binder_mark(right, index),
            );
            // Two marks are one where they hold a value of the type
            // alike, which the class of the type says.
            if marks.0 != marks.1 {
                let class = reader.class_at_depth(left_type).await?;
                if !class.is_some_and(|class| class.alike(marks.0, marks.1)) {
                    return Ok(None);
                }
            }
            let (inside, variable) = reader.bound(left_type);
            reader = inside;
            variables = variables.push(self, variable);
        }
        Ok(Some((needs, reader, variables.read())))
    }

    /// A function compared with a value by eta: both applied to new
    /// variables.
    #[waits]
    fn eta(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        closure: Closure,
        (function, other): (Value, Value),
        swapped: bool,
    ) -> Result<Option<Array<Need>>, Wrong> {
        let reader = Reader {
            depth,
            ..self.reader
        };
        let (inside, variables) = {
            let (inside, found) = reader.under_binders(closure).await?;
            (inside, self.freeze(&found))
        };
        let count = variables.len() as u32;
        let applied = inside.apply(function, variables).await?;
        let other = inside.apply(other, variables).await?;
        let pair = if swapped {
            (other, applied)
        } else {
            (applied, other)
        };
        self.reading(inside)
            .same(needs, rows, depth + count, pair, Comparison::Same)
            .await
    }

    #[waits]
    fn tuple_eta(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        fields: &'w [Value],
        other: Value,
    ) -> Result<Option<Array<Need>>, Wrong> {
        let mut parts = FrozenArray::new();
        for index in 0..fields.len() {
            let projected = self.reader.project(other, index as u32).await?;
            parts = parts.push(self, Part::Values(fields[index], projected));
        }
        self.parts_same(needs, rows, depth, parts.read()).await
    }

    /// A value of a record compared with a value that waits: field by
    /// field with its projections. A constructor of any other `type`, or
    /// of a record that holds itself (`eta_fields`), is no value that
    /// waits.
    #[waits]
    fn record_eta(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        constructor: Global,
        arguments: &'w [Value],
        other: Value,
    ) -> Result<Option<Array<Need>>, Wrong> {
        let Some(fields) = self.reader.eta_fields(constructor).await? else {
            return Ok(None);
        };
        if fields == 0 || fields > arguments.len() {
            return Ok(None);
        }
        let first = arguments.len() - fields;
        let mut parts = FrozenArray::new();
        for index in 0..fields {
            let projected = self.reader.project(other, index as u32).await?;
            parts = parts.push(self, Part::Values(arguments[first + index], projected));
        }
        self.parts_same(needs, rows, depth, parts.read()).await
    }

    /// Two statements of sequences, each under the names before it: one
    /// where they are the same statement of one term and the values of
    /// what the term can read of its scope are one. A join point or the
    /// rest of a sequence of two terms is another.
    #[waits]
    fn statements_same(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        (left, right): (Statement, Statement),
    ) -> Result<Option<Array<Need>>, Wrong> {
        if left.identical(&right) {
            return Ok(Some(needs));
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
            return Ok(None);
        }
        let block = self.reader.world.source(left.closure.source);
        let range = block.free_range(left.closure.term) + left.before;
        let parts = {
            let mut parts = Vec::new();
            for index in 0..range {
                let (Some(one), Some(other)) = (
                    store.lookup(left.closure.environment, index),
                    store.lookup(right.closure.environment, index),
                ) else {
                    return Err(Wrong::Malformed);
                };
                parts.push(Part::Values(one, other));
            }
            self.freeze(&parts)
        };
        self.parts_same(needs, rows, depth, parts).await
    }

    /// Two sequences stopped at a statement that takes apart one value.
    /// Of one statement of one term, they are one where they read the
    /// same of their scope; of two terms, where they take the value apart
    /// for the same constructor and have branches for the same others,
    /// and each pair of branches, and the two rests, give one value over
    /// the same new variables.
    #[waits]
    fn takes_same(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        taken: Value,
        (left, right): (Statement, Statement),
    ) -> Result<Option<Array<Need>>, Wrong> {
        let same = self
            .statements_same(needs, rows, depth, (left, right))
            .await?;
        if same.is_some() {
            return Ok(same);
        }
        let reader = self.reader;
        let store = reader.store();
        let (left, right) = (
            store.statement_closure(left),
            store.statement_closure(right),
        );
        let (left_block, right_block) = (
            reader.world.source(left.closure.source),
            reader.world.source(right.closure.source),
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
        let (left_names, right_names) = (left_names.len(), right_names.len());
        // A statement binds its fields, then a proof of each hypothesis.
        let fields = |names: usize, hypotheses: Terms<'_>| {
            names.checked_sub(hypotheses.len()).ok_or(Wrong::Malformed)
        };
        let left_fields = fields(left_names, left_hypotheses)?;
        let left_arms = arms(self, left_others.iter(), left_default);
        let right_arms = arms(self, right_others.iter(), right_default);
        if left_constructor != right_constructor
            || left_fields != fields(right_names, right_hypotheses)?
            || left_arms.len() != right_arms.len()
        {
            return Ok(None);
        }
        let mut needs = needs;
        for index in 0..left_arms.len() {
            let ((left_number, left_arm), (right_number, right_arm)) =
                (left_arms[index], right_arms[index]);
            if left_number != right_number {
                return Ok(None);
            }
            let arm = Arm {
                taken,
                constructor: left_number,
            };
            let same = self
                .branches_same(
                    needs,
                    rows,
                    depth,
                    arm,
                    ((left.closure, left_arm), (right.closure, right_arm)),
                )
                .await?;
            let Some(extended) = same else {
                return Ok(None);
            };
            needs = extended;
        }
        let (inside, variables) = {
            let (inside, found) = Reader { depth, ..reader }
                .under_fields(taken, Some(left_constructor), left_fields)
                .await?;
            (inside, self.freeze(&found))
        };
        let one = self
            .rest(
                left,
                (left_hypotheses, left_names, left_fields),
                left_next,
                variables,
            )
            .await?;
        let other = self
            .rest(
                right,
                (right_hypotheses, right_names, left_fields),
                right_next,
                variables,
            )
            .await?;
        self.reading(inside)
            .same(
                needs,
                rows,
                depth + left_fields as u32,
                (one, other),
                Comparison::Same,
            )
            .await
    }

    /// The rest of a sequence after a statement that takes a value apart
    /// into `fields` of `variables`, binding `names` with a proof of each
    /// of `hypotheses`.
    #[waits]
    fn rest(
        self,
        statement: StatementClosure,
        (hypotheses, names, fields): (Terms<'w>, usize, usize),
        next: StatementCursor,
        variables: &'w [Value],
    ) -> Result<Value, Wrong> {
        let reader = self.reader;
        let environment = reader.with_fields(statement.closure, variables, fields)?;
        let environment = reader
            .proofs(statement.closure, environment, hypotheses)
            .await?;
        reader
            .sequence_from(
                Closure {
                    environment,
                    ..statement.closure
                },
                (next.word(), statement.before + names as u32),
                None,
            )
            .await
    }

    /// Two `match`es that wait on one value (`language/theory.md`,
    /// Conversion and equality). Of one term, they are one where they read
    /// the same of their scope: each variable its branches read, and a
    /// variable read only through fields at those fields. Of two terms,
    /// where they have branches for the same constructors and each pair of
    /// branches gives one value over the same new variables (`branches_same`).
    #[waits]
    fn matches_same(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        taken: Value,
        (left, right): (Closure, Closure),
    ) -> Result<Option<Array<Need>>, Wrong> {
        if left.source != right.source || left.term.structure() != right.term.structure() {
            return self
                .arms_same(needs, rows, depth, taken, (left, right))
                .await;
        }
        let store = self.reader.store();
        let read = {
            let read = branches_read(self.reader.world.source(left.source), left.term);
            self.freeze(&read)
        };
        let mut parts = FrozenArray::new();
        for at in 0..read.len() {
            let (index, field) = read[at];
            let (Some(mut one), Some(mut other)) = (
                store.lookup(left.environment, index),
                store.lookup(right.environment, index),
            ) else {
                return Err(Wrong::Malformed);
            };
            if let Some(field) = field {
                one = self.reader.project(one, field).await?;
                other = self.reader.project(other, field).await?;
            }
            parts = parts.push(self, Part::Values(one, other));
        }
        self.parts_same(needs, rows, depth, parts.read()).await
    }

    /// Two branches, each read as evaluation reads a branch taken: its
    /// fields new variables, one for one, bound with their types where
    /// those are found (`Reader::under_fields`), and each hypothesis a
    /// proof of what it states, which no rule reads.
    #[waits]
    fn branches_same(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        arm: Arm,
        ((left, left_branch), (right, right_branch)): ((Closure, Branch), (Closure, Branch)),
    ) -> Result<Option<Array<Need>>, Wrong> {
        let reader = Reader {
            depth,
            ..self.reader
        };
        let left_form = reader.world.source(left.source).branch_form(left_branch);
        let right_form = reader.world.source(right.source).branch_form(right_branch);
        let fields = left_form.fields();
        if fields != right_form.fields() {
            return Ok(None);
        }
        let (inside, variables) = {
            let (inside, found) = reader
                .under_fields(arm.taken, arm.constructor, fields)
                .await?;
            (inside, self.freeze(&found))
        };
        let one = self
            .branch_value(left, left_branch, variables, fields)
            .await?;
        let other = self
            .branch_value(right, right_branch, variables, fields)
            .await?;
        self.reading(inside)
            .same(
                needs,
                rows,
                depth + fields as u32,
                (one, other),
                Comparison::Same,
            )
            .await
    }

    /// The value of the body of `branch` of `closure`, its fields the
    /// last `fields` of `variables`, and a proof of each hypothesis.
    #[waits]
    fn branch_value(
        self,
        closure: Closure,
        branch: Branch,
        variables: &'w [Value],
        fields: usize,
    ) -> Result<Value, Wrong> {
        let reader = self.reader;
        let form = reader.world.source(closure.source).branch_form(branch);
        let environment = reader.with_fields(closure, variables, fields)?;
        let environment = reader.proofs(closure, environment, form.hypotheses).await?;
        reader
            .evaluate(closure.source, closure.instance, environment, form.body)
            .await
    }

    /// Two `match`es of two terms, branch by branch.
    #[waits]
    fn arms_same(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        taken: Value,
        (left, right): (Closure, Closure),
    ) -> Result<Option<Array<Need>>, Wrong> {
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
        let left_arms = arms(self, left_branches.iter(), left_default);
        let right_arms = arms(self, right_branches.iter(), right_default);
        if left_arms.len() != right_arms.len() {
            return Ok(None);
        }
        let parts = {
            let mut parts = Vec::with_capacity(left_arms.len());
            for (&(left_number, left_arm), &(right_number, right_arm)) in
                left_arms.iter().zip(right_arms)
            {
                if left_number != right_number {
                    return Ok(None);
                }
                let arm = Arm {
                    taken,
                    constructor: left_number,
                };
                parts.push(Part::Branches(arm, (left, left_arm), (right, right_arm)));
            }
            self.freeze(&parts)
        };
        self.parts_same(needs, rows, depth, parts).await
    }

    #[waits]
    fn all_same(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        left: &'w [Value],
        right: &'w [Value],
    ) -> Result<Option<Array<Need>>, Wrong> {
        if left.len() != right.len() {
            return Ok(None);
        }
        let parts = self.freeze_each(
            left.iter()
                .zip(right)
                .map(|(left, right)| Part::Values(*left, *right)),
        );
        self.parts_same(needs, rows, depth, parts).await
    }

    /// Two `match`es on proofs of one proposition, by their motives and
    /// branches only: each value that waits at its first `match` on a
    /// proof, and what is done to each after it.
    #[waits]
    fn proofs_matched(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        (left_head, left_spine): (Head, Spine),
        (right_head, right_spine): (Head, Spine),
    ) -> Result<Option<Array<Need>>, Wrong> {
        let store = self.reader.store();
        let first = |eliminations: &[Elimination]| {
            eliminations
                .iter()
                .position(|elimination| matches!(elimination, Elimination::Match(_)))
        };
        let before = |eliminations: &[Elimination]| {
            eliminations.iter().fold(Spine::NONE, |spine, elimination| {
                store.extend(spine, *elimination)
            })
        };
        // Each side's spine up to its first `match`, and the
        // eliminations from it.
        let split = |spine: Spine| {
            let eliminations = store.eliminations(spine);
            first(&eliminations).map(|at| {
                (
                    before(&eliminations[..at]),
                    self.freeze(&eliminations[at..]),
                )
            })
        };
        let (Some((left_before, left_rest)), Some((right_before, right_rest))) =
            (split(left_spine), split(right_spine))
        else {
            return Ok(None);
        };
        let scrutinee = |head: Head, spine| {
            store.value(Node::Waits {
                head: head.into(),
                spine,
            })
        };
        if !self.known_proof(scrutinee(left_head, left_before)).await?
            || !self
                .known_proof(scrutinee(right_head, right_before))
                .await?
        {
            return Ok(None);
        }
        self.eliminations_same(
            needs,
            rows,
            depth,
            (left_head, left_before),
            (left_rest, right_rest),
        )
        .await
    }

    /// Two spines of two values that wait, the left on `head`.
    #[waits]
    fn spines_same(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        head: Head,
        (left, right): (Spine, Spine),
    ) -> Result<Option<Array<Need>>, Wrong> {
        let store = self.reader.store();
        let left = self.freeze(&store.eliminations(left));
        let right = self.freeze(&store.eliminations(right));
        self.eliminations_same(needs, rows, depth, (head, Spine::NONE), (left, right))
            .await
    }

    /// Two lists of eliminations, one for one; the left one done to the
    /// value that waits on `head` with `spine` done to it, which each
    /// `match` and each statement that takes a value apart takes apart
    /// as it stands there. The parts before two that differ are
    /// compared, and then the two are not one.
    #[waits]
    fn eliminations_same(
        self,
        needs: Array<Need>,
        rows: &'w [(Value, Value)],
        depth: u32,
        (head, spine): (Head, Spine),
        (left, right): (&'w [Elimination], &'w [Elimination]),
    ) -> Result<Option<Array<Need>>, Wrong> {
        let store = self.reader.store();
        if left.len() != right.len() {
            return Ok(None);
        }
        let mut one = true;
        let parts = {
            let mut parts = Vec::new();
            let eliminations = left;
            // The value each elimination is done to, made only where one
            // takes it apart: `spine` holds the eliminations before
            // `built`.
            let (mut spine, mut built) = (spine, 0);
            let mut taken = |at: usize| {
                for elimination in &eliminations[built..at] {
                    spine = store.extend(spine, *elimination);
                }
                built = at;
                store.value(Node::Waits {
                    head: head.into(),
                    spine,
                })
            };
            for (at, (&left, &right)) in eliminations.iter().zip(right).enumerate() {
                one = match (left, right) {
                    (Elimination::Apply(left), Elimination::Apply(right))
                        if store.list(left).len() == store.list(right).len() =>
                    {
                        let pairs = store.list(left).iter().zip(store.list(right));
                        for (left, right) in pairs {
                            parts.push(Part::Values(*left, *right));
                        }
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
                if !one {
                    break;
                }
            }
            self.freeze(&parts)
        };
        let same = self.parts_same(needs, rows, depth, parts).await?;
        Ok(same.filter(|_| one))
    }
}

/// The arms of a `match`, each branch with the constructor it is for,
/// then the default, with none, frozen where `run` reads.
fn arms<'w>(
    run: impl InRun<'w>,
    branches: impl Iterator<Item = (u32, Branch)>,
    default: Option<Branch>,
) -> &'w [(Option<u32>, Branch)] {
    run.freeze_each(
        branches
            .map(|(number, branch)| (Some(number), branch))
            .chain(default.map(|branch| (None, branch))),
    )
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
    block: crate::sources::SourceTerms<'_>,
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

/// Whether `value` waits on a hole at its head.
fn at_hole(reader: Reader<'_, '_>, value: Value) -> bool {
    matches!(
        reader.store().node_as_it_stands(value),
        Node::Waits {
            head: Waiting::Hole { .. } | Waiting::KindHole { .. },
            ..
        }
    )
}

/// Whether two kinds of function are one where the facts of the block
/// are told, and what that needs: two kinds, the same; a kind at a site
/// of the block, that the block finds it the other, or the two sites one.
/// None where they are two kinds.
pub(crate) fn kinds_one(left: FunctionKind, right: FunctionKind) -> Option<Option<Need>> {
    match (left, right) {
        (FunctionKind::Is(left), FunctionKind::Is(right)) => (left == right).then_some(None),
        (FunctionKind::Site(site), FunctionKind::Is(kind))
        | (FunctionKind::Is(kind), FunctionKind::Site(site)) => {
            Some(Some(Need::KindIs(site, kind)))
        }
        (FunctionKind::Site(one), FunctionKind::Site(other)) => {
            Some((one != other).then_some(Need::KindsOne(one, other)))
        }
    }
}
