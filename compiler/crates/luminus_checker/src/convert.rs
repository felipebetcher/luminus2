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
//! makes and the pairs of equalities it compares by their rows are lists
//! of the run (`Values`), handed down: a way that fails makes its needs
//! in a list of its own, which is dropped.
//!
//! Time: O(the parts compared), with the computation each weak head
//! costs; a question of a class for each binder whose two marks differ,
//! and the type of the value two branches take apart, each read once.

use luminus_rules::{Run, Value as _, Values, waits};
use luminus_terms::{
    Branch, Declaration, Form, OneKind, Read as _, SequenceStatement, StatementCursor, Terms,
};

use crate::evaluate::Reader;
use crate::features::properties::{Answered, Property};
use crate::universes::Pairing;
use crate::values::{
    Closure, Elimination, Global, Head, Instance, Level, Node, Spine, Statement, StatementClosure,
    Value,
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

/// A part of a comparison whose parts must all hold, read at its depth.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Comparison {
    /// One value.
    Same,
    /// The left fits where the right is asked: a sort at a level as low
    /// or lower, a function type by its result.
    Fits,
}

/// A comparison in work: what it reads, and what it does with the facts
/// about levels it meets. What it needs and the pairs of equalities it
/// compares by their rows are lists of the run, handed to each call.
#[derive(Clone, Copy)]
pub(crate) struct Comparing<'w, 'b> {
    pub(crate) reader: Reader<'w, 'b>,
    levels: Levels,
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
        if left == right {
            return Ok(true);
        }
        let comparing = Comparing::new(self, Levels::Aside);
        comparing
            .same(
                Values::new(run),
                Values::new(run),
                depth,
                (left, right),
                comparison,
            )
            .await
    }
}

impl<'w, 'b> Comparing<'w, 'b> {
    /// A comparison read by `reader`, which does with the facts about
    /// levels it meets what `levels` says.
    pub(crate) fn new(reader: Reader<'w, 'b>, levels: Levels) -> Self {
        Comparing { reader, levels }
    }

    /// This comparison, read by `reader`.
    fn reading(self, reader: Reader<'w, 'b>) -> Self {
        Comparing { reader, ..self }
    }

    /// Whether `left` and `right`, read at `depth` variables, compare as
    /// `comparison` asks: by each way, in order, until one shows them
    /// one. What the way that does needs is added to `needs`; `rows` are
    /// the pairs of equalities compared around it by their rows.
    #[waits]
    pub(crate) fn same(
        self,
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        (left, right): (Value, Value),
        comparison: Comparison,
    ) -> Result<bool, Wrong> {
        if left == right {
            return Ok(true);
        }
        let comparing = self.reading(Reader {
            depth,
            ..self.reader
        });
        for index in 0..STAGES.len() {
            // Every fact about levels aside, a way makes no need, so its
            // needs need no list of their own.
            let way = match self.levels {
                Levels::Aside => needs,
                Levels::Told => Values::new(run),
            };
            let same = comparing
                .stage(way, rows, STAGES[index], depth, (left, right), comparison)
                .await?;
            if same {
                if self.levels == Levels::Told {
                    for need in way.read(&run) {
                        needs.push(run, *need);
                    }
                }
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// One way two values may be shown one; a way that fails having
    /// met a fault does not show them one.
    #[waits]
    fn stage(
        self,
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        stage: Stage,
        depth: u32,
        (left, right): (Value, Value),
        comparison: Comparison,
    ) -> Result<bool, Wrong> {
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
            },
            // Two values of a type of one value.
            Stage::OneValue => self.one_value(left, right).await,
        };
        Ok(caught(same)?.unwrap_or(false))
    }

    /// Whether every part holds, in order.
    #[waits]
    fn parts_same(
        self,
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        parts: Values<Part>,
    ) -> Result<bool, Wrong> {
        for part in parts {
            let same = match part {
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
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether two values are of a type of one value (`language/theory.md`,
    /// Eta and Tokens): the type of either, where it is found, as the
    /// property answered (`waiting.rs`). A type not found has more.
    #[waits]
    fn one_value(self, left: Value, right: Value) -> Result<bool, Wrong> {
        let reader = self.reader;
        for index in 0..2 {
            let side = [left, right][index];
            let found = reader.plain(move |work| reader.type_of(work, side)).await;
            let Ok(Some(type_)) = caught(found)? else {
                continue;
            };
            let question =
                reader
                    .world
                    .property(Property::OneValue, type_, reader.context, reader.clock);
            let answer = reader.reply(Wanted::Property(question)).await?;
            if Answered::of(answer).0 == 1 {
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
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        left: Value,
        right: Value,
    ) -> Result<bool, Wrong> {
        let reader = self.reader;
        let left = reader.weak_head(left).await?;
        let right = reader.weak_head(right).await?;
        let (one, other) = (reader.as_equality(left), reader.as_equality(right));
        if one.is_none() && other.is_none() {
            return Ok(false);
        }
        if rows.read(&run).contains(&(left, right)) {
            return Ok(true);
        }
        // What a side stands for: a side that is no equality, or whose
        // row does not open, as it is.
        let left_row = match one {
            Some(equality) => reader
                .plain(move |work| reader.row(work, equality))
                .await?
                .unwrap_or(left),
            None => left,
        };
        let right_row = match other {
            Some(equality) => reader
                .plain(move |work| reader.row(work, equality))
                .await?
                .unwrap_or(right),
            None => right,
        };
        if (left_row, right_row) == (left, right) {
            return Ok(false);
        }
        let inside = Values::of(run, rows.read(&run));
        inside.push(run, (left, right));
        self.same(
            needs,
            inside,
            depth,
            (left_row, right_row),
            Comparison::Same,
        )
        .await
    }

    /// Whether a value is known to be a proof; a value whose type is not
    /// found is not.
    #[waits]
    fn known_proof(self, value: Value) -> Result<bool, Wrong> {
        let reader = self.reader;
        let proof = reader.plain(move |work| reader.is_proof(work, value)).await;
        Ok(caught(proof)?.unwrap_or(false))
    }

    /// Two calls of one definition, as written: one where their
    /// arguments are one and their two mentions are one. A comparison
    /// that does not show it leaves them to be unfolded.
    #[waits]
    fn written_same(
        self,
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        left: Value,
        right: Value,
    ) -> Result<bool, Wrong> {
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
            return Ok(false);
        };
        if left_global != right_global
            || !self.mentions_one(
                run,
                needs,
                left_global,
                (left_instance, left_spine),
                (right_instance, right_spine),
            )?
        {
            return Ok(false);
        }
        let same = self
            .spines_same(
                needs,
                rows,
                depth,
                Head::Global(left_global, left_instance),
                (left_spine, right_spine),
            )
            .await;
        Ok(caught(same)?.unwrap_or(false))
    }

    /// Whether two mentions of a definition, under two instances and each
    /// with what eliminates it, are one: as two calls where both are
    /// called, binder levels aside.
    fn mentions_one(
        self,
        run: Run<'_, '_>,
        needs: Values<Need>,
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
        self.one(run, needs, global, (left, right), kind)
    }

    /// Whether two mentions of `global`, under `left` and `right`, are one
    /// as `kind` asks, and what that needs: a pair whose levels the
    /// comparison relates is one where the block's levels make it so, which
    /// the block's table holds or refuses (`table.rs`).
    fn one(
        self,
        run: Run<'_, '_>,
        needs: Values<Need>,
        global: Global,
        (left, right): (Instance, Instance),
        kind: OneKind,
    ) -> Result<bool, Wrong> {
        if self.levels == Levels::Aside || left == right {
            return Ok(true);
        }
        Ok(
            match self.reader.world.mentions_one(global, left, right, kind)? {
                Pairing::Free => true,
                Pairing::Named => {
                    needs.push(
                        run,
                        Need::One {
                            global,
                            left,
                            right,
                            kind,
                        },
                    );
                    true
                }
                Pairing::Unnamed => false,
            },
        )
    }

    /// `same`, one level down: the two values at their weak heads.
    #[waits]
    fn heads(
        self,
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        (left, right): (Value, Value),
        comparison: Comparison,
    ) -> Result<bool, Wrong> {
        let reader = self.reader;
        let left = reader.weak_head(left).await?;
        let right = reader.weak_head(right).await?;
        if left == right {
            return Ok(true);
        }
        // An array fits the list of its cells (`language/memory.md`,
        // Arrays).
        if comparison == Comparison::Fits
            && let Some((array, instance, [held, _])) = reader
                .plain(move |work| reader.array_parts(work, left))
                .await?
            && reader
                .plain(move |work| reader.array_parts(work, right))
                .await?
                .is_none()
            && let Some(cells) = reader
                .plain(move |work| reader.cells_type(work, array, instance, held))
                .await?
        {
            return self
                .same(needs, rows, depth, (cells, right), Comparison::Same)
                .await;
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
                    return Ok(false);
                }
                if self.levels == Levels::Told {
                    needs.push(
                        run,
                        Need::Level(AtMost {
                            lower: left_level,
                            upper: right_level,
                        }),
                    );
                    if comparison == Comparison::Same {
                        needs.push(
                            run,
                            Need::Level(AtMost {
                                lower: right_level,
                                upper: left_level,
                            }),
                        );
                    }
                }
                Ok(true)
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
                    return Ok(false);
                }
                let variables = Values::new(run);
                let (binders, inside) = self
                    .binders_same(needs, rows, depth, (left_closure, right_closure), variables)
                    .await?;
                if !binders {
                    return Ok(false);
                }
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
                let variables = Values::new(run);
                let (same, _) = self
                    .binders_same(needs, rows, depth, (left_closure, right_closure), variables)
                    .await?;
                Ok(same)
            }
            (Node::Function { closure, .. }, _) => {
                self.eta(needs, rows, depth, closure, (left, right), false)
                    .await
            }
            (_, Node::Function { closure, .. }) => {
                self.eta(needs, rows, depth, closure, (right, left), true)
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
                self.tuple_eta(needs, rows, depth, store.list(fields), right)
                    .await
            }
            (Node::Waits { .. }, Node::Tuple(fields)) => {
                self.tuple_eta(needs, rows, depth, store.list(fields), left)
                    .await
            }
            (
                Node::Rigid {
                    global, arguments, ..
                },
                Node::Waits { .. },
            ) => {
                self.record_eta(needs, rows, depth, global, store.list(arguments), right)
                    .await
            }
            (
                Node::Waits { .. },
                Node::Rigid {
                    global, arguments, ..
                },
            ) => {
                self.record_eta(needs, rows, depth, global, store.list(arguments), left)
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
                    return Ok(false);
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
                    return Ok(false);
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
                    reader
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
                if !self.one(
                    run,
                    needs,
                    left_global,
                    (left_instance, right_instance),
                    kind,
                )? {
                    return Ok(false);
                }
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
                        left_global == right_global
                            && self.mentions_one(
                                run,
                                needs,
                                left_global,
                                (left_instance, left_spine),
                                (right_instance, right_spine),
                            )?
                    }
                    (Head::Join(left), Head::Join(right)) => {
                        self.statements_same(needs, rows, depth, (left, right))
                            .await?
                    }
                    // Two casts that wait, by their types and their
                    // values: no rule reads the proof.
                    (Head::Cast(left), Head::Cast(right)) => {
                        self.same(
                            needs,
                            rows,
                            depth,
                            (left.from, right.from),
                            Comparison::Same,
                        )
                        .await?
                            && self
                                .same(needs, rows, depth, (left.to, right.to), Comparison::Same)
                                .await?
                            && self
                                .same(
                                    needs,
                                    rows,
                                    depth,
                                    (left.value, right.value),
                                    Comparison::Same,
                                )
                                .await?
                    }
                    (left, right) => left == right,
                };
                if !same_head {
                    return self
                        .proofs_matched(
                            needs,
                            rows,
                            depth,
                            (left_head, left_spine),
                            (right_head, right_spine),
                        )
                        .await;
                }
                self.spines_same(needs, rows, depth, left_head, (left_spine, right_spine))
                    .await
            }
            _ => Ok(false),
        }
    }

    /// The binders of two function or tuple types compared one by one,
    /// each under a variable for those before it, by its type and its
    /// mark: whether they are one, and the reader under them. The
    /// variables are pushed to `variables`.
    #[waits]
    fn binders_same(
        self,
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        (left, right): (Closure, Closure),
        variables: Values<Value>,
    ) -> Result<(bool, Reader<'w, 'b>), Wrong> {
        let count = self.reader.binders(left);
        if count != self.reader.binders(right) {
            return Ok((false, self.reader));
        }
        let mut reader = self.reader;
        for index in 0..count {
            let left_type = reader.binder_type(left, variables).await?;
            let right_type = reader.binder_type(right, variables).await?;
            let at = depth + index as u32;
            let same = self
                .reading(reader)
                .same(needs, rows, at, (left_type, right_type), Comparison::Same)
                .await?;
            if !same {
                return Ok((false, reader));
            }
            reader.depth = at;
            let marks = (
                reader.binder_mark(left, index),
                reader.binder_mark(right, index),
            );
            // Two marks are one where they hold a value of the type
            // alike, which the class of the type says.
            if marks.0 != marks.1 {
                let class = reader
                    .plain(move |work| reader.class_at_depth(work, left_type))
                    .await?;
                if !class.is_some_and(|class| class.alike(marks.0, marks.1)) {
                    return Ok((false, reader));
                }
            }
            let (inside, variable) = reader.bound(left_type);
            reader = inside;
            variables.push(run, variable);
        }
        Ok((true, reader))
    }

    /// A function compared with a value by eta: both applied to new
    /// variables.
    #[waits]
    fn eta(
        self,
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        closure: Closure,
        (function, other): (Value, Value),
        swapped: bool,
    ) -> Result<bool, Wrong> {
        let reader = Reader {
            depth,
            ..self.reader
        };
        let variables = Values::new(run);
        let inside = {
            let (inside, found) = reader
                .plain(move |work| reader.under_binders(work, closure))
                .await?;
            for variable in &found {
                variables.push(run, *variable);
            }
            inside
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
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        fields: &'w [Value],
        other: Value,
    ) -> Result<bool, Wrong> {
        let parts = Values::new(run);
        for index in 0..fields.len() {
            let projected = self.reader.project(other, index as u32).await?;
            parts.push(run, Part::Values(fields[index], projected));
        }
        self.parts_same(needs, rows, depth, parts).await
    }

    /// A value of a record compared with a value that waits: field by
    /// field with its projections. A constructor of any other `type` is
    /// no value that waits.
    #[waits]
    fn record_eta(
        self,
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        constructor: Global,
        arguments: &'w [Value],
        other: Value,
    ) -> Result<bool, Wrong> {
        let Some(fields) = self.reader.record_fields(constructor) else {
            return Ok(false);
        };
        if fields == 0 || fields > arguments.len() {
            return Ok(false);
        }
        let first = arguments.len() - fields;
        let parts = Values::new(run);
        for index in 0..fields {
            let projected = self.reader.project(other, index as u32).await?;
            parts.push(run, Part::Values(arguments[first + index], projected));
        }
        self.parts_same(needs, rows, depth, parts).await
    }

    /// Two statements of sequences, each under the names before it: one
    /// where they are the same statement of one term and the values of
    /// what the term can read of its scope are one. A join point or the
    /// rest of a sequence of two terms is another.
    #[waits]
    fn statements_same(
        self,
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        (left, right): (Statement, Statement),
    ) -> Result<bool, Wrong> {
        if left == right {
            return Ok(true);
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
            return Ok(false);
        }
        let block = self.reader.world.source(left.closure.source);
        let range = block.free_range(left.closure.term) + left.before;
        let parts = Values::new(run);
        for index in 0..range {
            let (Some(one), Some(other)) = (
                store.lookup(left.closure.environment, index),
                store.lookup(right.closure.environment, index),
            ) else {
                return Err(Wrong::Malformed);
            };
            parts.push(run, Part::Values(one, other));
        }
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
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        taken: Value,
        (left, right): (Statement, Statement),
    ) -> Result<bool, Wrong> {
        if self
            .statements_same(needs, rows, depth, (left, right))
            .await?
        {
            return Ok(true);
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
        let left_arms = arms(run, left_others.iter(), left_default);
        let right_arms = arms(run, right_others.iter(), right_default);
        if left_constructor != right_constructor
            || left_fields != fields(right_names, right_hypotheses)?
            || left_arms.len() != right_arms.len()
        {
            return Ok(false);
        }
        for index in 0..left_arms.len() {
            let ((left_number, left_arm), (right_number, right_arm)) =
                (left_arms.get(index), right_arms.get(index));
            if left_number != right_number {
                return Ok(false);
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
            if !same {
                return Ok(false);
            }
        }
        let variables = Values::new(run);
        let inside = {
            let (inside, found) = Reader { depth, ..reader }
                .plain(move |work| {
                    Reader { depth, ..reader }.under_fields(
                        work,
                        taken,
                        Some(left_constructor),
                        left_fields,
                    )
                })
                .await?;
            for variable in &found {
                variables.push(run, *variable);
            }
            inside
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
        variables: Values<Value>,
    ) -> Result<Value, Wrong> {
        let reader = self.reader;
        let environment = reader.with_fields(statement.closure, variables.read(&run), fields)?;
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
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        taken: Value,
        (left, right): (Closure, Closure),
    ) -> Result<bool, Wrong> {
        if left.source != right.source || left.term.structure() != right.term.structure() {
            return self
                .arms_same(needs, rows, depth, taken, (left, right))
                .await;
        }
        let store = self.reader.store();
        let read = {
            let read = branches_read(self.reader.world.source(left.source), left.term);
            Values::of(run, &read)
        };
        let parts = Values::new(run);
        for (index, field) in read {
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
            parts.push(run, Part::Values(one, other));
        }
        self.parts_same(needs, rows, depth, parts).await
    }

    /// Two branches, each read as evaluation reads a branch taken: its
    /// fields new variables, one for one, bound with their types where
    /// those are found (`Reader::under_fields`), and each hypothesis a
    /// proof of what it states, which no rule reads.
    #[waits]
    fn branches_same(
        self,
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        arm: Arm,
        ((left, left_branch), (right, right_branch)): ((Closure, Branch), (Closure, Branch)),
    ) -> Result<bool, Wrong> {
        let reader = Reader {
            depth,
            ..self.reader
        };
        let left_form = reader.world.source(left.source).branch_form(left_branch);
        let right_form = reader.world.source(right.source).branch_form(right_branch);
        let fields = left_form.fields();
        if fields != right_form.fields() {
            return Ok(false);
        }
        let variables = Values::new(run);
        let inside = {
            let (inside, found) = reader
                .plain(move |work| reader.under_fields(work, arm.taken, arm.constructor, fields))
                .await?;
            for variable in &found {
                variables.push(run, *variable);
            }
            inside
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
        variables: Values<Value>,
        fields: usize,
    ) -> Result<Value, Wrong> {
        let reader = self.reader;
        let form = reader.world.source(closure.source).branch_form(branch);
        let environment = reader.with_fields(closure, variables.read(&run), fields)?;
        let environment = reader.proofs(closure, environment, form.hypotheses).await?;
        reader
            .evaluate(closure.source, closure.instance, environment, form.body)
            .await
    }

    /// Two `match`es of two terms, branch by branch.
    #[waits]
    fn arms_same(
        self,
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        taken: Value,
        (left, right): (Closure, Closure),
    ) -> Result<bool, Wrong> {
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
        let left_arms = arms(run, left_branches.iter(), left_default);
        let right_arms = arms(run, right_branches.iter(), right_default);
        if left_arms.len() != right_arms.len() {
            return Ok(false);
        }
        let parts = Values::new(run);
        for index in 0..left_arms.len() {
            let ((left_number, left_arm), (right_number, right_arm)) =
                (left_arms.get(index), right_arms.get(index));
            if left_number != right_number {
                return Ok(false);
            }
            let arm = Arm {
                taken,
                constructor: left_number,
            };
            parts.push(
                run,
                Part::Branches(arm, (left, left_arm), (right, right_arm)),
            );
        }
        self.parts_same(needs, rows, depth, parts).await
    }

    #[waits]
    fn all_same(
        self,
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        left: &'w [Value],
        right: &'w [Value],
    ) -> Result<bool, Wrong> {
        if left.len() != right.len() {
            return Ok(false);
        }
        let parts = Values::new(run);
        for (left, right) in left.iter().zip(right) {
            parts.push(run, Part::Values(*left, *right));
        }
        self.parts_same(needs, rows, depth, parts).await
    }

    /// Two `match`es on proofs of one proposition, by their motives and
    /// branches only: each value that waits at its first `match` on a
    /// proof, and what is done to each after it.
    #[waits]
    fn proofs_matched(
        self,
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        (left_head, left_spine): (Head, Spine),
        (right_head, right_spine): (Head, Spine),
    ) -> Result<bool, Wrong> {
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
                    Values::of(run, &eliminations[at..]),
                )
            })
        };
        let (Some((left_before, left_rest)), Some((right_before, right_rest))) =
            (split(left_spine), split(right_spine))
        else {
            return Ok(false);
        };
        let scrutinee = |head, spine| store.value(Node::Waits { head, spine });
        if !self.known_proof(scrutinee(left_head, left_before)).await?
            || !self
                .known_proof(scrutinee(right_head, right_before))
                .await?
        {
            return Ok(false);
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
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        head: Head,
        (left, right): (Spine, Spine),
    ) -> Result<bool, Wrong> {
        let store = self.reader.store();
        let left = Values::of(run, &store.eliminations(left));
        let right = Values::of(run, &store.eliminations(right));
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
        needs: Values<Need>,
        rows: Values<(Value, Value)>,
        depth: u32,
        (head, spine): (Head, Spine),
        (left, right): (Values<Elimination>, Values<Elimination>),
    ) -> Result<bool, Wrong> {
        let store = self.reader.store();
        if left.len() != right.len() {
            return Ok(false);
        }
        let parts = Values::new(run);
        let mut one = true;
        {
            let eliminations = left.read(&run);
            // The value each elimination is done to, made only where one
            // takes it apart: `spine` holds the eliminations before
            // `built`.
            let (mut spine, mut built) = (spine, 0);
            let mut taken = |at: usize| {
                for elimination in &eliminations[built..at] {
                    spine = store.extend(spine, *elimination);
                }
                built = at;
                store.value(Node::Waits { head, spine })
            };
            for (at, (&left, &right)) in eliminations.iter().zip(right.read(&run)).enumerate() {
                one = match (left, right) {
                    (Elimination::Apply(left), Elimination::Apply(right))
                        if store.list(left).len() == store.list(right).len() =>
                    {
                        let pairs = store.list(left).iter().zip(store.list(right));
                        for (left, right) in pairs {
                            parts.push(run, Part::Values(*left, *right));
                        }
                        true
                    }
                    (Elimination::Project(left), Elimination::Project(right)) => left == right,
                    (
                        Elimination::Field { field: left, .. },
                        Elimination::Field { field: right, .. },
                    ) => left == right,
                    (Elimination::Match(left), Elimination::Match(right)) => {
                        parts.push(run, Part::Matches(taken(at), left, right));
                        true
                    }
                    (Elimination::Take(left), Elimination::Take(right)) => {
                        parts.push(run, Part::Takes(taken(at), left, right));
                        true
                    }
                    _ => false,
                };
                if !one {
                    break;
                }
            }
        }
        let same = self.parts_same(needs, rows, depth, parts).await?;
        Ok(one && same)
    }
}

/// The arms of a `match`, each branch with the constructor it is for,
/// then the default, with none.
fn arms<'call>(
    run: Run<'_, 'call>,
    branches: impl Iterator<Item = (u32, Branch)>,
    default: Option<Branch>,
) -> Values<'call, (Option<u32>, Branch)> {
    let arms = Values::new(run);
    for (number, branch) in branches {
        arms.push(run, (Some(number), branch));
    }
    if let Some(branch) = default {
        arms.push(run, (None, branch));
    }
    arms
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
