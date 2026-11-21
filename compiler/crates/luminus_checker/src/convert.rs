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
//! **Stopping.** A comparison that reads an answer its rule holds no
//! reply to stops there (`waiting.rs`). The comparison of two values, each
//! way of it, and parts that must all hold are resume points: each records
//! whether it held and the needs it made, and its call keeps all it reads
//! under (`ComparisonCall`). Taken up, it compares again from its start, each
//! comparison it made before the stop handed back. So a way after one
//! that stopped is tried once that one failed, and a part after one that
//! stopped once that one held, as when nothing stops.
//!
//! **Frames.** Each function of the comparison is in start form
//! (`pausable.rs`): plain code up to its first call that may wait, a
//! coroutine from there, whose frame is `Copy`. What the comparison
//! reads under is a value each frame holds (`Comparing`): the reader, the
//! levels, and the rows on the value stack; a call under binders, at
//! every level or inside a row is made with another. The needs it makes
//! are its run's (`Work::make`), a stack a frame holds a mark of. So a
//! rule whose step is a comparison drives its frames itself, and a read
//! of the type of one value waits in place (`features/conversion.rs`).
//! Plain code calls it through `Converting`. The linear stage stays
//! plain: its atoms own numbers.
//!
//! Time: O(the parts compared), with the computation each weak head
//! costs; a question of a class for each binder whose two marks differ,
//! and the type of the value two branches take apart, each read once.

use crate::World;
use crate::evaluate::Reader;
use crate::features::properties::{Answered, Property};
use crate::pausable::{self, Resume, Start, done_try, wait};
use crate::universes::Pairing;
use crate::values::{
    Closure, Elimination, Global, Head, Instance, Level, Node, ReadUnder, Spine, Statement, Value,
};
use crate::waiting::{Call, Given, Mark, RECORDS, Wanted, Work, caught};
use crate::world::Wrong;
use luminus_rules::Value as _;
use luminus_structures::{Array, Kept};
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

/// All a comparison reads under, kept in a frame.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Under {
    read: ReadUnder<()>,
    levels: Levels,
    rows: Array<(Value, Value)>,
}

impl Under {
    /// A comparison that reads under this, its rows on the value stack.
    fn comparing<'w, 'b>(
        self,
        world: &'w World<'b>,
        resume: Resume,
        kept: &Kept,
    ) -> Comparing<'w, 'b> {
        Comparing {
            reader: Reader::of(world, self.read),
            levels: self.levels,
            rows: pausable::push(resume, self.rows.read(kept)),
        }
    }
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

/// The call of a resume point of a comparison.
#[derive(Clone, Copy, Debug)]
pub(crate) enum ComparisonCall {
    /// Two values compared as `comparison` asks, at `depth`.
    Values {
        left: Value,
        right: Value,
        depth: u32,
        comparison: Comparison,
        under: Under,
    },
    /// One way of comparing two values.
    Way {
        stage: Stage,
        left: Value,
        right: Value,
        depth: u32,
        comparison: Comparison,
        under: Under,
    },
    /// Parts that must all hold, at `depth`.
    Parts {
        parts: Array<Part>,
        depth: u32,
        under: Under,
    },
}

impl ComparisonCall {
    /// The comparison taken from its start: whether it holds, and the
    /// needs it made.
    pub(crate) fn run(
        self,
        world: &World<'_>,
        work: &mut Work<'_>,
    ) -> Result<(bool, Vec<Need>), Wrong> {
        let kept = work.kept();
        let from = work.made();
        let (ComparisonCall::Values { under, .. }
        | ComparisonCall::Way { under, .. }
        | ComparisonCall::Parts { under, .. }) = self;
        let same = work.nested(|work| {
            pausable::run_start(work, |resume| {
                let comparing = under.comparing(world, resume, kept);
                match self {
                    ComparisonCall::Values {
                        left,
                        right,
                        depth,
                        comparison,
                        ..
                    } => comparing.compared_start(resume, depth, (left, right), comparison),
                    ComparisonCall::Way {
                        stage,
                        left,
                        right,
                        depth,
                        comparison,
                        ..
                    } => comparing.stage_start(resume, stage, depth, (left, right), comparison),
                    ComparisonCall::Parts { parts, depth, .. } => comparing.all_hold_start(
                        resume,
                        depth,
                        pausable::push(resume, parts.read(kept)),
                    ),
                }
            })
        });
        let needs = work.take_made(from).collect();
        Ok((same?, needs))
    }
}

/// The ways two values are shown one, tried in this order: as written,
/// by their heads, as linear forms, by what an `Equal` stands for, as two
/// proofs, and as values of a type of one value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Stage {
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

/// A comparison called from plain code: what it reads, what it does with
/// the facts about levels it meets, and the needs its comparisons made.
pub struct Converting<'w, 'b> {
    pub reader: Reader<'w, 'b>,
    levels: Levels,
    needs: Vec<Need>,
}

impl<'w, 'b> Converting<'w, 'b> {
    /// A comparison read by `reader`, which does with the facts about
    /// levels it meets what `levels` says.
    pub fn new(reader: Reader<'w, 'b>, levels: Levels) -> Self {
        Converting {
            reader,
            levels,
            needs: Vec::new(),
        }
    }

    /// What the comparisons made need.
    pub fn needs(self) -> Vec<Need> {
        self.needs
    }

    /// Whether `left` and `right`, read at `depth` variables, compare as
    /// `comparison` asks.
    pub fn compare(
        &mut self,
        work: &mut Work<'_>,
        depth: u32,
        left: Value,
        right: Value,
        comparison: Comparison,
    ) -> Result<bool, Wrong> {
        if left == right {
            return Ok(true);
        }
        let (reader, levels) = (self.reader, self.levels);
        let from = work.made();
        let same = work.nested(|work| {
            pausable::run_start(work, |resume| {
                Comparing::new(resume, reader, levels)
                    .same_start(resume, depth, left, right, comparison)
            })
        });
        self.needs.extend(work.take_made(from));
        same
    }
}

/// The comparison of `left` with `right` as the root of a run its rule
/// drives (`waiting::waited`): whether they compare, and where they do,
/// the needs it made, frozen in the run's store.
pub(crate) fn needs_start(
    resume: Resume,
    (reader, levels): (Reader<'_, '_>, Levels),
    depth: u32,
    (left, right): (Value, Value),
    comparison: Comparison,
) -> Start<Result<Option<Array<Need>>, Wrong>> {
    if left == right {
        return Start::Done(Ok(Some(Array::new())));
    }
    let from = resume.work().made();
    let comparing = Comparing::new(resume, reader, levels);
    pausable::begin_made(resume, move || {
        #[coroutine]
        move |mut resume: Resume| -> Result<Option<Array<Need>>, Wrong> {
            let same = wait!(
                resume,
                comparing.same_start(resume, depth, left, right, comparison)
            )?;
            let kept = resume.work().kept();
            Ok(same.then(|| Array::of(resume.work().take_made(from), kept)))
        }
    })
}

/// A comparison in work, as each of its frames holds it: what it reads,
/// what it does with the facts about levels it meets, and the pairs of
/// equalities it is comparing by their rows, a list on the value stack.
/// A comparison that reads otherwise, under binders or at every level,
/// calls with another. The needs it makes are its run's (`Work::make`):
/// a frame holds only how many there were.
#[derive(Clone, Copy)]
pub(crate) struct Comparing<'w, 'b> {
    pub(crate) reader: Reader<'w, 'b>,
    levels: Levels,
    rows: pausable::Values<(Value, Value)>,
}

/// A way that fails having met a fault does not show two values one.
fn halted(same: Result<bool, Wrong>) -> Result<bool, Wrong> {
    Ok(caught(same)?.unwrap_or(false))
}

/// Where the lists a call leaves on the value stack start: freed to it
/// once the call is done with.
fn floor(resume: Resume) -> pausable::Values<()> {
    pausable::alloc(resume, 0)
}

impl<'w, 'b> Comparing<'w, 'b> {
    /// A comparison read by `reader`, with no rows.
    fn new(resume: Resume, reader: Reader<'w, 'b>, levels: Levels) -> Self {
        Comparing {
            reader,
            levels,
            rows: pausable::alloc(resume, 0),
        }
    }

    /// This comparison, read by `reader`.
    fn read_by(self, reader: Reader<'w, 'b>) -> Self {
        Comparing { reader, ..self }
    }

    /// Whether `left` and `right` are one, from plain code in the run of
    /// `work`.
    pub(crate) fn compare(
        self,
        work: &mut Work<'_>,
        depth: u32,
        left: Value,
        right: Value,
    ) -> Result<bool, Wrong> {
        if left == right {
            return Ok(true);
        }
        work.nested(|work| {
            pausable::run_start(work, |resume| {
                self.same_start(resume, depth, left, right, Comparison::Same)
            })
        })
    }

    /// Whether `left` and `right`, read at `depth` variables, compare as
    /// `comparison` asks: a resume point.
    pub(crate) fn same_start(
        self,
        resume: Resume,
        depth: u32,
        left: Value,
        right: Value,
        comparison: Comparison,
    ) -> Start<Result<bool, Wrong>> {
        if left == right {
            return Start::Done(Ok(true));
        }
        if !RECORDS {
            return self.compared_start(resume, depth, (left, right), comparison);
        }
        if let Some(handed) = resume.work().handed_back() {
            return Start::Done(self.taken(resume, handed));
        }
        let point = (resume.work().mark(), resume.work().made());
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<bool, Wrong> {
                let same = wait!(
                    resume,
                    self.compared_start(resume, depth, (left, right), comparison)
                );
                self.left(resume, point, same, |under| ComparisonCall::Values {
                    left,
                    right,
                    depth,
                    comparison,
                    under,
                })
            }
        })
    }

    /// What a comparison handed back gave: whether it holds, with the
    /// needs it made made again.
    fn taken(
        self,
        resume: Resume,
        (gave, needs): (Result<Given, Wrong>, &[Need]),
    ) -> Result<bool, Wrong> {
        let same = gave?.same();
        resume.work().made_again(needs);
        Ok(same)
    }

    /// The end of the call of a resume point of a comparison, made at
    /// `mark` with `around` needs made before it: what it gave recorded,
    /// or, where it stopped, its frame noted, of the call `call` makes of
    /// all it reads under.
    fn left(
        self,
        resume: Resume,
        (mark, around): (Mark, usize),
        same: Result<bool, Wrong>,
        call: impl FnOnce(Under) -> ComparisonCall,
    ) -> Result<bool, Wrong> {
        match same {
            Err(Wrong::Stopped) => {
                let call = call(self.under(resume));
                resume.work().stopped_in(mark, Call::Comparison(call));
            }
            same => resume
                .work()
                .ended_made(mark, same.map(Given::Same), around),
        }
        same
    }

    /// All this comparison reads under.
    fn under(self, resume: Resume) -> Under {
        let kept = resume.work().kept();
        Under {
            read: self.reader.under(()),
            levels: self.levels,
            rows: Array::of(pausable::read(resume, self.rows).iter().copied(), kept),
        }
    }

    /// The comparison of two values by each way, in order, until one
    /// shows them one.
    fn compared_start(
        self,
        resume: Resume,
        depth: u32,
        (left, right): (Value, Value),
        comparison: Comparison,
    ) -> Start<Result<bool, Wrong>> {
        let this = self.read_by(Reader {
            depth,
            ..self.reader
        });
        let kept = resume.work().made();
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<bool, Wrong> {
                let mut index = 0;
                while index < STAGES.len() {
                    let stage = STAGES[index];
                    if wait!(
                        resume,
                        this.way_start(resume, stage, depth, (left, right), comparison)
                    )? {
                        return Ok(true);
                    }
                    resume.work().forget_made(kept);
                    index += 1;
                }
                Ok(false)
            }
        })
    }

    /// One way two values may be shown one: a resume point.
    fn way_start(
        self,
        resume: Resume,
        stage: Stage,
        depth: u32,
        (left, right): (Value, Value),
        comparison: Comparison,
    ) -> Start<Result<bool, Wrong>> {
        if !RECORDS {
            return self.stage_start(resume, stage, depth, (left, right), comparison);
        }
        if let Some(handed) = resume.work().handed_back() {
            return Start::Done(self.taken(resume, handed));
        }
        let point = (resume.work().mark(), resume.work().made());
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<bool, Wrong> {
                let same = wait!(
                    resume,
                    self.stage_start(resume, stage, depth, (left, right), comparison)
                );
                self.left(resume, point, same, |under| ComparisonCall::Way {
                    stage,
                    left,
                    right,
                    depth,
                    comparison,
                    under,
                })
            }
        })
    }

    /// One way two values may be shown one; a way that fails having
    /// met a fault does not show them one.
    fn stage_start(
        self,
        resume: Resume,
        stage: Stage,
        depth: u32,
        (left, right): (Value, Value),
        comparison: Comparison,
    ) -> Start<Result<bool, Wrong>> {
        match stage {
            Stage::Written => pausable::begin_made(resume, move || {
                #[coroutine]
                move |mut resume: Resume| -> Result<bool, Wrong> {
                    halted(wait!(
                        resume,
                        self.written_same_start(resume, depth, left, right)
                    ))
                }
            }),
            Stage::Heads => pausable::begin_made(resume, move || {
                #[coroutine]
                move |mut resume: Resume| -> Result<bool, Wrong> {
                    halted(wait!(
                        resume,
                        self.heads_start(resume, depth, left, right, comparison)
                    ))
                }
            }),
            Stage::Linear => Start::Done(halted(
                resume
                    .work()
                    .nested(|work| self.linear_same(work, depth, left, right)),
            )),
            Stage::Equalities => pausable::begin_made(resume, move || {
                #[coroutine]
                move |mut resume: Resume| -> Result<bool, Wrong> {
                    halted(wait!(
                        resume,
                        self.equalities_start(resume, depth, left, right)
                    ))
                }
            }),
            // Two proofs of one proposition.
            Stage::Proofs => {
                let work = resume.work();
                Start::Done(halted(
                    self.known_proof(work, left)
                        .and_then(|left| Ok(left && self.known_proof(work, right)?)),
                ))
            }
            // Two values of a type of one value.
            Stage::OneValue => pausable::begin_made(resume, move || {
                #[coroutine]
                move |mut resume: Resume| -> Result<bool, Wrong> {
                    halted(wait!(resume, self.one_value_start(resume, left, right)))
                }
            }),
        }
    }

    /// Whether every part holds, in order: a resume point. The parts are
    /// freed once they are compared.
    fn parts_same_start(
        self,
        resume: Resume,
        depth: u32,
        parts: pausable::Values<Part>,
    ) -> Start<Result<bool, Wrong>> {
        if !RECORDS {
            return self.all_hold_start(resume, depth, parts);
        }
        if let Some(handed) = resume.work().handed_back() {
            pausable::free(resume, parts);
            return Start::Done(self.taken(resume, handed));
        }
        let point = (resume.work().mark(), resume.work().made());
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<bool, Wrong> {
                let same = wait!(resume, self.all_hold_start(resume, depth, parts));
                self.left(resume, point, same, |under| ComparisonCall::Parts {
                    parts: Array::of(
                        pausable::read(resume, parts).iter().copied(),
                        resume.work().kept(),
                    ),
                    depth,
                    under,
                })
            }
        })
    }

    /// Whether every part holds, in order; the parts are freed once they
    /// are compared.
    fn all_hold_start(
        self,
        resume: Resume,
        depth: u32,
        parts: pausable::Values<Part>,
    ) -> Start<Result<bool, Wrong>> {
        if parts.len() == 0 {
            pausable::free(resume, parts);
            return Start::Done(Ok(true));
        }
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<bool, Wrong> {
                let mut index = 0;
                while index < parts.len() {
                    let same = match pausable::read(resume, parts)[index] {
                        Part::Values(left, right) => wait!(
                            resume,
                            self.same_start(resume, depth, left, right, Comparison::Same)
                        )?,
                        Part::Matches(taken, left, right) => wait!(
                            resume,
                            self.matches_same_start(resume, depth, taken, left, right)
                        )?,
                        Part::Takes(taken, left, right) => wait!(
                            resume,
                            self.takes_same_start(resume, depth, taken, left, right)
                        )?,
                        Part::Branches(arm, left, right) => {
                            let (left_block, right_block) = (
                                self.reader.world.source(left.0.source),
                                self.reader.world.source(right.0.source),
                            );
                            wait!(
                                resume,
                                self.branches_same_start(
                                    resume,
                                    depth,
                                    arm,
                                    (left.0, left_block.branch_form(left.1)),
                                    (right.0, right_block.branch_form(right.1)),
                                )
                            )?
                        }
                    };
                    if !same {
                        pausable::free(resume, parts);
                        return Ok(false);
                    }
                    index += 1;
                }
                pausable::free(resume, parts);
                Ok(true)
            }
        })
    }

    /// Whether two values are of a type of one value (`language/theory.md`,
    /// Eta and Tokens): the type of either, where it is found, as the
    /// property answered (`waiting.rs`). A type not found has more.
    fn one_value_start(
        self,
        resume: Resume,
        left: Value,
        right: Value,
    ) -> Start<Result<bool, Wrong>> {
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<bool, Wrong> {
                let sides = [left, right];
                let mut index = 0;
                while index < sides.len() {
                    let side = sides[index];
                    index += 1;
                    let Ok(Some(type_)) = caught(self.reader.type_of(resume.work(), side))? else {
                        continue;
                    };
                    let question = self.reader.world.property(
                        Property::OneValue,
                        type_,
                        self.reader.context,
                        self.reader.clock,
                    );
                    let answer = wait!(
                        resume,
                        self.reader
                            .answered_start(resume, Wanted::Property(question), 2)
                    )?;
                    if Answered::of(answer).0 == 1 {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
        })
    }

    /// Two values of which one at least is an `Equal`, by what each
    /// stands for (`equality.rs`): two equalities that did not compare as
    /// written by their rows, and an equality and any other value by its
    /// row. Two equalities met again inside their own rows are one: the
    /// rows are unfoldings, and no finite depth tells them apart.
    fn equalities_start(
        self,
        resume: Resume,
        depth: u32,
        left: Value,
        right: Value,
    ) -> Start<Result<bool, Wrong>> {
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<bool, Wrong> {
                let left = wait!(resume, self.reader.weak_head_start(resume, left, true))?;
                let right = wait!(resume, self.reader.weak_head_start(resume, right, true))?;
                let (one, other) = (
                    self.reader.as_equality(left),
                    self.reader.as_equality(right),
                );
                if one.is_none() && other.is_none() {
                    return Ok(false);
                }
                if pausable::read(resume, self.rows).contains(&(left, right)) {
                    return Ok(true);
                }
                // What a side stands for: a side that is no equality, or
                // whose row does not open, as it is.
                let row = |side, equality| match equality {
                    Some(equality) => Ok(self.reader.row(resume.work(), equality)?.unwrap_or(side)),
                    None => Ok::<_, Wrong>(side),
                };
                let (left_row, right_row) = (row(left, one)?, row(right, other)?);
                if (left_row, right_row) == (left, right) {
                    return Ok(false);
                }
                let inside = self.with_row(resume, (left, right));
                let same = wait!(
                    resume,
                    inside.same_start(resume, depth, left_row, right_row, Comparison::Same)
                );
                pausable::free(resume, inside.rows);
                same
            }
        })
    }

    /// This comparison with `row` after its rows, a list of its own on
    /// top of the value stack.
    fn with_row(self, resume: Resume, row: (Value, Value)) -> Self {
        let rows = pausable::read(resume, self.rows);
        let grown = pausable::alloc(resume, rows.len() + 1);
        for (index, each) in rows.iter().enumerate() {
            pausable::set(resume, grown, index, *each);
        }
        pausable::set(resume, grown, rows.len(), row);
        Comparing {
            rows: grown,
            ..self
        }
    }

    /// Whether a value is known to be a proof; a value whose type is not
    /// found is not.
    fn known_proof(self, work: &mut Work<'_>, value: Value) -> Result<bool, Wrong> {
        Ok(caught(self.reader.is_proof(work, value))?.unwrap_or(false))
    }

    /// Two calls of one definition, as written: one where their
    /// arguments are one and their two mentions are one. A comparison
    /// that does not show it leaves them to be unfolded.
    fn written_same_start(
        self,
        resume: Resume,
        depth: u32,
        left: Value,
        right: Value,
    ) -> Start<Result<bool, Wrong>> {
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
            return Start::Done(Ok(false));
        };
        if left_global != right_global
            || !done_try!(self.mentions_one(
                resume.work(),
                left_global,
                (left_instance, left_spine),
                (right_instance, right_spine),
            ))
        {
            return Start::Done(Ok(false));
        }
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<bool, Wrong> {
                halted(wait!(
                    resume,
                    self.spines_same_start(
                        resume,
                        depth,
                        Head::Global(left_global, left_instance),
                        left_spine,
                        right_spine,
                    )
                ))
            }
        })
    }

    /// Whether two mentions of a definition, under two instances and each
    /// with what eliminates it, are one: as two calls where both are
    /// called, binder levels aside.
    fn mentions_one(
        self,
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
    /// comparison relates is one where the block's levels make it so, which
    /// the block's table holds or refuses (`table.rs`).
    fn one(
        self,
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
                    work.make(Need::One {
                        global,
                        left,
                        right,
                        kind,
                    });
                    true
                }
                Pairing::Unnamed => false,
            },
        )
    }

    /// `compare`, one level down: the two values at their weak heads.
    fn heads_start(
        self,
        resume: Resume,
        depth: u32,
        left: Value,
        right: Value,
        comparison: Comparison,
    ) -> Start<Result<bool, Wrong>> {
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<bool, Wrong> {
                let left = wait!(resume, self.reader.weak_head_start(resume, left, true))?;
                let right = wait!(resume, self.reader.weak_head_start(resume, right, true))?;
                if left == right {
                    return Ok(true);
                }
                // An array fits the list of its cells (`language/memory.md`,
                // Arrays).
                if comparison == Comparison::Fits
                    && let Some((array, instance, [held, _])) =
                        self.reader.array_parts(resume.work(), left)?
                    && self.reader.array_parts(resume.work(), right)?.is_none()
                    && let Some(cells) =
                        self.reader
                            .cells_type(resume.work(), array, instance, held)?
                {
                    return wait!(
                        resume,
                        self.same_start(resume, depth, cells, right, Comparison::Same)
                    );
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
                        // A type belongs to a marked sort by its class, which
                        // the rule that places it asks (`language/theory.md`,
                        // The class): where a type is asked, a sort fits by
                        // its level.
                        if comparison == Comparison::Same && left_class != right_class {
                            return Ok(false);
                        }
                        if self.levels == Levels::Told {
                            resume.work().make(Need::Level(AtMost {
                                lower: left_level,
                                upper: right_level,
                            }));
                            if comparison == Comparison::Same {
                                resume.work().make(Need::Level(AtMost {
                                    lower: right_level,
                                    upper: left_level,
                                }));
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
                        let lists = floor(resume);
                        let (binders, inside, variables) = wait!(
                            resume,
                            self.binders_same_start(resume, depth, left_closure, right_closure)
                        )?;
                        let same = if binders {
                            let left_result = wait!(
                                resume,
                                inside.result_start(resume, left_closure, variables)
                            )?;
                            let right_result = wait!(
                                resume,
                                inside.result_start(resume, right_closure, variables)
                            )?;
                            wait!(
                                resume,
                                self.read_by(inside).same_start(
                                    resume,
                                    depth + variables.len() as u32,
                                    left_result,
                                    right_result,
                                    comparison,
                                )
                            )?
                        } else {
                            false
                        };
                        pausable::free(resume, lists);
                        Ok(same)
                    }
                    (Node::TupleType(left_closure), Node::TupleType(right_closure)) => {
                        let lists = floor(resume);
                        let (same, _, _) = wait!(
                            resume,
                            self.binders_same_start(resume, depth, left_closure, right_closure)
                        )?;
                        pausable::free(resume, lists);
                        Ok(same)
                    }
                    (Node::Function { closure, .. }, _) => wait!(
                        resume,
                        self.eta_start(resume, depth, closure, (left, right), false)
                    ),
                    (_, Node::Function { closure, .. }) => wait!(
                        resume,
                        self.eta_start(resume, depth, closure, (right, left), true)
                    ),
                    (Node::Tuple(left_fields), Node::Tuple(right_fields)) => wait!(
                        resume,
                        self.all_same_start(
                            resume,
                            depth,
                            store.list(left_fields),
                            store.list(right_fields),
                        )
                    ),
                    (Node::Tuple(fields), Node::Waits { .. }) => {
                        wait!(resume, self.tuple_eta_start(resume, depth, fields, right))
                    }
                    (Node::Waits { .. }, Node::Tuple(fields)) => {
                        wait!(resume, self.tuple_eta_start(resume, depth, fields, left))
                    }
                    (
                        Node::Rigid {
                            global, arguments, ..
                        },
                        Node::Waits { .. },
                    ) => wait!(
                        resume,
                        self.record_eta_start(resume, depth, global, arguments, right)
                    ),
                    (
                        Node::Waits { .. },
                        Node::Rigid {
                            global, arguments, ..
                        },
                    ) => wait!(
                        resume,
                        self.record_eta_start(resume, depth, global, arguments, left)
                    ),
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
                        wait!(
                            resume,
                            self.same_start(resume, depth, left_type, right_type, Comparison::Same)
                        )
                    }
                    (
                        Node::Proof {
                            proposition: left_proposition,
                        },
                        Node::Proof {
                            proposition: right_proposition,
                        },
                    ) => wait!(
                        resume,
                        self.same_start(
                            resume,
                            depth,
                            left_proposition,
                            right_proposition,
                            Comparison::Same,
                        )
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
                            return Ok(false);
                        }
                        // An equality is at every level (`language/theory.md`,
                        // Universes): two are one at any levels.
                        if self.reader.as_equality(left).is_some() {
                            let aside = Comparing {
                                levels: Levels::Aside,
                                ..self
                            };
                            return wait!(
                                resume,
                                aside.all_same_start(
                                    resume,
                                    depth,
                                    store.list(left_arguments),
                                    store.list(right_arguments),
                                )
                            );
                        }
                        // A `type` fits another where its covariant levels are
                        // at most the other's; a constructor is one with
                        // another.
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
                        if !self.one(
                            resume.work(),
                            left_global,
                            left_instance,
                            right_instance,
                            kind,
                        )? {
                            return Ok(false);
                        }
                        wait!(
                            resume,
                            self.all_same_start(
                                resume,
                                depth,
                                store.list(left_arguments),
                                store.list(right_arguments),
                            )
                        )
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
                        // Two mentions of one member are one where their
                        // levels are (`language/theory.md`, Universes).
                        let same_head = match (left_head, right_head) {
                            (
                                Head::Global(left_global, left_instance),
                                Head::Global(right_global, right_instance),
                            ) => {
                                left_global == right_global
                                    && self.mentions_one(
                                        resume.work(),
                                        left_global,
                                        (left_instance, left_spine),
                                        (right_instance, right_spine),
                                    )?
                            }
                            (Head::Join(left), Head::Join(right)) => wait!(
                                resume,
                                self.statements_same_start(resume, depth, left, right)
                            )?,
                            // Two casts that wait, by their types and their
                            // values: no rule reads the proof.
                            (Head::Cast(left), Head::Cast(right)) => {
                                wait!(
                                    resume,
                                    self.same_start(
                                        resume,
                                        depth,
                                        left.from,
                                        right.from,
                                        Comparison::Same
                                    )
                                )? && wait!(
                                    resume,
                                    self.same_start(
                                        resume,
                                        depth,
                                        left.to,
                                        right.to,
                                        Comparison::Same
                                    )
                                )? && wait!(
                                    resume,
                                    self.same_start(
                                        resume,
                                        depth,
                                        left.value,
                                        right.value,
                                        Comparison::Same
                                    )
                                )?
                            }
                            (left, right) => left == right,
                        };
                        if !same_head {
                            return wait!(
                                resume,
                                self.proofs_matched_start(
                                    resume,
                                    depth,
                                    (left_head, left_spine),
                                    (right_head, right_spine),
                                )
                            );
                        }
                        wait!(
                            resume,
                            self.spines_same_start(
                                resume,
                                depth,
                                left_head,
                                left_spine,
                                right_spine
                            )
                        )
                    }
                    _ => Ok(false),
                }
            }
        })
    }

    /// The binders of two function or tuple types compared one by one,
    /// each under a variable for those before it, by its type and its
    /// mark; the reader under those compared, and their variables, a list
    /// left on the value stack.
    #[allow(clippy::type_complexity)]
    fn binders_same_start(
        self,
        resume: Resume,
        depth: u32,
        left: Closure,
        right: Closure,
    ) -> Start<Result<(bool, Reader<'w, 'b>, pausable::Values<Value>), Wrong>> {
        let count = self.reader.binders(left);
        let variables = pausable::alloc::<Value>(resume, 0);
        if count != self.reader.binders(right) {
            return Start::Done(Ok((false, self.reader, variables)));
        }
        if count == 0 {
            return Start::Done(Ok((true, self.reader, variables)));
        }
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<(bool, Reader<'w, 'b>, pausable::Values<Value>), Wrong> {
                let mut reader = self.reader;
                let mut variables = variables;
                let mut index = 0;
                while index < count {
                    let left_type =
                        wait!(resume, reader.binder_type_start(resume, left, variables))?;
                    let right_type =
                        wait!(resume, reader.binder_type_start(resume, right, variables))?;
                    let at = depth + index as u32;
                    let same = wait!(
                        resume,
                        self.read_by(reader).same_start(
                            resume,
                            at,
                            left_type,
                            right_type,
                            Comparison::Same
                        )
                    )?;
                    if !same {
                        return Ok((false, reader, variables));
                    }
                    reader.depth = at;
                    let marks = (
                        reader.binder_mark(left, index),
                        reader.binder_mark(right, index),
                    );
                    // Two marks are one where they hold a value of the type
                    // alike, which the class of the type says.
                    if marks.0 != marks.1
                        && !wait!(resume, reader.class_at_depth_start(resume, left_type))?
                            .is_some_and(|class| class.alike(marks.0, marks.1))
                    {
                        return Ok((false, reader, variables));
                    }
                    let (inside, variable) = reader.bound(left_type);
                    reader = inside;
                    variables = pausable::grow(resume, variables, variable);
                    index += 1;
                }
                Ok((true, reader, variables))
            }
        })
    }

    /// A function compared with a value by eta: both applied to new
    /// variables; `swapped` where the function is the right one.
    fn eta_start(
        self,
        resume: Resume,
        depth: u32,
        closure: Closure,
        (function, other): (Value, Value),
        swapped: bool,
    ) -> Start<Result<bool, Wrong>> {
        let (inside, variables) = done_try!(
            Reader {
                depth,
                ..self.reader
            }
            .under_binders(resume.work(), closure)
        );
        let count = variables.len() as u32;
        let variables = pausable::push_vec(resume, variables);
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<bool, Wrong> {
                let applied = wait!(resume, inside.apply_start(resume, function, variables))?;
                let other = wait!(resume, inside.apply_start(resume, other, variables))?;
                let (left, right) = if swapped {
                    (other, applied)
                } else {
                    (applied, other)
                };
                let same = wait!(
                    resume,
                    self.read_by(inside).same_start(
                        resume,
                        depth + count,
                        left,
                        right,
                        Comparison::Same
                    )
                );
                pausable::free(resume, variables);
                same
            }
        })
    }

    /// A tuple compared with a value that waits: field by field with its
    /// projections.
    fn tuple_eta_start(
        self,
        resume: Resume,
        depth: u32,
        fields: crate::values::Values,
        other: Value,
    ) -> Start<Result<bool, Wrong>> {
        let count = self.reader.store().list(fields).len();
        let parts = pausable::alloc::<Part>(resume, count);
        if count == 0 {
            return self.parts_same_start(resume, depth, parts);
        }
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<bool, Wrong> {
                let mut index = 0;
                while index < count {
                    let projected = wait!(
                        resume,
                        self.reader.project_start(resume, other, index as u32)
                    )?;
                    let field = self.reader.store().list(fields)[index];
                    pausable::set(resume, parts, index, Part::Values(field, projected));
                    index += 1;
                }
                wait!(resume, self.parts_same_start(resume, depth, parts))
            }
        })
    }

    /// A value of a record compared with a value that waits: field by
    /// field with its projections. A constructor of any other `type` is
    /// no value that waits.
    fn record_eta_start(
        self,
        resume: Resume,
        depth: u32,
        constructor: Global,
        arguments: crate::values::Values,
        other: Value,
    ) -> Start<Result<bool, Wrong>> {
        let Some(fields) = self.reader.record_fields(constructor) else {
            return Start::Done(Ok(false));
        };
        let length = self.reader.store().list(arguments).len();
        if fields == 0 || fields > length {
            return Start::Done(Ok(false));
        }
        let first = length - fields;
        let parts = pausable::alloc::<Part>(resume, fields);
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<bool, Wrong> {
                let mut index = 0;
                while index < fields {
                    let projected = wait!(
                        resume,
                        self.reader.project_start(resume, other, index as u32)
                    )?;
                    let field = self.reader.store().list(arguments)[first + index];
                    pausable::set(resume, parts, index, Part::Values(field, projected));
                    index += 1;
                }
                wait!(resume, self.parts_same_start(resume, depth, parts))
            }
        })
    }

    /// Two statements of sequences, each under the names before it: one
    /// where they are the same statement of one term and the values of
    /// what the term can read of its scope are one. A join point or the
    /// rest of a sequence of two terms is another.
    fn statements_same_start(
        self,
        resume: Resume,
        depth: u32,
        left: Statement,
        right: Statement,
    ) -> Start<Result<bool, Wrong>> {
        if left == right {
            return Start::Done(Ok(true));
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
            return Start::Done(Ok(false));
        }
        let block = self.reader.world.source(left.closure.source);
        let range = block.free_range(left.closure.term) + left.before;
        let parts = pausable::alloc::<Part>(resume, range as usize);
        for index in 0..range {
            let (Some(one), Some(other)) = (
                store.lookup(left.closure.environment, index),
                store.lookup(right.closure.environment, index),
            ) else {
                return Start::Done(Err(Wrong::Malformed));
            };
            pausable::set(resume, parts, index as usize, Part::Values(one, other));
        }
        self.parts_same_start(resume, depth, parts)
    }

    /// Two sequences stopped at a statement that takes apart one value.
    /// Of one statement of one term, they are one where they read the
    /// same of their scope; of two terms, where they take the value apart
    /// for the same constructor and have branches for the same others,
    /// and each pair of branches, and the two rests, give one value over
    /// the same new variables.
    fn takes_same_start(
        self,
        resume: Resume,
        depth: u32,
        taken: Value,
        left: Statement,
        right: Statement,
    ) -> Start<Result<bool, Wrong>> {
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<bool, Wrong> {
                if wait!(
                    resume,
                    self.statements_same_start(resume, depth, left, right)
                )? {
                    return Ok(true);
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
                let arms = |others: luminus_terms::Branches<'_>, default: Option<Branch>| {
                    let arms = others
                        .iter()
                        .map(|(number, branch)| (Some(number), branch))
                        .chain(default.map(|branch| (None, branch)))
                        .collect::<Vec<_>>();
                    pausable::push_vec(resume, arms)
                };
                let left_arms = arms(left_others, left_default);
                let right_arms = arms(right_others, right_default);
                // A statement binds its fields, then a proof of each
                // hypothesis.
                let fields = |names: usize, hypotheses: luminus_terms::Terms<'_>| {
                    names.checked_sub(hypotheses.len()).ok_or(Wrong::Malformed)
                };
                let left_fields = fields(left_names.len(), left_hypotheses)?;
                if left_constructor != right_constructor
                    || left_fields != fields(right_names.len(), right_hypotheses)?
                    || left_arms.len() != right_arms.len()
                {
                    pausable::free(resume, left_arms);
                    return Ok(false);
                }
                let mut index = 0;
                while index < left_arms.len() {
                    let (left_number, left_arm) = pausable::read(resume, left_arms)[index];
                    let (right_number, right_arm) = pausable::read(resume, right_arms)[index];
                    if left_number != right_number {
                        pausable::free(resume, left_arms);
                        return Ok(false);
                    }
                    let arm = Arm {
                        taken,
                        constructor: left_number,
                    };
                    let same = wait!(
                        resume,
                        self.branches_same_start(
                            resume,
                            depth,
                            arm,
                            (left.closure, left_block.branch_form(left_arm)),
                            (right.closure, right_block.branch_form(right_arm)),
                        )
                    )?;
                    if !same {
                        pausable::free(resume, left_arms);
                        return Ok(false);
                    }
                    index += 1;
                }
                pausable::free(resume, left_arms);
                let (inside, variables) = Reader {
                    depth,
                    ..self.reader
                }
                .under_fields(
                    resume.work(),
                    taken,
                    Some(left_constructor),
                    left_fields,
                )?;
                let variables = pausable::push_vec(resume, variables);
                let left_environment = wait!(
                    resume,
                    self.reader.fields_and_proofs_start(
                        resume,
                        left.closure,
                        variables,
                        left_fields,
                        left_hypotheses,
                    )
                )?;
                let one = wait!(
                    resume,
                    self.reader.sequence_from_start(
                        resume,
                        Closure {
                            environment: left_environment,
                            ..left.closure
                        },
                        (left_next.word(), left.before + left_names.len() as u32),
                        None,
                    )
                )?;
                let right_environment = wait!(
                    resume,
                    self.reader.fields_and_proofs_start(
                        resume,
                        right.closure,
                        variables,
                        left_fields,
                        right_hypotheses,
                    )
                )?;
                let other = wait!(
                    resume,
                    self.reader.sequence_from_start(
                        resume,
                        Closure {
                            environment: right_environment,
                            ..right.closure
                        },
                        (right_next.word(), right.before + right_names.len() as u32),
                        None,
                    )
                )?;
                let same = wait!(
                    resume,
                    self.read_by(inside).same_start(
                        resume,
                        depth + left_fields as u32,
                        one,
                        other,
                        Comparison::Same,
                    )
                );
                pausable::free(resume, variables);
                same
            }
        })
    }

    /// Two `match`es that wait on one value (`language/theory.md`,
    /// Conversion and equality). Of one term, they are one where they read
    /// the same of their scope: each variable its branches read, and a
    /// variable read only through fields at those fields. Of two terms,
    /// where they have branches for the same constructors and each pair of
    /// branches gives one value over the same new variables (`branches_same`).
    fn matches_same_start(
        self,
        resume: Resume,
        depth: u32,
        taken: Value,
        left: Closure,
        right: Closure,
    ) -> Start<Result<bool, Wrong>> {
        if left.source == right.source && left.term.structure() == right.term.structure() {
            let block = self.reader.world.source(left.source);
            let read = branches_read(block, left.term);
            let parts = pausable::alloc::<Part>(resume, read.len());
            if read.is_empty() {
                return self.parts_same_start(resume, depth, parts);
            }
            let read = pausable::push_vec(resume, read);
            return pausable::begin_made(resume, move || {
                #[coroutine]
                move |mut resume: Resume| -> Result<bool, Wrong> {
                    let store = self.reader.store();
                    let mut index = 0;
                    while index < read.len() {
                        let (variable, field) = pausable::read(resume, read)[index];
                        let (Some(mut one), Some(mut other)) = (
                            store.lookup(left.environment, variable),
                            store.lookup(right.environment, variable),
                        ) else {
                            return Err(Wrong::Malformed);
                        };
                        if let Some(field) = field {
                            one = wait!(resume, self.reader.project_start(resume, one, field))?;
                            other = wait!(resume, self.reader.project_start(resume, other, field))?;
                        }
                        pausable::set(resume, parts, index, Part::Values(one, other));
                        index += 1;
                    }
                    wait!(resume, self.parts_same_start(resume, depth, parts))
                }
            });
        }
        self.arms_same_start(resume, depth, taken, left, right)
    }

    /// Two branches, each read as evaluation reads a branch taken: its
    /// fields new variables, one for one, bound with their types where
    /// those are found (`Reader::under_fields`), and each hypothesis a
    /// proof of what it states, which no rule reads.
    fn branches_same_start(
        self,
        resume: Resume,
        depth: u32,
        arm: Arm,
        (left, left_form): (Closure, luminus_terms::BranchForm<'w>),
        (right, right_form): (Closure, luminus_terms::BranchForm<'w>),
    ) -> Start<Result<bool, Wrong>> {
        let fields = left_form.fields();
        if fields != right_form.fields() {
            return Start::Done(Ok(false));
        }
        let (inside, variables) = done_try!(
            Reader {
                depth,
                ..self.reader
            }
            .under_fields(resume.work(), arm.taken, arm.constructor, fields)
        );
        let variables = pausable::push_vec(resume, variables);
        pausable::begin_made(resume, move || {
            #[coroutine]
            move |mut resume: Resume| -> Result<bool, Wrong> {
                let left_environment = wait!(
                    resume,
                    self.reader.fields_and_proofs_start(
                        resume,
                        left,
                        variables,
                        fields,
                        left_form.hypotheses,
                    )
                )?;
                let one = wait!(
                    resume,
                    self.reader.evaluate_start(
                        resume,
                        Closure {
                            environment: left_environment,
                            term: left_form.body,
                            ..left
                        },
                        true,
                    )
                )?;
                let right_environment = wait!(
                    resume,
                    self.reader.fields_and_proofs_start(
                        resume,
                        right,
                        variables,
                        fields,
                        right_form.hypotheses,
                    )
                )?;
                let other = wait!(
                    resume,
                    self.reader.evaluate_start(
                        resume,
                        Closure {
                            environment: right_environment,
                            term: right_form.body,
                            ..right
                        },
                        true,
                    )
                )?;
                let same = wait!(
                    resume,
                    self.read_by(inside).same_start(
                        resume,
                        depth + fields as u32,
                        one,
                        other,
                        Comparison::Same
                    )
                );
                pausable::free(resume, variables);
                same
            }
        })
    }

    /// Two `match`es of two terms, branch by branch.
    fn arms_same_start(
        self,
        resume: Resume,
        depth: u32,
        taken: Value,
        left: Closure,
        right: Closure,
    ) -> Start<Result<bool, Wrong>> {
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
            return Start::Done(Err(Wrong::Malformed));
        };
        let left_arms: Vec<(Option<u32>, Branch)> = left_branches
            .iter()
            .map(|(number, branch)| (Some(number), branch))
            .chain(left_default.map(|branch| (None, branch)))
            .collect();
        let right_arms: Vec<(Option<u32>, Branch)> = right_branches
            .iter()
            .map(|(number, branch)| (Some(number), branch))
            .chain(right_default.map(|branch| (None, branch)))
            .collect();
        if left_arms.len() != right_arms.len() {
            return Start::Done(Ok(false));
        }
        let mut parts = Vec::with_capacity(left_arms.len());
        for ((left_number, left_arm), (right_number, right_arm)) in
            left_arms.into_iter().zip(right_arms)
        {
            if left_number != right_number {
                return Start::Done(Ok(false));
            }
            let arm = Arm {
                taken,
                constructor: left_number,
            };
            parts.push(Part::Branches(arm, (left, left_arm), (right, right_arm)));
        }
        self.parts_same_start(resume, depth, pausable::push_vec(resume, parts))
    }

    fn all_same_start(
        self,
        resume: Resume,
        depth: u32,
        left: &[Value],
        right: &[Value],
    ) -> Start<Result<bool, Wrong>> {
        if left.len() != right.len() {
            return Start::Done(Ok(false));
        }
        let parts = pausable::alloc::<Part>(resume, left.len());
        for (index, (left, right)) in left.iter().zip(right).enumerate() {
            pausable::set(resume, parts, index, Part::Values(*left, *right));
        }
        self.parts_same_start(resume, depth, parts)
    }

    /// Two `match`es on proofs of one proposition, by their motives and
    /// branches only: each value that waits at its first `match` on a
    /// proof, and what is done to each after it.
    fn proofs_matched_start(
        self,
        resume: Resume,
        depth: u32,
        (left_head, left_spine): (Head, Spine),
        (right_head, right_spine): (Head, Spine),
    ) -> Start<Result<bool, Wrong>> {
        let store = self.reader.store();
        let left = store.eliminations(left_spine);
        let right = store.eliminations(right_spine);
        let first = |eliminations: &[Elimination]| {
            eliminations
                .iter()
                .position(|elimination| matches!(elimination, Elimination::Match(_)))
        };
        let (Some(left_at), Some(right_at)) = (first(&left), first(&right)) else {
            return Start::Done(Ok(false));
        };
        let before = |eliminations: &[Elimination]| {
            eliminations.iter().fold(Spine::NONE, |spine, elimination| {
                store.extend(spine, *elimination)
            })
        };
        let (left_before, right_before) = (before(&left[..left_at]), before(&right[..right_at]));
        let scrutinee = |head, spine| store.value(Node::Waits { head, spine });
        let work = resume.work();
        if !done_try!(self.known_proof(work, scrutinee(left_head, left_before)))
            || !done_try!(self.known_proof(work, scrutinee(right_head, right_before)))
        {
            return Start::Done(Ok(false));
        }
        self.eliminations_same_start(
            resume,
            depth,
            (left_head, left_before),
            &left[left_at..],
            &right[right_at..],
        )
    }

    /// Two spines of two values that wait, the left on `head`.
    fn spines_same_start(
        self,
        resume: Resume,
        depth: u32,
        head: Head,
        left: Spine,
        right: Spine,
    ) -> Start<Result<bool, Wrong>> {
        let store = self.reader.store();
        let left = store.eliminations(left);
        let right = store.eliminations(right);
        self.eliminations_same_start(resume, depth, (head, Spine::NONE), &left, &right)
    }

    /// Two lists of eliminations, one for one; the left one done to the
    /// value that waits on `head` with `spine` done to it, which each
    /// `match` and each statement that takes a value apart takes apart
    /// as it stands there. The lists are read before any part is
    /// compared.
    fn eliminations_same_start(
        self,
        resume: Resume,
        depth: u32,
        (head, mut spine): (Head, Spine),
        left: &[Elimination],
        right: &[Elimination],
    ) -> Start<Result<bool, Wrong>> {
        let store = self.reader.store();
        if left.len() != right.len() {
            return Start::Done(Ok(false));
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
                let parts = pausable::push_vec(resume, parts);
                return pausable::begin_made(resume, move || {
                    #[coroutine]
                    move |mut resume: Resume| -> Result<bool, Wrong> {
                        wait!(resume, self.parts_same_start(resume, depth, parts))?;
                        Ok(false)
                    }
                });
            }
        }
        self.parts_same_start(resume, depth, pausable::push_vec(resume, parts))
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
