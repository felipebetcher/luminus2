//! Conversion as a part and a view: what conversion keeps (`kept.rs`) is
//! a field of the check (`luminus_rules`, `Check`), side by side with
//! the parts of work, and every operation of conversion is a method of
//! the view (`Converting`): a borrow of exactly the parts conversion
//! reads, made by whoever holds them (`HoldsConverting`).
//!
//! The view holds the writer, the machine, the open entries (read only),
//! what work keeps and what conversion keeps, each a field, so a rule of
//! conversion reaches two parts at once by their fields. A rule that
//! only the rules above may run is a method of a trait of its module
//! that `luminus_rules` does not re-export (`TelescopeForRules` and the
//! like), its body written there once; a rule whoever drives the rules
//! may run is a public method of the view.
//!
//! An attempt marks the region with what conversion keeps, since the
//! answers that follow it are conversion's (`Follows`), and takes back
//! what was kept since (`ConversionKept::mark`).
//!
//! Time: a view is made in O(1); a mark costs the depth of the
//! comparisons and of the walks in work; a rollback what was kept since.
//! Space: the answers kept.

use crate::rules_only::TelescopeForRules;
use luminus_work::builder::Writer;
use luminus_work::entries::Entries;
use luminus_work::kept::WorkKept;
use luminus_work::layer::{Layer, Levels, ReadsWork, Steps, Working};
use luminus_work::run::Wrong;

use crate::comparison::machine::Comparisons;
use crate::comparison::readings::Comparing;
use crate::evaluate::State;
use crate::kept::{ConversionKept, LevelsMark};
use crate::memos::{ValuesBeside, ValuesBesideMark};
use crate::types::class::Answered;
use crate::types::walk::Walking;
use crate::value::{Local, Value};
use luminus_structures::Part;

/// Conversion at work: the parts of the check it reads and writes, and
/// no other. Made by whoever holds them (`HoldsConverting`), in O(1), and
/// never stored.
pub struct Converting<'c, 's> {
    /// The writer of the block in work.
    pub(crate) writer: &'c mut Writer<'s>,
    /// The machine of evaluation and the region.
    pub(crate) machine: &'c mut State<'s>,
    /// The open entries of the block in work, which conversion reads.
    pub(crate) entries: &'c Entries,
    /// What the layer of work keeps: the limits, the attempts, the rows.
    pub(crate) work: &'c mut WorkKept<'s>,
    /// What conversion keeps.
    pub(crate) kept: &'c mut ConversionKept<'s>,
}

/// What conversion reads through a shared borrow, of the region and of
/// what it keeps alone: whoever holds the parts reads it so, the check
/// and the views, and a driver through the check, writing nothing. Each
/// is written once, here. O(1) unless said.
pub trait ConversionReads<'s>: ReadsWork<'s> {
    /// What conversion keeps, read.
    fn conversion_kept(&self) -> &ConversionKept<'s>;

    /// The deepest refinement in force a reading that began at `start`
    /// read: what it found holds wherever that one is in force.
    #[must_use]
    fn read_under(&self, start: crate::value::ReadingStart) -> crate::value::ReadUnder {
        self.state().region().read_under(start)
    }

    /// Whether what was learned under a refinement still holds: it is
    /// among those in force, or is none. O(the refinements in force).
    #[must_use]
    fn in_force(&self, refinement: Option<crate::value::Refinement>) -> bool {
        self.state().region().in_force(refinement)
    }

    /// The unknown the first pair of a blocked answer waits on
    /// (`ConversionKept::first_waits_on`). O(the nodes above that pair).
    #[must_use]
    fn first_waits_on(
        &self,
        blocked: crate::comparison::undecided::Blocked,
    ) -> Option<luminus_terms::Unknown> {
        self.conversion_kept().first_waits_on(blocked)
    }
}

/// The view reads the parts it holds.
impl<'s> ReadsWork<'s> for Converting<'_, 's> {
    fn work(&self) -> &Writer<'s> {
        self.writer
    }
    fn state(&self) -> &State<'s> {
        self.machine
    }
    fn entries(&self) -> &Entries {
        self.entries
    }
    fn work_kept(&self) -> &WorkKept<'s> {
        self.work
    }
}

impl<'s> ConversionReads<'s> for Converting<'_, 's> {
    fn conversion_kept(&self) -> &ConversionKept<'s> {
        self.kept
    }
}

/// What holds the parts conversion reads, and lends them as the view
/// (`Converting`): the layer of conversion, the layers above it, and the
/// view itself. A view is made in O(1).
pub trait HoldsConverting<'s> {
    /// The view of conversion, from the parts held.
    fn converting(&mut self) -> Converting<'_, 's>;
}

/// The view of conversion over the parts of work and what conversion
/// keeps, lent by whoever holds them: the check, or a view of the rules
/// above. Whoever drives the rules cannot name this crate, nor reach the
/// parts. O(1).
#[inline]
pub fn converting_of<'c, 's>(
    working: Working<'c, 's>,
    kept: &'c mut ConversionKept<'s>,
) -> Converting<'c, 's> {
    let Working {
        writer,
        machine,
        entries,
        kept: work,
    } = working;
    Converting {
        writer,
        machine,
        entries,
        work,
        kept,
    }
}

/// Where what conversion keeps stood at a mark, with the region beside
/// it (`ConversionKept::mark`).
pub struct ConversionMark {
    values: ValuesBesideMark,
    comparisons: Comparisons,
    comparing: Option<Comparing>,
    walking: Walking,
    levels: LevelsMark,
}

/// A view lends itself again, for code generic over what holds the parts
/// (`Aside`).
impl<'s> HoldsConverting<'s> for Converting<'_, 's> {
    #[inline]
    fn converting(&mut self) -> Converting<'_, 's> {
        Converting {
            writer: self.writer,
            machine: self.machine,
            entries: self.entries,
            work: self.work,
            kept: self.kept,
        }
    }
}

impl<'s> Layer<'s> for Converting<'_, 's> {
    fn steps(&mut self) -> Steps<'_, 's> {
        luminus_work::layer::steps_of(self.machine)
    }

    fn walk_stack(&mut self) -> &mut luminus_structures::GrowingStack {
        self.machine.stack()
    }
}

impl<'s> Converting<'_, 's> {
    /// The value of a term of the block in work.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a term no typed term reduces to.
    pub(crate) fn evaluate(
        &mut self,
        term: luminus_terms::Term,
        environment: crate::value::Environment,
    ) -> Result<Value, Wrong> {
        let root = self.machine.root();
        Ok(self
            .machine
            .evaluate(self.writer, root, term, environment)?)
    }

    /// Puts a rule of computation in force, the answers that follow the
    /// region told. O(1).
    fn put_in_force(&mut self, rule: crate::value::RuleInForce) -> crate::value::Refinement {
        self.machine
            .values()
            .put_in_force(rule, &mut self.kept.memos)
    }

    /// Whether a rule of computation is in force, read as a refinement is
    /// (`Region::rule_in_force`). O(the refinements in force).
    pub(crate) fn rule_in_force(&mut self, rule: crate::value::RuleInForce) -> bool {
        self.machine.values().rule_in_force(rule)
    }

    /// The number of the shape of a member at the values given it among
    /// the shapes conversion keeps (`memos.rs`). O(the values), each
    /// shaped once, from the shapes of its parts.
    ///
    /// # Errors
    ///
    /// `Malformed` where a run of the arguments of a value is not filled.
    pub(crate) fn call_shape_number(
        &mut self,
        mention: crate::value::Mention,
        arguments: &[Value],
    ) -> Result<u32, Wrong> {
        Ok(self.machine.call_shape_number(
            self.writer,
            &mut self.kept.memos.shapes,
            mention,
            arguments,
        )?)
    }
}

/// The refinement in force for the extent of a walk (`luminus_structures`,
/// `setting.rs`): each says what it puts in force, and the refinement in
/// force before is put back after, which ends whatever the walk put in
/// force too (`refine_to`). O(1) to put, beside the locals defined, and
/// O(the refinements ended) to put back.
pub enum Refined<'a> {
    /// The refinement given, which something kept was made under.
    As(Option<crate::value::Refinement>),
    /// A rule of computation in force beside those in force.
    Rule(crate::value::RuleInForce),
    /// Each local defined as its value, in order.
    Defining(&'a [(Local, Value)]),
    /// Nothing: what the walk puts in force ends with it.
    ByTheWalk,
}

impl<'s, L: HoldsConverting<'s>> luminus_structures::setting::Setting<L> for Refined<'_> {
    /// The refinement in force before.
    type Before = Option<crate::value::Refinement>;

    fn put(self, check: &mut L, _: luminus_structures::setting::Bracket) -> Self::Before {
        let mut check = check.converting();
        let before = check.machine.region().refined();
        match self {
            Self::As(to) => check.refine_to(to),
            Self::Rule(rule) => {
                check.put_in_force(rule);
            }
            Self::Defining(defined) => {
                for &(local, value) in defined {
                    check.refine_local(local, value);
                }
            }
            Self::ByTheWalk => {}
        }
        before
    }

    fn put_back(before: Self::Before, check: &mut L, _: luminus_structures::setting::Bracket) {
        check.converting().refine_to(before);
    }
}

/// What any layer at or above conversion runs on it, with code of its
/// own layer: a walk whose answer says whether it is final, comparisons
/// that read no level, a question whose facts about levels are not kept,
/// what the checker computes, and code under another refinement.
pub trait Aside<'s>: HoldsConverting<'s> + Sized {
    /// The one walk over the binders of a telescope not given yet: each
    /// is met at its type under the values given before it, and given
    /// what `at` says of it, a new variable, a value of its own, or
    /// nothing where the walk stops with an answer (`telescope.rs`).
    /// O(the binders) beside `at`.
    ///
    /// # Errors
    ///
    /// What `at` refuses, and what a binder's type refuses to evaluate.
    fn over_binders<T, E: From<Wrong>>(
        &mut self,
        telescope: &mut crate::types::telescope::Telescope,
        mut at: impl FnMut(&mut Self, &crate::types::telescope::Telescope, Value) -> Result<Gives<T>, E>,
    ) -> Result<Option<T>, E> {
        while telescope.given() < telescope.count() {
            let type_ = self.converting().parameter(telescope)?;
            let value = match at(self, telescope, type_)? {
                Gives::Variable => self.converting().machine.values().local(type_).into(),
                Gives::Value(value) => value,
                Gives::Stops(answer) => return Ok(Some(answer)),
            };
            self.converting().give(telescope, value)?;
        }
        Ok(None)
    }

    /// Gives each binder of a telescope not given yet a new variable of
    /// its type, for the result after them: each type with its
    /// variable, in order. O(the binders).
    ///
    /// # Errors
    ///
    /// What a binder's type refuses to evaluate.
    fn open_binders(
        &mut self,
        telescope: &mut crate::types::telescope::Telescope,
    ) -> Result<Vec<(Value, Local)>, Wrong> {
        let mut opened = Vec::new();
        self.over_binders(telescope, |check, _, type_| {
            let variable = check.converting().machine.values().local(type_);
            opened.push((type_, variable));
            Ok::<_, Wrong>(Gives::<()>::Value(variable.into()))
        })?;
        Ok(opened)
    }

    /// Runs a walk and says whether what it answers is final: not where
    /// it read what is only the least so far of the block in work
    /// (`luminus_values`, `Least`). The caller asks again where the block
    /// ends, so nothing read around the walk rests on that read.
    fn answered<T>(&mut self, walk: impl FnOnce(&mut Self) -> T) -> Answered<T> {
        let mark = self.converting().machine.region().finality_mark();
        let value = walk(self);
        match self.converting().machine.values().take_not_final(mark) {
            true => Answered::NotFinal(value),
            false => Answered::Final(value),
        }
    }

    /// Runs a comparison that reads shapes and no level.
    fn levels_aside<T>(&mut self, inside: impl FnOnce(&mut Self) -> T) -> T {
        luminus_structures::setting::with(self, crate::comparison::questions::LevelsAside, inside)
    }

    /// Runs a question whoever drives the rules asks for its answer
    /// alone: each fact about levels asked inside is answered as it can
    /// stand with those kept, and none is kept. What a block states of
    /// its levels is what the typing of its terms asks, and a question
    /// asked on the way to a term is none of it. O(the facts taken back).
    fn levels_asked<T>(&mut self, inside: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.converting().kept.facts().map(|facts| facts.mark());
        let answer = inside(self);
        if let (Some(facts), Some(mark)) = (self.converting().kept.facts(), mark) {
            facts.back(mark);
        }
        answer
    }

    /// Runs `run` as the checker runs what it computes, with its memory:
    /// there an allocation never fails (`equation.rs`, `allocated_call`).
    /// The rule is put in force as a refinement of the region
    /// (`RuleInForce`), so what is in force is part of every answer kept:
    /// one that read the rule lives in it, and one found before that
    /// waits is not read under it. O(1) beside `run`, and what ending the
    /// refinement forgets.
    fn in_checker<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let rule = Refined::Rule(crate::value::RuleInForce::AllocationNeverFails);
        luminus_structures::setting::with(self, rule, run)
    }

    /// Runs `inside` under the refinement `to`, and comes back to the one
    /// in force before: the refinement something kept was made under,
    /// which the rules read off what they kept. O(the refinements between
    /// the two, both ways) beside `inside`.
    fn refined_as<T>(
        &mut self,
        to: Option<crate::value::Refinement>,
        inside: impl FnOnce(&mut Self) -> T,
    ) -> T {
        luminus_structures::setting::with(self, Refined::As(to), inside)
    }
}

/// What a walk over the binders of a telescope gives the one it meets
/// (`Aside::over_binders`).
pub enum Gives<T> {
    /// A new variable of its type.
    Variable,
    /// A value a rule found of its type.
    Value(Value),
    /// Nothing: the walk stops there with this answer.
    Stops(T),
}

impl<'s, L: HoldsConverting<'s>> Aside<'s> for L {}

/// What conversion keeps marks itself with the region beside it, the
/// answers kept beside the values being marked with the values
/// (`ValuesBeside`): one piece of the mark of the whole check
/// (`luminus_typing`, `Typing::mark_whole`), which names every part.
/// Whoever drives the rules cannot name this crate. Every field is named
/// here. O(the depth of the comparisons and walks in work) to mark.
impl<'s> ConversionKept<'s> {
    /// Marks what conversion keeps and the region, to come back to with
    /// `back`.
    pub fn mark(&mut self, machine: &mut State<'s>) -> ConversionMark {
        let values = ValuesBeside {
            region: machine.values(),
            memos: &mut self.memos,
        }
        .mark();
        ConversionMark {
            values,
            comparisons: self.comparisons.clone(),
            comparing: self.comparing,
            walking: self.walking.clone(),
            levels: self.levels_mark_whole(),
        }
    }

    /// Gives up what conversion and the region did since a mark; the
    /// facts about levels kept since stay where `levels` says.
    pub fn back(&mut self, machine: &mut State<'s>, mark: ConversionMark, levels: Levels) {
        let ConversionMark {
            values,
            comparisons,
            comparing,
            walking,
            levels: facts,
        } = mark;
        ValuesBeside {
            region: machine.values(),
            memos: &mut self.memos,
        }
        .back(values);
        self.comparisons = comparisons;
        self.comparing = comparing;
        self.walking = walking;
        self.levels_back(facts, levels);
    }

    /// Keeps what conversion and the region did since a mark.
    pub fn keep(&mut self, machine: &mut State<'s>, mark: ConversionMark) {
        let ConversionMark {
            values,
            // What nests is as the walk left it.
            comparisons: _,
            comparing: _,
            walking: _,
            levels,
        } = mark;
        ValuesBeside {
            region: machine.values(),
            memos: &mut self.memos,
        }
        .keep(values);
        self.levels_kept(levels);
    }
}

/// What of `layer.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait RefiningForRules<'s> {
    /// Puts the refinement `to` in force, ending those in force until it
    /// is found, the answers that follow the region told (`Follows`): the
    /// rules' own, where a branch ends or where kept work is taken up
    /// (`refined_as`). A driver names none, so no branch's facts hold
    /// outside it. O(the refinements ended).
    fn refine_to(&mut self, to: Option<crate::value::Refinement>);
    /// Puts in force that a local is a value, the answers that follow the
    /// region told. O(1).
    fn refine_local(
        &mut self,
        local: crate::value::Local,
        value: crate::value::Value,
    ) -> crate::value::Refinement;
    /// Says that the position moved, the answers that read it told.
    fn position_moved_here(&mut self);
}

impl<'s> RefiningForRules<'s> for Converting<'_, 's> {
    fn refine_to(&mut self, to: Option<crate::value::Refinement>) {
        self.machine.values().restore(to, &mut self.kept.memos);
    }

    fn refine_local(
        &mut self,
        local: crate::value::Local,
        value: crate::value::Value,
    ) -> crate::value::Refinement {
        self.machine
            .values()
            .refine(local, value, &mut self.kept.memos)
    }

    fn position_moved_here(&mut self) {
        self.machine.values().position_moved(&mut self.kept.memos);
    }
}
