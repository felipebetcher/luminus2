//! The questions asked of conversion (`machine.rs`): whether two values
//! convert, as they stand, with the levels aside, as written, as a fit,
//! and where two types differ; each a run of the machine from one pair.
//!
//! The question of where two types differ (`blocked_beside`) is this
//! comparison with another type of difference (`undecided.rs`,
//! `Difference`): a loop over pairs that must all hold goes on past a
//! pair apart, and a spine goes on along its parts only where the two
//! are of one shape (`spines_compared`). Everything else is the same
//! text, with the same answer.
//!
//! **Fit.** A type found fits a type expected (`conversion_fit`) where the
//! two convert, but that a sort of the first is at a level at most that
//! of the other, a function type fits by its result, and a `type` by its
//! covariant levels: the direction is kept along those and nowhere else,
//! as Rocq's `CUMUL` beside `CONV` (`kernel/conversion.ml`). Two sorts
//! that convert are at one level. Two mentions of one member are one
//! where their arguments are one and whoever runs the rules says their
//! levels are (`level.rs`); what a comparison tried as written kept of
//! levels goes with it where it does not answer.
//!
//! Time: that of the run of the machine over the pair asked.

use crate::comparison::arguments::ArgumentsThen;
use crate::comparison::machine::Answer;
use crate::comparison::readings::No;
use crate::comparison::stack::Mode;
use crate::comparison::undecided::Conversion;
use crate::comparison::undecided::{Beside, Blocked, Difference};
use crate::layer::Aside;
use crate::layer::Converting;
use crate::value::{Arguments, Value};
use luminus_rules_block_in_work::run::Wrong;
use luminus_terms::Unknown;
use luminus_values::value::ValueForm;

/// How two values compare as they stand, solving nothing
/// (`Check::compared_as_it_stands`). A comparison that met an unknown
/// not solved yet says so, with each unknown its pairs wait on, so no
/// asker can read "not known yet" as "apart": what it does there is its
/// own to say.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum AsItStands {
    Equal,
    /// They differ whatever is solved later (`No`).
    Apart,
    /// The pairs it could not decide wait on these unknowns, in the order
    /// conversion met them.
    Waits(Vec<Unknown>),
}

/// One more comparison that sets levels aside for the extent of a walk
/// (`luminus_structures`, `setting.rs`, `Check::levels_aside`): the
/// count that stood is put back after. The machine of conversion counts
/// those its rests hold itself, since a rest is no walk on the stack
/// (`run`). O(1).
pub(crate) struct LevelsAside;

impl<'s, L: crate::layer::HoldsConverting<'s>> luminus_structures::setting::Setting<L>
    for LevelsAside
{
    /// The count that stood.
    type Before = u32;

    fn put(self, check: &mut L, _: luminus_structures::setting::Bracket) -> u32 {
        check.converting().kept.comparisons_mut().levels_aside_put()
    }

    fn put_back(before: u32, check: &mut L, _: luminus_structures::setting::Bracket) {
        check
            .converting()
            .kept
            .comparisons_mut()
            .levels_aside_back(before);
    }
}

impl<'s> Converting<'_, 's> {
    /// `conversion`, asked by whoever drives the rules for its answer
    /// alone: the facts about levels it asks are answered and none is
    /// kept (`Check::levels_asked`).
    ///
    /// # Errors
    ///
    /// As `conversion`.
    pub fn conversion_asked(&mut self, left: Value, right: Value) -> Result<Conversion, Wrong> {
        self.levels_asked(|check| check.conversion(left, right))
    }

    /// How two values compare as they stand, solving nothing: equal,
    /// apart, or waiting on the unknowns its pairs met (`AsItStands`).
    /// O(the comparison), and the pairs it left once more.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn compared_as_it_stands_asked(
        &mut self,
        left: Value,
        right: Value,
    ) -> Result<AsItStands, Wrong> {
        self.levels_asked(|check| check.compared_as_it_stands(left, right))
    }

    /// `compared_as_it_stands` with their levels aside: whether they are
    /// one shape, as the sides of an equation are read, which is at every
    /// level (`Check::levels_aside`).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn compared_levels_aside(
        &mut self,
        left: Value,
        right: Value,
    ) -> Result<AsItStands, Wrong> {
        self.levels_aside(|check| check.compared_as_it_stands(left, right))
    }

    /// A conversion's answer as `AsItStands`: the unknowns of its pairs,
    /// read before anything that made them is given up.
    fn as_it_stands(&self, answer: Conversion) -> AsItStands {
        match answer {
            Conversion::Equal => AsItStands::Equal,
            Conversion::Apart(_) => AsItStands::Apart,
            Conversion::Blocked(blocked) => {
                let mut on: Vec<Unknown> = Vec::new();
                for pair in self.blocked_pairs(blocked) {
                    if !on.contains(&pair.on()) {
                        on.push(pair.on());
                    }
                }
                AsItStands::Waits(on)
            }
        }
    }

    /// How two atoms of a reading compare as they stand, solving
    /// nothing: equal, different, or waiting on an unknown
    /// (`reader.rs`).
    pub(crate) fn atoms_compared(
        &mut self,
        left: Value,
        right: Value,
    ) -> Result<Conversion, Wrong> {
        let trial = self.trial();
        let answer = self.compare(left, right, Mode::Lazy);
        if !matches!(answer, Ok(Conversion::Equal)) {
            self.give_up(trial);
        }
        answer
    }

    /// Where a type found that does not fit a type expected differs
    /// from it, as whoever casts the one to the other asks it: the pairs
    /// the comparison of `conversion_fit` leaves blocked, past every pair
    /// apart, so that which pairs are given does not follow their order
    /// (`undecided.rs`, `Beside`). None where it leaves none. Nothing is
    /// solved, and what the comparison kept is given up where the two
    /// are not one, as `atoms_compared` gives it up. O(the nodes of the
    /// two types it reads, past the first pair apart as before it).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn blocked_beside(
        &mut self,
        found: Value,
        expected: Value,
    ) -> Result<Option<Blocked>, Wrong> {
        let trial = self.trial();
        let answer: Conversion<Beside> = self.compare_towards(found, expected, Mode::Lazy, true)?;
        if !answer.is_equal() {
            self.give_up(trial);
        }
        Ok(match answer {
            Conversion::Equal => None,
            Conversion::Blocked(blocked) => Some(blocked),
            Conversion::Apart(apart) => apart.beside(),
        })
    }

    /// Whether two values are one as they are written, with nothing
    /// opened and no unknown solved.
    pub(crate) fn as_written(&mut self, left: Value, right: Value) -> Answer<Conversion> {
        self.compare(left, right, Mode::AsWritten)
    }

    /// Whether two values are one as written, solving nothing: what the
    /// comparison kept goes where it does not show them one.
    pub(crate) fn one_as_written(&mut self, left: Value, right: Value) -> Answer<bool> {
        if left == right {
            return Ok(true);
        }
        let trial = self.trial();
        let answer: Answer<Conversion> = self.compare(left, right, Mode::AsWritten);
        let one = matches!(answer, Ok(Conversion::Equal));
        if !one {
            self.give_up(trial);
        }
        answer.map(|_| one)
    }

    /// Whether two types are one as written, their levels aside: what a
    /// comparison tried keeps goes where it does not show them one.
    pub(crate) fn one_shape_as_written(&mut self, left: Value, right: Value) -> Answer<bool> {
        let trial = self.trial();
        let one = self
            .levels_aside(|check| check.compare::<No>(left, right, Mode::AsWritten))?
            .is_equal();
        if !one {
            self.give_up(trial);
        }
        Ok(one)
    }

    /// Whether two values that wait on one head are one as written, as
    /// a rule of computation asks of a call against its left side.
    pub(crate) fn written_compared(&mut self, left: Value, right: Value) -> Answer<Conversion> {
        self.run(|check, rests| check.written_begins(rests, left, right, Mode::Lazy))
    }

    /// Whether two runs of arguments are one, pair by pair.
    pub(crate) fn arguments_compared(
        &mut self,
        left: Arguments,
        right: Arguments,
    ) -> Answer<Conversion> {
        self.run(|check, rests| {
            check.arguments_begin(
                rests,
                left,
                right,
                left.count(),
                Mode::Lazy,
                None,
                ArgumentsThen::Answer,
            )
        })
    }
}

/// What of `questions.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait QuestionsForRules<'s> {
    /// Whether two values convert: equal, apart, or blocked on what it
    /// could not decide, which no one is asked to solve: the asker goes on
    /// from the pairs.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    fn conversion(&mut self, left: Value, right: Value) -> Result<Conversion, Wrong>;
    /// Whether two values convert as they stand: an unknown one of them
    /// meets is not solved, and the two are then not known to be one.
    /// The rules' own question, where an unknown is the driver's and the
    /// rule waits or refuses on it; whoever drives the rules asks
    /// `compared_as_it_stands`, which tells an unknown met from apart.
    fn converts_as_it_stands(&mut self, left: Value, right: Value) -> Result<bool, Wrong>;
    /// `compared_as_it_stands_asked`, for a rule: the facts about levels
    /// of two values that are one are kept.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    fn compared_as_it_stands(&mut self, left: Value, right: Value) -> Result<AsItStands, Wrong>;
    /// Whether two values convert as they stand with their levels aside,
    /// as `compared_levels_aside`, the rules' own question.
    fn converts_levels_aside(&mut self, left: Value, right: Value) -> Result<bool, Wrong>;
    /// Whether a value is an occurrence of another, for a type written
    /// over the other: the value is a variable or waits, what a member
    /// with no body gives included, the two convert as they stand, and
    /// the value is no value of a type of one value. Conversion takes
    /// such a value as equal to any value that waits (`unless_one_value`),
    /// so it would occur wherever a value that waits stands, of its type
    /// or not: `s.below`, a proof in a field of a record, is no
    /// occurrence of a variable of `Natural`. Whether it is of one value
    /// is asked as conversion asks it (`waits_at_one_value`), and only
    /// where the two convert. O(the comparison), and for a value that
    /// converts O(its eliminations) the first time its type is found.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    fn occurs_as(&mut self, value: Value, of: Value) -> Result<bool, Wrong>;
    /// Whether a type found fits a type expected: the two convert, but
    /// that a sort of the first is at a level at most that of the other,
    /// a function type fits by its result, and a `type` by its covariant
    /// levels (`language/theory.md`, Universes).
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    fn conversion_fit(&mut self, found: Value, expected: Value) -> Result<Conversion, Wrong>;
}

impl<'s> QuestionsForRules<'s> for Converting<'_, 's> {
    fn conversion(&mut self, left: Value, right: Value) -> Result<Conversion, Wrong> {
        self.compare(left, right, Mode::Lazy)
    }

    fn converts_as_it_stands(&mut self, left: Value, right: Value) -> Result<bool, Wrong> {
        Ok(self.atoms_compared(left, right)?.is_equal())
    }

    fn compared_as_it_stands(&mut self, left: Value, right: Value) -> Result<AsItStands, Wrong> {
        let trial = self.trial();
        let answer = self
            .compare(left, right, Mode::Lazy)
            .map(|answer| self.as_it_stands(answer));
        if !matches!(answer, Ok(AsItStands::Equal)) {
            self.give_up(trial);
        }
        answer
    }

    fn converts_levels_aside(&mut self, left: Value, right: Value) -> Result<bool, Wrong> {
        self.levels_aside(|check| check.converts_as_it_stands(left, right))
    }

    // tidy(as_it_stands): an unknown holds no occurrence of the scrutinee (`language/syntax.md`,
    // Refinement); any other form is what it is
    fn occurs_as(&mut self, value: Value, of: Value) -> Result<bool, Wrong> {
        let forced = self.force(value)?;
        let waits = match forced.as_it_stands() {
            ValueForm::Neutral(_) | ValueForm::Local(_) => true,
            ValueForm::Rigid(rigid) => {
                let global = self.machine.region()[rigid].global();
                self.machine.has_no_body(self.writer, global)
            }
            ValueForm::Sort(..)
            | ValueForm::Constructed(_)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => false,
        };
        if !waits || !self.converts_as_it_stands(forced, of)? {
            return Ok(false);
        }
        Ok(!self.waits_at_one_value(forced)?)
    }

    fn conversion_fit(&mut self, found: Value, expected: Value) -> Result<Conversion, Wrong> {
        self.compare_towards(found, expected, Mode::Lazy, true)
    }
}
