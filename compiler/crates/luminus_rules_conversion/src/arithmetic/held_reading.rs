//! **A reading kept open** (`HeldReading`): one question's hypotheses
//! are read into one problem as they come, each once, and a goal is
//! stated inside `aside`, which takes it back (`read_held_goal`). Every
//! part of a reader only grows while it reads, so a mark is its lengths
//! and taking back truncates them. What a reading reads of a value
//! stays: a goal whose numbers were read first (`read_held_terms`) reads
//! only its statement after the mark. `read_hole` is a reading kept
//! open over its hypotheses and its goal, so the two read one problem.
//!
//! Time: O(the heads read); taking back is O(what was read since the mark).
//! Space: the problem, the atoms, the shapes and the keys of the reading
//! kept open.
//!
//! tidy(as_it_stands): the one reader of numbers: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::arithmetic::propositions::facts_of;
use crate::arithmetic::reader::Opened;
use crate::arithmetic::reader::Reader;
use crate::arithmetic::reader::Reading;
use crate::arithmetic::reader::Said;
use crate::arithmetic::reader::Sort;
use crate::arithmetic::reader::Source;
use crate::arithmetic::reader::Unread;
use crate::layer::Converting;
use crate::value::Value;
use luminus_rules_block_in_work::run::Wrong;
use luminus_structures::Integer;
use luminus_terms::Known;
use luminus_terms::arithmetic::{Form, Guarded};

/// A reading kept open (`read_held_hypothesis`): the hypotheses of one
/// question read into one problem as each comes, each once, and a goal
/// stated over them and taken back (`aside`), as an incremental
/// solver asserts and retracts (de Moura and Bjørner, "Z3: An Efficient
/// SMT Solver", 2008, its push and pop). What a reading reads of a value
/// stays read: an atom met, the unknown a call stands for and what it
/// states of it, so a goal asked again meets them and reads only its
/// statement. Read the same, in the same order, it is the problem
/// `read_hole` reads, the one the rules check a certificate against.
pub struct HeldReading {
    reader: Reader,
    /// The hypotheses read, the place of the next.
    hypotheses: usize,
}

/// A goal opened once (`Converting::held_goal`): the binders of its
/// function types, in order, and the goal under them.
pub struct HeldGoal {
    binders: Vec<Value>,
    result: Value,
}

/// Where a reading kept open stood (`HeldReading::aside`, `mark`): the
/// length of each of its parts, every one of which only grows while it
/// is read.
#[derive(Clone, Copy)]
pub struct HeldMark {
    unknowns: u32,
    facts: usize,
    differences: usize,
    guarded: usize,
    products: usize,
    calls: usize,
    depth: bool,
    atoms: usize,
    atoms_met: usize,
    keyed: usize,
    unkeyed: usize,
    read: usize,
    products_read: usize,
    made: usize,
    fractions: usize,
    positive: usize,
    depth_facts: usize,
    hypotheses: usize,
    shapes: luminus_values::shape::ShapesMark,
    atom_shapes: luminus_values::shape::ShapesMark,
    keys: crate::arithmetic::atom_keys::AtomKeysMark,
}

impl Default for HeldReading {
    fn default() -> Self {
        Self::new()
    }
}

impl HeldReading {
    /// A reading of nothing yet.
    #[must_use]
    pub fn new() -> Self {
        Self {
            reader: Reader::new(None),
            hypotheses: 0,
        }
    }

    /// What it read so far. O(1).
    #[must_use]
    pub fn reading(&self) -> &Reading {
        &self.reader.reading
    }

    /// Runs `aside` on the reading and takes back what it read there, on
    /// every path: a goal read over the hypotheses is the goal's alone.
    /// O(what `aside` read) beside `aside`.
    // tidy(handed_code): a reading kept open is a structure its driver holds, not the check: the
    // code is given that reading alone, and what it read there is taken back on every path, a `?`
    // included, as an incremental solver pops what it pushed
    pub fn aside<T>(&mut self, aside: impl FnOnce(&mut Self) -> T) -> T {
        let mark = self.mark();
        let answer = aside(self);
        self.back(mark);
        answer
    }

    /// Where it stands now, for whoever takes it back there (`back`),
    /// as a solver kept across questions pops to a level. O(1).
    #[must_use]
    pub fn mark(&mut self) -> HeldMark {
        let shapes = luminus_structures::Part::mark(&mut self.reader.shapes);
        let atom_shapes = luminus_structures::Part::mark(&mut self.reader.atom_shapes);
        let reader = &self.reader;
        let reading = &reader.reading;
        HeldMark {
            unknowns: reading.problem.unknowns,
            facts: reading.problem.facts.len(),
            differences: reading.problem.differences.len(),
            guarded: reading.problem.guarded.len(),
            products: reading.problem.products.len(),
            calls: reading.calls.len(),
            depth: reading.depth,
            atoms: reader.atoms.len(),
            atoms_met: reader.atoms_met.len(),
            keyed: reader.keyed.len(),
            unkeyed: reader.unkeyed.len(),
            read: reader.read.len(),
            products_read: reader.products.len(),
            made: reader.made.len(),
            fractions: reader.fractions.len(),
            positive: reader.positive.len(),
            depth_facts: reader.depth_facts.len(),
            hypotheses: self.hypotheses,
            shapes,
            atom_shapes,
            keys: reader.keys.mark(),
        }
    }

    /// Takes back what was read since a mark. O(what was read since).
    pub fn back(&mut self, mark: HeldMark) {
        let reader = &mut self.reader;
        let reading = &mut reader.reading;
        let problem = &mut reading.problem;
        problem.unknowns = mark.unknowns;
        problem.rational.truncate(mark.unknowns as usize);
        problem.facts.truncate(mark.facts);
        problem.strict.truncate(mark.facts);
        problem.differences.truncate(mark.differences);
        problem.guarded.truncate(mark.guarded);
        problem.products.truncate(mark.products);
        reading.unknowns.truncate(mark.unknowns as usize);
        reading.facts.truncate(mark.facts);
        reading.differences.truncate(mark.differences);
        reading.guarded.truncate(mark.guarded);
        reading.calls.truncate(mark.calls);
        reading.depth = mark.depth;
        reader.atoms.truncate(mark.atoms);
        reader.atoms_met.truncate(mark.atoms_met);
        reader.keyed.truncate(mark.keyed);
        reader.unkeyed.truncate(mark.unkeyed);
        reader.read.truncate(mark.read);
        reader.products.truncate(mark.products_read);
        reader.made.truncate(mark.made);
        reader.fractions.truncate(mark.fractions);
        reader.positive.truncate(mark.positive);
        reader.depth_facts.truncate(mark.depth_facts);
        reader.depth_sources.truncate(mark.depth_facts);
        luminus_structures::Part::back(&mut reader.shapes, mark.shapes);
        luminus_structures::Part::back(&mut reader.atom_shapes, mark.atom_shapes);
        reader.keys.back(mark.keys);
        self.hypotheses = mark.hypotheses;
    }
}

impl<'s> Converting<'_, 's> {
    /// Reads a hole: the types of its hypotheses, in order, then its goal,
    /// negated. None where the goal is no goal form, or meets an unknown.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_hole(
        &mut self,
        hypotheses: &[Value],
        goal: Value,
    ) -> Result<Option<Reading>, Wrong> {
        let mut held = HeldReading::new();
        for hypothesis in hypotheses {
            self.read_held_hypothesis(&mut held, *hypothesis)?;
        }
        let opened = self.held_goal(goal)?;
        Ok(match self.read_held_goal(&mut held, &opened)? {
            true => Some(held.reader.reading()),
            false => None,
        })
    }

    /// Reads one more hypothesis into a reading kept open, at the next
    /// place: what it states, or nothing where it meets an unknown.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_held_hypothesis(
        &mut self,
        held: &mut HeldReading,
        hypothesis: Value,
    ) -> Result<(), Wrong> {
        let reader = &mut held.reader;
        reader.source = Source::Hypothesis(held.hypotheses);
        held.hypotheses += 1;
        if let Ok(said) = self.proposition(reader, hypothesis)? {
            reader.say(said);
        }
        // A fact over parameters that bounds a `depth` states nothing
        // alone: the walk of a `depth` asks it at each part.
        match self.bounds_depth_over(hypothesis) {
            Ok(true) => {
                reader.depth_facts.push(hypothesis);
                reader.depth_sources.push(reader.source);
            }
            Ok(false) | Err(luminus_rules_block_in_work::run::Refusal::Stuck(_)) => {}
            Err(
                luminus_rules_block_in_work::run::Refusal::Wrong(wrong)
                | luminus_rules_block_in_work::run::Refusal::Differs(wrong, _),
            ) => return Err(wrong),
        }
        Ok(())
    }

    /// A goal opened: the binders of each function type it is, each a new
    /// variable, and the goal under them. A goal read twice into one
    /// reading is opened once, so the second reading meets the values of
    /// the first and reads nothing new of them (`Reader::read`).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn held_goal(&mut self, goal: Value) -> Result<HeldGoal, Wrong> {
        let mut binders = Vec::new();
        let mut result = goal;
        while let Some(Opened {
            binders: more,
            result: under,
        }) = self.goal_function(result)?
        {
            binders.extend(more);
            result = under;
        }
        Ok(HeldGoal { binders, result })
    }

    /// Reads the numbers of an opened goal into a reading kept open and
    /// states nothing of it: what it reads stays, so a goal asked after
    /// reads only its statement. False where it meets an unknown.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_held_terms(
        &mut self,
        held: &mut HeldReading,
        goal: &HeldGoal,
    ) -> Result<bool, Wrong> {
        let reader = &mut held.reader;
        let source = std::mem::replace(&mut reader.source, Source::Goal);
        let mut read = true;
        for binder in &goal.binders {
            if self.proposition(reader, *binder)?.is_err() {
                read = false;
                break;
            }
        }
        if read {
            reader.goal = true;
            read = self.proposition(reader, goal.result)?.is_ok();
            reader.goal = false;
        }
        reader.source = source;
        Ok(read)
    }

    /// States an opened goal into a reading kept open: the binders of its
    /// function types as hypotheses read after every other, and its
    /// result negated. False where the goal is no goal form, or meets an
    /// unknown; what it stated is then taken back by whoever marked the
    /// reading before (`HeldReading::back`).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_held_goal(
        &mut self,
        held: &mut HeldReading,
        goal: &HeldGoal,
    ) -> Result<bool, Wrong> {
        let reader = &mut held.reader;
        reader.source = Source::Goal;
        for binder in &goal.binders {
            match self.proposition(reader, *binder)? {
                Ok(said) => reader.say(said),
                Err(Unread) => return Ok(false),
            }
        }
        reader.goal = true;
        let said = match self.proposition(reader, goal.result)? {
            Ok(said) => facts_of(said),
            Err(Unread) => {
                reader.goal = false;
                return Ok(false);
            }
        };
        reader.goal = false;
        match said {
            Said::Facts(forms) => match forms.as_slice() {
                [form] => {
                    let negated = reader.negated(form, false);
                    reader.say(negated);
                }
                [one, other] if *other == one.negated() => {
                    reader.say(Said::Difference(one.clone()))
                }
                // A guarded fact names the integer sort alone.
                _ if forms
                    .iter()
                    .any(|form| reader.reading.problem.of_rationals(form)) =>
                {
                    return Ok(false);
                }
                _ => reader.say(Said::Guarded(Guarded {
                    guards: forms,
                    terms: vec![Form::constant(Integer::from(-1))],
                })),
            },
            Said::Strict(forms) => match forms.as_slice() {
                [form] => {
                    let negated = reader.negated(form, true);
                    reader.say(negated);
                }
                _ => return Ok(false),
            },
            // Each reading of one proposition is negated.
            Said::Same(each) => {
                let mut read = false;
                for said in each {
                    let negated = match said {
                        Said::Facts(forms) if forms.len() == 1 => reader.negated(&forms[0], false),
                        Said::Strict(forms) if forms.len() == 1 => reader.negated(&forms[0], true),
                        Said::Facts(_)
                        | Said::Strict(_)
                        | Said::Difference(_)
                        | Said::Guarded(_)
                        | Said::Empty
                        | Said::Holds
                        | Said::All(_)
                        | Said::Same(_)
                        | Said::Nothing => continue,
                    };
                    reader.say(negated);
                    read = true;
                }
                if !read {
                    return Ok(false);
                }
            }
            Said::Empty => {}
            Said::Difference(_) | Said::Guarded(_) | Said::All(_) | Said::Holds | Said::Nothing => {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// A value of a number type as a form, read into a reading kept
    /// open and stated nowhere, at the sort its type is read at as an
    /// equation of the type reads it (a fraction type only where its one
    /// spelling is). None where the type is no number type the reading
    /// reads, or the value meets an unknown.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_held_number(
        &mut self,
        held: &mut HeldReading,
        of: Value,
        value: Value,
    ) -> Result<Option<Form>, Wrong> {
        let reader = &mut held.reader;
        let of = self.weak_head(of)?;
        if self.machine.flexible(of).is_some() {
            return Ok(None);
        }
        let read = self.weak_head(of)?.as_it_stands();
        let sort = match self.known_head_of(read) {
            Some(Known::Natural) => Sort::Natural,
            Some(Known::Integer { .. }) => Sort::Integer,
            _ => match self.fraction_sort(reader, of)? {
                Some(sort) if reader.fractions[sort as usize].one_spelling => Sort::Fraction(sort),
                _ => return Ok(None),
            },
        };
        let source = std::mem::replace(&mut reader.source, Source::Goal);
        let read = self.read_number(reader, value, sort);
        reader.source = source;
        Ok(match read? {
            Ok(polynomial) => Some(reader.form(polynomial)),
            Err(Unread) => None,
        })
    }
}
