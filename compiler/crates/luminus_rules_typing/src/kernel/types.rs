//! What every rule asks of a type: whether a type found fits the type
//! expected, whether a type is a sort, the record a type is and the
//! telescope of its binders, the fields of a record, the type of a
//! mention, and the class of a term a writer wrote where the rules infer.
//!
//! A sort holds the level it stands at (`level.rs`): a type found fits
//! the type expected at levels as low or lower (`fits`,
//! `has_type_or_waits`).
//!
//! A record is a tuple type, or a `type` of one constructor applied to
//! its parameters: `record` gives the telescope of its fields.
//!
//! A telescope is the binders of a function type taken one at a time: the
//! type of the next binder, under the values given for those before it,
//! then the result. Every rule that meets a function type goes through it.
//!
//! Time: O(1) for each question beside the conversion it asks; O(the
//! fields) for the fields of a record.

use crate::kernel::layer::Typing;
use crate::kernel::steps::waiting::Compared;
use crate::kernel::steps::waiting::Fitted;
use crate::kernel::typed::Expected;
use crate::value::Value;
use luminus_rules_block_in_work::run::Rule;
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_conversion::class::Held;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::level::Found;
use luminus_rules_conversion::rules_only::KindsForRules;
use luminus_rules_conversion::rules_only::KnownForRules;
use luminus_rules_conversion::rules_only::LevelForRules;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::rules_only::UndecidedForRules;
use luminus_rules_conversion::telescope::Record;
use luminus_rules_conversion::telescope::Telescope;
use luminus_rules_conversion::undecided::Conversion;
use luminus_rules_use_count::layer::{HoldsCountKept, HoldsCounting, ReadsCountKept};
use luminus_rules_use_count::log::Obligation;
use luminus_rules_use_count::records::Told;
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_terms::ConstructorNumber;
use luminus_terms::Unknown;
use luminus_terms::{Declaration, Form, Inferable, Kind, Read, Site, Target, Term};

/// The fields of a record type, for whoever reads their names.
#[derive(Debug)]
pub struct Fields {
    pub count: usize,
    /// The binders of the tuple type, or of the constructor with the
    /// parameters of the type given, which come before its fields; none
    /// for a constructor with no binder.
    pub telescope: Option<Telescope>,
    /// Whether the type is a tuple type, and not a `type`.
    pub of_tuple: bool,
    /// The constructor among those of its `type`; the only one for a
    /// tuple type.
    pub constructor: ConstructorNumber,
}

/// A refusal of a rule, as the error of whoever drives it.
fn refusal<E: From<Refusal>>(wrong: Wrong) -> E {
    Refusal::Wrong(wrong).into()
}

impl<'s> Typing<'_, 's> {
    /// The fields of the constructor of that number of a type: a field of
    /// a variant in a cell is a field of the constructor its address
    /// names (`language/memory.md`, A variant in a cell). A record has
    /// its one, 0. None where the type has no constructor of that number.
    /// O(1) beside `record`.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, and the bound.
    pub(crate) fn record_at_constructor(
        &mut self,
        type_: Value,
        constructor: ConstructorNumber,
    ) -> Rule<Option<Record>> {
        Ok(self
            .converting()
            .record_told(type_, Told::Constructor(constructor))?
            .map(|(record, _)| record))
    }

    /// The fields of a type that must be a record.
    pub(crate) fn record_or_refuse(&mut self, type_: Value) -> Rule<Record> {
        // `record` passes the wait up, so none is no record.
        self.converting()
            .record(type_)?
            .ok_or_else(|| Wrong::NotARecord.into())
    }

    /// A telescope over the binders of another, with a frame of its own,
    /// given what the other was given.
    ///
    /// # Errors
    ///
    /// `Malformed` where a value the other was given is gone.
    pub fn telescope_anew(&mut self, other: &Telescope) -> Result<Telescope, Wrong> {
        self.telescope_from(other, other.given)
    }

    /// A telescope over the binders of another, with a frame of its own,
    /// given the first `given` values the other was given. A frame is
    /// given each value once, so a value read in an environment of it is
    /// the one value of its term there (`Nodes::suspended`): a walk over
    /// the binders of a telescope walks a telescope of its own, and none
    /// is copied.
    pub(crate) fn telescope_from(
        &mut self,
        other: &Telescope,
        given: u32,
    ) -> Result<Telescope, Wrong> {
        let mut again = Telescope {
            frame: self
                .machine
                .values()
                .frame(other.outside, other.count as usize),
            given: 0,
            ..*other
        };
        for at in 0..given.min(other.given) {
            let value = self
                .machine
                .region()
                .frame_value(other.frame, at)
                .ok_or(Wrong::malformed())?;
            self.converting().give(&mut again, value)?;
        }
        Ok(again)
    }

    /// The type of the next binder, under the values given so far, as
    /// the type its argument is asked at.
    ///
    /// # Errors
    ///
    /// `ArgumentCount` where every binder has a value.
    pub fn parameter_expected(&mut self, telescope: &Telescope) -> Result<Expected, Wrong> {
        let parameter = self.converting().parameter(telescope)?;
        Ok(self.expected(parameter))
    }

    /// Whether a type found fits the type expected: it is that type at
    /// levels as low or lower, a function type by its result
    /// (`language/theory.md`, Universes). A question whose asker takes its
    /// answer at once: where the comparison is blocked, the answer holds
    /// it, and its asker goes on from the pairs (`Fitted::answered`). A
    /// rule compares by `fit_or_waits` and answers its driver that it
    /// waits.
    ///
    /// # Errors
    ///
    /// `Mismatch`, `Level` where the levels refuse.
    pub fn fits(&mut self, found: Value, expected: Value) -> Rule<Fitted<()>> {
        let waiting = match self.fit_or_waits(found, expected)? {
            Compared::Holds => Vec::new(),
            Compared::Waits(blocked, comparison) => vec![(blocked, comparison)],
        };
        Ok(Fitted::new((), waiting, false))
    }

    /// Whether a type found fits the type expected, as `fits`, where the
    /// comparison is not blocked; where it is, the pairs and the two
    /// types, for whoever goes on from them (`fitted_after`).
    pub(crate) fn fit_or_waits(&mut self, found: Value, expected: Value) -> Rule<Compared> {
        let levels = self.conversion.levels_mark();
        let comparison = self.converting().comparison_to_fit(found, expected);
        match self.converting().conversion_fit(found, expected)? {
            Conversion::Blocked(blocked) => Ok(Compared::Waits(blocked, comparison)),
            answer @ (Conversion::Equal | Conversion::Apart(_)) => {
                let refused = self.conversion.levels_refused_since(levels);
                self.converting()
                    .fitted_after(comparison, answer, refused)?;
                Ok(Compared::Holds)
            }
        }
    }

    /// The rule of a type: the type of what stands as a type is a sort.
    /// The answer is the level the sort stands at.
    ///
    /// # Errors
    ///
    /// `NotAType`, and the unknown the type waits on.
    pub(crate) fn is_sort(&mut self, type_: Value) -> Rule<Found> {
        match self.converting().settled_head(type_)?.sort_parts() {
            Some((_, level)) => Ok(level),
            None => Err(Wrong::NotAType.into()),
        }
    }

    /// The rule of `constant e` written where a value is, as no head of
    /// the type of a binder or of a result: it computes `e`, which is no
    /// type (`language/values.md`, Constants and keys, Grammar). Owed of
    /// the type of `e`, which a later part of the statement may fix: it
    /// is judged where that type is known (`Obligation::Computed`), and
    /// the term written is the same either way.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn computes_no_type(&mut self, type_: Value) -> Result<(), Wrong> {
        self.counting()
            .oblige(luminus_rules_use_count::log::Obligation::Computed { type_ })
    }

    /// What a sequence that opened a proof with a field of data owes,
    /// once its type is known: the type is a proposition (rule 4 of
    /// Rules).
    ///
    /// # Errors
    ///
    /// `DataOutOfProof`, and the unknown the type waits on.
    pub(crate) fn gives_a_proof(&mut self, type_: Value) -> Rule<()> {
        if self.converting().is_proposition(type_)? {
            Ok(())
        } else {
            Err(Wrong::Fault(luminus_rules_block_in_work::run::FaultKind::DataOutOfProof).into())
        }
    }

    /// The field of that number of a value of a record, as a value: the
    /// field itself where the value is written with its fields, and the
    /// field that waits on it otherwise. Nothing is counted: whoever
    /// looks for a hypothesis among the fields of what is in scope reads
    /// them so.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub fn field_of(&mut self, value: Value, field: u32) -> Result<Value, Wrong> {
        Ok(self.machine.project(self.writer, value, field)?)
    }

    /// The fields of a type, where it is a record.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a type no typed term has.
    pub fn fields(&mut self, type_: Value) -> Rule<Option<Fields>> {
        Ok(self.converting().record(type_)?.map(|record| Fields {
            count: record.fields() as usize,
            telescope: record.telescope,
            of_tuple: record.constructor.is_none(),
            constructor: ConstructorNumber::ONLY,
        }))
    }

    /// The fields of a value of a type by its constructor
    /// (`record_by_constructor`): what a path through a field reads, where a
    /// record is a value of one constructor, a value of several is the one
    /// a branch knows, and a `type` with an index is the one its indices
    /// leave.
    ///
    /// # Errors
    ///
    /// The unknown the type or an index waits on, and the bound.
    pub fn fields_by_constructor(
        &mut self,
        type_: Value,
        value: Option<Value>,
    ) -> Result<Option<Fields>, Refusal> {
        Ok(self
            .converting()
            .record_by_constructor(type_, value)?
            .map(|(record, constructor)| Fields {
                count: record.fields() as usize,
                telescope: record.telescope,
                of_tuple: record.constructor.is_none(),
                constructor,
            }))
    }

    /// The fields of the constructor of that number of a type, as
    /// `fields_by_constructor` gives them: a variant in a cell started at
    /// a constructor its shell keeps (`language/memory.md`, A variant in
    /// a cell). None where the type has no such constructor.
    ///
    /// # Errors
    ///
    /// The unknown the type waits on, and the bound.
    pub fn fields_at_constructor(
        &mut self,
        type_: Value,
        constructor: ConstructorNumber,
    ) -> Result<Option<Fields>, Refusal> {
        Ok(self
            .record_at_constructor(type_, constructor)?
            .map(|record| Fields {
                count: record.fields() as usize,
                telescope: record.telescope,
                of_tuple: record.constructor.is_none(),
                constructor,
            }))
    }

    /// Why the driver of a finished term finds no type for a term of this
    /// form, but checks it against one: a function and a tuple, whose
    /// binders and fields a type gives. A block read from bytes may hold
    /// one where a term that infers stands (`luminus_terms`,
    /// `inferable.rs`). O(1).
    pub(crate) fn checked_only(form: &Form<'_, Unknown>) -> Option<Wrong> {
        match form {
            Form::Function { .. } => Some(Wrong::FunctionUnexpected),
            Form::Tuple { .. } => Some(Wrong::TupleUnexpected),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => None,
        }
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait TypesForRules<'s> {
    /// Whether a value of a type found stands where a type is expected.
    /// Where a marked sort is expected of a type, the type belongs to it
    /// by its class, which is no conversion (`language/theory.md`, rule 2
    /// of Rules): `value` answers the type. Any other pair is compared as
    /// `fits` compares it. Where the comparison is blocked, the answer is
    /// the pairs and the two types, which a rule that is a value hands to
    /// its driver (`Waiting`) with nothing done that it must undo.
    ///
    /// # Errors
    ///
    /// `Mismatch`, `Level` where the levels refuse, and what `value`
    /// refuses.
    fn has_type_or_waits<E: From<Refusal>>(
        &mut self,
        found: Value,
        expected: Value,
        value: impl FnOnce(&mut Self) -> Result<Value, E>,
    ) -> Result<Compared, E>;

    /// The type of a mention of a member at a site of the block in work.
    ///
    /// # Errors
    ///
    /// `Undeclared` where the member has no type yet.
    fn mention_type(&mut self, target: Target, site: Option<Site>) -> Rule<Value>;

    /// A term written where the rules infer, of that class (`luminus_terms`,
    /// `inferable.rs`), for a writer that has no type at hand to bind one
    /// that only checks with. O(the statements of the sequences down its
    /// results).
    ///
    /// # Errors
    ///
    /// Where it only checks, as `infer` refuses it: `FunctionUnexpected`
    /// and `TupleUnexpected` for a function and a tuple at its top, and
    /// `SequenceUnexpected` for a sequence that takes a value apart.
    fn inferring_term(&self, term: Term) -> Result<Inferable, Wrong>;
}

impl<'s> TypesForRules<'s> for Typing<'_, 's> {
    // tidy(as_it_stands): a sort found at a sort expected is read by its levels; any other pair, an
    // unknown among them, goes to the comparison, which waits on it (`fit_or_waits`)
    fn has_type_or_waits<E: From<Refusal>>(
        &mut self,
        found: Value,
        expected: Value,
        value: impl FnOnce(&mut Self) -> Result<Value, E>,
    ) -> Result<Compared, E> {
        let sorts = (
            self.converting().weak_head(found).map_err(refusal)?,
            self.converting().weak_head(expected).map_err(refusal)?,
        );
        let (Some((_, found_level)), Some((sort, expected_level))) = (
            sorts.0.as_it_stands().sort_parts(),
            sorts.1.as_it_stands().sort_parts(),
        ) else {
            return Ok(self.fit_or_waits(found, expected)?);
        };
        if !self
            .converting()
            .levels_at_most(found_level, 0, expected_level)
            .map_err(refusal)?
        {
            return Err(refusal(Wrong::Level));
        }
        if let Some(sort) = sort {
            let type_ = value(self)?;
            self.counting()
                .oblige(Obligation::Belongs { type_, sort })
                .map_err(refusal)?;
        }
        Ok(Compared::Holds)
    }

    fn mention_type(&mut self, target: Target, site: Option<Site>) -> Rule<Value> {
        let root = self.machine.root();
        let mention = self.machine.mention_of(self.writer, root, target, site)?;
        let global = mention.global();
        let type_ = self.machine.declared_type(self.writer, mention)?;
        if !self.count_kept().position_here().erased()
            && let Some(closure) = self.converting().settled_head(type_)?.function_type()
        {
            let node = self.machine.region()[closure];
            // A declared type is closed before it is mentioned, so its
            // kind waits on no unknown.
            match self.converting().kind_read(node) {
                Ok(Kind::Erased) => self.count_kept_mut().erased_mention(),
                Ok(_) | Err(Refusal::Stuck(_)) => {}
                Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong.into()),
            }
        }
        // A declared value whose name holds it erased is mentioned where
        // nothing runs.
        if !self.count_kept().position_here().erased()
            && let Some((_, Some(mark), _, _, _, _)) = self
                .machine
                .declaration(self.writer, global)
                .and_then(Declaration::external)
            && matches!(
                self.converting().held(Some(mark), type_, Held::Linear),
                Ok(Held::Ghost) | Err(Refusal::Stuck(_))
            )
        {
            self.count_kept_mut().erased_mention();
        }
        // The static cell stands only as the whole value of a definition
        // at the top level, called or not.
        if self.converting().known_name(global) == Some(luminus_terms::Known::StaticCell) {
            self.count_kept_mut().static_mentioned();
        }
        match self.mention_runs(global) {
            Ok(()) | Err(Refusal::Stuck(_)) => {}
            Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => return Err(wrong.into()),
        }
        self.mention_in_cycle(global);
        Ok(type_)
    }

    // tidy(decides inferable): the class of a term a writer wrote where the rules infer, refused as
    // `infer` refuses it where no type is at hand to bind it with
    fn inferring_term(&self, term: Term) -> Result<Inferable, Wrong> {
        self.writer.inferable(term).map_err(|term| {
            Self::checked_only(&self.writer.form(term)).unwrap_or(Wrong::SequenceUnexpected)
        })
    }
}
