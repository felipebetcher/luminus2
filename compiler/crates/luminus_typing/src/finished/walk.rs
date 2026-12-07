//! The driver of a finished term: `infer` and `check`, which walk a term
//! the rules wrote and hand each part to the rule of its form.
//!
//! A function is checked against a function type and never inferred, since
//! the type of its body is a value and no term: a function stands where a
//! function type is expected, which is where the language lets one be
//! written. A tuple is checked against a tuple type the same way, since a
//! later field's type may mention an earlier field. Where either must have
//! its type found, a statement of a sequence binds it with its type.
//!
//! Time: one visit for each term and environment in an erased position,
//! through the memo of types, a closed term counting once whatever its
//! environment (Rocq keys its typing cache the same way,
//! `kernel/hConstr.ml`), and one visit for each place a term stands in a
//! counted position, since its uses are counted there; plus the
//! conversions the rules ask. Space: one entry for each visit.
//!
//! tidy(scope names_every_part): the driver of a finished term
//!
//! tidy(tests_variant Form): the driver of a finished term, which reads a form by a pattern that
//! names every part (`the_driver_names_every_part_of_a_form`)

use crate::cells::cut_and_mend::{
    Alone, CutPart, CutThroughPart, MendPart, MendThroughPart, Through,
};
use crate::cells::lists_and_arrays::SizedPart;
use crate::cells::views::{ViewPart, ViewedPart};
use crate::evaluate::Arm;
use crate::forms::binders::BinderPart;
use crate::forms::binders::DefaultPart;
use crate::forms::binders::{BindersStep, Closing, FunctionStep};
use crate::forms::call::CallStep;
use crate::forms::equality::ApPart;
use crate::forms::equality::CastPart;
use crate::forms::matching::{
    BranchPart, Hypothesis, MatchEnds, Motive, Offer, RestStep, SplitKind, SplitStep,
};
use crate::kernel::asked::Asked;
use crate::kernel::layer::Typing;
use crate::kernel::scope::Opened;
use crate::kernel::scope::Sequence;
use crate::kernel::steps::in_attempt::InAttempt;
use crate::kernel::steps::parts::{PartStep, Parts};
use crate::kernel::steps::waiting::GoesOn;
use crate::kernel::steps::waiting::Next;
use crate::kernel::steps::waiting::Waiting;
use crate::kernel::termination::bodies::{AwaitedBody, AwaitedSignature};
use crate::kernel::typed::TypedForRules;
use crate::kernel::typed::TypedPartsForRules;
use crate::kernel::typed::{Expected, Typed};
use crate::value::{Environment, Value};
use luminus_conversion::layer::HoldsConverting;
use luminus_conversion::level::Found;
use luminus_conversion::numbers::Numeric;
use luminus_conversion::rules_only::KnownForRules;
use luminus_conversion::rules_only::MemosForRules;
use luminus_conversion::rules_only::ReadingsForRules;
use luminus_conversion::rules_only::RefiningForRules;
use luminus_count::layer::{HoldsCountKept, HoldsCounting, ReadsCountKept};
use luminus_count::rules_only::LogForRules;
use luminus_count::rules_only::LogReadsForRules;
use luminus_terms::ConstructorNumber;
use luminus_terms::{
    Binder, Class, Default, Form, Inferable, Known, Primitive, Read, SequenceStatement,
    StatementCursor, Term,
};
use luminus_work::layer::HoldsWork;
use luminus_work::layer::Nesting;
use luminus_work::run::Rule;
use luminus_work::run::{Refusal, Wrong};

/// How the term of the type of a literal is written.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Written {
    Mention,
    Applied,
    Other,
}

/// A statement of a sequence of a finished term, with nothing borrowed.
enum Statement {
    Bind {
        type_: Term,
        mark: Option<Class>,
        constant: bool,
        value: Term,
    },
    Open {
        value: luminus_terms::Inferable,
        count: usize,
    },
    /// A case whose rest is the rest of the sequence, read again from
    /// its place (`case_read`): the constructor of its rest and how many
    /// names that binds.
    Case {
        constructor: ConstructorNumber,
        count: usize,
    },
    Join {
        type_: Term,
        value: Term,
        order: Option<Vec<u32>>,
    },
    /// A join point whose body is the rest of the sequence: its value is
    /// the entry.
    Label { type_: Term, entry: Term },
}

/// A case of a finished term, read with nothing borrowed
/// (`Check::case_read`).
struct CaseRead {
    scrutinee: luminus_terms::Inferable,
    motive: Term,
    own: Vec<ConstructorNumber>,
    default: bool,
    respects: bool,
}

impl<'s> Typing<'_, 's> {
    /// The type of a term whose type the rules find (`luminus_terms`,
    /// `inferable.rs`), of the block in work, in an environment whose
    /// values are variables. The part carries the record of its walk,
    /// which the rule that takes it places (`Check::part`), and is of the
    /// term's class.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    pub(super) fn infer(
        &mut self,
        term: Inferable,
        environment: Environment,
    ) -> Rule<Typed<Inferable>> {
        Ok(self
            .infer_written(term.term(), environment)?
            .with_class(term))
    }

    /// The type of a term written already, of either class, as the
    /// driver of a finished term reads it where the rules find a type: a
    /// type, which a rule then asks to be one, or a part a rule reads by
    /// its form. A function and a tuple at its top are refused there
    /// (`checked_only`), and a sequence that takes a value apart where
    /// its statement asks the type of its sequence. The part carries the
    /// record of its walk, as `infer` gives it.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    pub fn infer_written(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        Self::part(self, |check| check.walk_inferred(term, environment, None))
    }

    /// `infer` of the declared type `signature` awaits, a function type
    /// as written: its rule is given the signature
    /// (`bodies.rs`, `AwaitedSignature`). A type of another form is
    /// no signature, and is walked as `infer` walks it.
    ///
    /// # Errors
    ///
    /// As `infer`.
    pub(super) fn infer_signature(
        &mut self,
        term: Term,
        environment: Environment,
        signature: AwaitedSignature,
    ) -> Rule<Typed> {
        let signature = match self.writer.form(term) {
            Form::FunctionType { .. } => Some(signature),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => None,
        };
        Self::part(self, |check| {
            check.walk_inferred(term, environment, signature)
        })
    }

    fn walk_inferred(
        &mut self,
        term: Term,
        environment: Environment,
        signature: Option<AwaitedSignature>,
    ) -> Rule<Typed> {
        let closed = self.writer.is_closed(term);
        let key = (
            term,
            if closed {
                Environment::EMPTY
            } else {
                environment
            },
        );
        // A term that is counted is walked where it stands: the type
        // found for it elsewhere says nothing of its uses here. Nor where
        // a mention of a local it names would be a capture of a lambda
        // around, which is logged erased or not (`language/syntax.md`,
        // What no lambda captures).
        // A signature's rule is walked, since it binds the parameters.
        if signature.is_none()
            && self.count_kept().position_here().erased()
            && (closed || !self.count_kept().may_capture_here())
            && self.work.limits().tuning.shortcuts.types
            && let Some(kept) = self.converting().type_kept(key)
        {
            // Only a part that holds nothing is kept (below).
            let type_ = self.machine.values().answer(kept);
            return Ok(self.found(term, environment, type_, None));
        }
        let start = self.converting().reading_starts();
        let logged = self.count_kept().logged_so_far();
        let typed = match signature {
            Some(signature) => self.nested(|check| {
                check
                    .infer_function_type_levels(term, environment, None, Some(signature))
                    .map(|(typed, _)| typed)
            })?,
            None => self.nested(|check| check.infer_form(term, environment))?,
        };
        // A part that holds what may not end says so where it is taken,
        // which a type found elsewhere would not; and a walk that logged
        // something, a capture of a lambda inside it or the tokens of a
        // tracked function's body, logs it again wherever it stands.
        if typed.holding().is_none() && self.count_kept().logged_so_far() == logged {
            let reads = self.converting().reads_since(start);
            self.conversion.keep_type(key, typed.type_(), reads);
        }
        Ok(typed)
    }

    /// A term the driver read, of the type a rule found for it, and what
    /// it holds that may not end.
    fn found(
        &mut self,
        term: Term,
        environment: Environment,
        type_: Value,
        holding: Option<Box<crate::kernel::termination::holds::Holding>>,
    ) -> Typed {
        self.typed(Self::read_node(term, environment), type_, holding, |_| term)
    }

    fn infer_form(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let node = Self::read_node(term, environment);
        let form = self.writer.form(term);
        if let Some(wrong) = Self::checked_only(&form) {
            return Err(wrong.into());
        }
        match form {
            Form::Projection { .. } => self.infer_projection(term, environment),
            Form::Primitive { primitive, .. } => match primitive {
                Primitive::FieldAddress { .. } => self.infer_field(term, environment),
                Primitive::Cut { .. } | Primitive::CutThrough { .. } => {
                    self.infer_cut(term, environment)
                }
                Primitive::Mend { .. } | Primitive::MendThrough { .. } => {
                    self.infer_mend(term, environment)
                }
                Primitive::Array { .. } | Primitive::RepeatedArray { .. } => {
                    self.infer_array(term, environment)
                }
                Primitive::Sized { .. } => self.infer_sized(term, environment),
                Primitive::View { .. } => self.infer_view(term, environment),
                Primitive::Viewed { .. } => self.infer_viewed(term, environment),
                Primitive::Tag { .. } => self.infer_tag(term, environment),
            },
            Form::Cast { .. } => self.infer_cast(term, environment),
            Form::Ap { .. } => self.infer_ap(term, environment),
            Form::Decided { .. } => self.infer_decided(term, environment),
            Form::Variable(index) => self.infer_variable(term, index, environment),
            Form::Mention(target, _) => self.mention(node, target),
            Form::Sort(class, site) => self.sort(node, class, site.is_none()),
            // A finished term holds no unknown; one of the block in work
            // has the type whoever runs the rules gave it.
            // Where it stands is the builder's, which answers its type.
            Form::Unknown { unknown, under: _ } => {
                let type_ = self.entries.type_of(unknown).ok_or(Wrong::malformed())?;
                Ok(self.found(term, environment, type_, None))
            }
            // Refused above (`checked_only`).
            Form::Function { .. } | Form::Tuple { .. } => Err(Wrong::malformed().into()),
            Form::TupleType { .. } => self.infer_tuple_type(term, environment),
            Form::Number { .. } | Form::List { .. } | Form::Offset { .. } => {
                self.infer_literal(term, environment)
            }
            Form::Match(..) => self.infer_case(term, environment),
            Form::Sequence { .. } => self.infer_sequence(term, environment),
            Form::FunctionType { .. } => self.infer_function_type(term, environment, None),
            Form::Application { .. } => self.infer_application(term, environment),
        }
    }

    /// The type of a number or of a list of a finished term: the type it
    /// states, which its rule checks it against. Evaluation reads the
    /// type as it is written, so the term of the type of a `Natural`
    /// is the mention of the `type`, and that of a list the `type`
    /// applied.
    #[inline(never)]
    fn infer_literal(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let (stated, number, items) = match self.writer.form(term) {
            Form::Number {
                type_,
                negative,
                magnitude,
            } => (type_, Some((negative, magnitude.to_vec())), Vec::new()),
            // More than a value by a closed number above zero: both are of
            // the `Natural`, and the number is written with no zero word
            // at its high end.
            Form::Offset { type_, by, rest } => {
                if by.last().is_none_or(|high| *high == 0) {
                    return Err(Wrong::malformed().into());
                }
                (type_, Some((false, Vec::new())), vec![rest])
            }
            Form::List { type_, items } => (type_, None, items.iter().collect()),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Unknown { .. } => return Err(Wrong::malformed().into()),
        };
        self.count_kept_mut().enter_type();
        let sort = self
            .infer_written(stated, environment)
            .map(|typed| typed.type_());
        self.count_kept_mut().leave();
        self.is_sort(sort?)?;
        let type_ = self.working().evaluate(stated, environment)?;
        let root = self.machine.root();
        let known = |check: &mut Self, term: Term| match check.writer.form(term) {
            Form::Mention(target, _) => {
                let global = check.machine.resolve(check.writer, root, target);
                check.converting().known_name(global)
            }
            Form::Variable(_)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => None,
        };
        let function = match self.writer.form(stated) {
            Form::Application { function, .. } => Some(function),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => None,
        };
        let written = if known(self, stated) == Some(Known::Natural) {
            Written::Mention
        } else if function.is_some_and(|function| known(self, function.term()) == Some(Known::List))
        {
            Written::Applied
        } else {
            Written::Other
        };
        match number {
            Some((negative, magnitude)) => {
                let natural = self.converting().numeric(type_)? == Numeric::Natural;
                if natural && written != Written::Mention {
                    return Err(Wrong::malformed().into());
                }
                if let [rest] = items[..] {
                    if !natural {
                        return Err(Wrong::malformed().into());
                    }
                    self.number_fits(type_, negative, &magnitude)?;
                    // The number holds what its rest holds, read at the
                    // whole number: the `.Successor`s it stands for write
                    // no fields to place it under, and a place nearer the
                    // root only refuses more.
                    let mut rest = self.check_term(rest, environment, type_)?;
                    let holding = rest.holding_taken();
                    return Ok(self.found(term, environment, type_, holding));
                }
                let expected = self.expected(type_);
                self.number(
                    Self::read_node(term, environment),
                    expected,
                    negative,
                    &magnitude,
                )
            }
            None => {
                if written != Written::Applied {
                    return Err(Wrong::malformed().into());
                }
                let expected = self.expected(type_);
                let step = self.list(Self::read_node(term, environment), expected, items.len())?;
                self.parts_driven(step, |check, position, expected| {
                    check.part_of(items[position], environment, expected)
                })
            }
        }
    }

    /// The type of an array of a finished term: the type it states,
    /// whose cells are the type it states of them.
    #[inline(never)]
    fn infer_array(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let (type_, cells, items): (Term, Term, Result<Vec<Term>, Term>) =
            match self.writer.form(term) {
                Form::Primitive {
                    type_,
                    primitive: Primitive::Array { cells_type, items },
                } => (type_, cells_type, Ok(items.iter().collect())),
                Form::Primitive {
                    type_,
                    primitive: Primitive::RepeatedArray { cells_type, item },
                } => (type_, cells_type, Err(item)),
                Form::Variable(_)
                | Form::Mention(..)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
                | Form::Match(..)
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Projection { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                | Form::Unknown { .. } => return Err(Wrong::malformed().into()),
            };
        let mut stated = [type_, cells].map(|_| Value::sort(None));
        self.count_kept_mut().enter_type();
        let walked = (|| {
            for (place, written) in [type_, cells].into_iter().enumerate() {
                let sort = self.infer_written(written, environment)?.type_();
                self.is_sort(sort)?;
                stated[place] = self.working().evaluate(written, environment)?;
            }
            Ok::<_, Refusal>(())
        })();
        self.count_kept_mut().leave();
        walked?;
        let expected = self.expected(stated[0]);
        let node = Self::read_node(term, environment);
        match items {
            Ok(items) => {
                let step = self.array(node, expected, stated[1], items.len())?;
                self.parts_driven(step, |check, position, expected| {
                    check.part_of(items[position], environment, expected)
                })
            }
            Err(item) => {
                let step = self.repeated_array(node, expected, stated[1])?;
                self.parts_driven(step, |check, _, expected| {
                    check.part_of(item, environment, expected)
                })
            }
        }
    }

    /// The type of a list of cells seen as an array, of a finished term.
    #[inline(never)]
    fn infer_sized(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Primitive {
            type_,
            primitive:
                Primitive::Sized {
                    cells,
                    proof,
                    statement,
                },
        } = self.writer.form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let step = self.sized(Self::read_node(term, environment));
        self.parts_driven(step, |check, part, expected| {
            let term = match part {
                SizedPart::Type => type_,
                SizedPart::Statement => statement.term(),
                SizedPart::Cells => cells.term(),
                SizedPart::Length => proof,
            };
            check.part_of(term, environment, expected)
        })
    }

    /// The type of a tuple type of a finished term. Each form that holds
    /// parts stands apart from the walk of the forms, as this one does,
    /// so that the frame of that walk holds the locals of no form: the
    /// walk nests once for each level of a term, and a build that is not
    /// optimized gives every arm of a `match` its own place in the frame.
    #[inline(never)]
    fn infer_tuple_type(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::TupleType { binders } = self.writer.form(term) else {
            return Err(Wrong::malformed().into());
        };
        let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        let step = self.tuple_type(Self::read_node(term, environment), binders.len())?;
        self.binders_walked(step, &binders)
    }

    /// The driver of a finished term of a telescope of binders (`binders.rs`): each
    /// binder and its default as the finished term writes them. Its last
    /// step is the one after the last binder.
    fn binders_walked<E: Closing>(
        &mut self,
        mut step: BindersStep<E>,
        binders: &[Binder],
    ) -> Rule<E::Closed> {
        loop {
            step = match step {
                BindersStep::Binder(asking) => {
                    let binder = binders[asking.position()];
                    let part = self.binder(binder, asking.inside())?;
                    let asking = asking.answer(self, part)?;
                    let default = self.default(binder, asking.inside(), asking.expected())?;
                    asking.answer(self, default)?
                }
                BindersStep::Waits(waiting) => self.waited(*waiting)?,
                BindersStep::Closed(closed) => return Ok(closed),
            }
        }
    }

    /// The type of a variable of a finished term.
    #[inline(never)]
    // tidy(as_it_stands): a variable in scope, the local its binder made
    fn infer_variable(
        &mut self,
        term: Term,
        index: luminus_terms::Index,
        environment: Environment,
    ) -> Rule<Typed> {
        match self
            .machine
            .lookup(environment, index)?
            .as_it_stands()
            .local()
        {
            Some(local) => self.variable(Self::read_node(term, environment), local),
            None => Err(Wrong::malformed().into()),
        }
    }

    /// The type of a sequence of a finished term where none is expected.
    #[inline(never)]
    fn infer_sequence(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let (sequence, result) = self.statements(term, environment, None)?;
        let inside = sequence.inside();
        let result = self.infer_written(result, inside)?;
        let ended = self.sequence_ends(Self::read_node(term, environment), sequence, result)?;
        self.went_on(ended)
    }

    /// The type of a field of a value of a finished term.
    #[inline(never)]
    fn infer_projection(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Projection { value, field } = self.writer.form(term) else {
            return Err(Wrong::malformed().into());
        };
        let subject = self.counting().subject();
        let value = self.infer(value, environment)?;
        self.projection(Self::read_node(term, environment), value, &subject, field)
    }

    /// The type of the address of a field of a finished term.
    #[inline(never)]
    fn infer_field(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Primitive {
            type_,
            primitive:
                Primitive::FieldAddress {
                    constructor,
                    field,
                    address,
                },
        } = self.writer.form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let at = self.infer_written(address.term(), environment)?;
        let field = crate::cells::fields::FieldAt::new(constructor, field);
        let step = self.field_address(Self::read_node(term, environment), at, field)?;
        self.parts_driven(step, |check, _, _| check.infer_written(type_, environment))
    }

    /// The type of the address of a view of a finished term.
    #[inline(never)]
    fn infer_view(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Primitive {
            type_,
            primitive: Primitive::View { address, values },
        } = self.writer.form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let values: Vec<Term> = values.iter().map(Inferable::term).collect();
        let at = self.infer_written(address.term(), environment)?;
        let step = self.view(Self::read_node(term, environment), at, values.len())?;
        self.parts_driven(step, |check, part, _| {
            let term = match part {
                ViewPart::Value(position) => *values.get(position).ok_or(Wrong::malformed())?,
                ViewPart::Type => type_,
            };
            check.infer_written(term, environment)
        })
    }

    /// The type of a move of a view of a finished term.
    #[inline(never)]
    fn infer_viewed(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Primitive {
            type_,
            primitive: Primitive::Viewed { into, token },
        } = self.writer.form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let step = self.viewed(Self::read_node(term, environment), into);
        self.parts_driven(step, |check, part, _| {
            let term = match part {
                ViewedPart::Type => type_,
                ViewedPart::Token => token.term(),
            };
            check.infer_written(term, environment)
        })
    }

    /// The type of the value in a cell read for its tag, of a finished
    /// term.
    #[inline(never)]
    fn infer_tag(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Primitive {
            type_,
            primitive: Primitive::Tag { token, value },
        } = self.writer.form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let step = self.tag(Self::read_node(term, environment));
        self.parts_driven(step, |check, part, _| {
            let term = match part {
                crate::cells::tags::TagPart::Type => type_,
                crate::cells::tags::TagPart::Token => token.term(),
                crate::cells::tags::TagPart::Value => value.term(),
            };
            check.infer_written(term, environment)
        })
    }

    /// The type of a cut of a finished term.
    #[inline(never)]
    fn infer_cut(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let (pieces, instance, access) = match self.writer.form(term) {
            Form::Primitive {
                type_,
                primitive: Primitive::Cut { access },
            } => (type_, None, access),
            Form::Primitive {
                type_,
                primitive: Primitive::CutThrough { instance, token },
            } => (type_, Some(instance), token),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => return Err(Wrong::malformed().into()),
        };
        let node = Self::read_node(term, environment);
        match instance {
            None => {
                let step = self.cut::<Alone>(node);
                self.parts_driven(step, |check, part, _| {
                    let term = match part {
                        CutPart::Pieces => pieces,
                        CutPart::Access => access.term(),
                    };
                    check.infer_written(term, environment)
                })
            }
            Some(instance) => {
                let step = self.cut::<Through>(node);
                self.parts_driven(step, |check, part, _| {
                    let term = match part {
                        CutThroughPart::Pieces => pieces,
                        CutThroughPart::Instance => instance.term(),
                        CutThroughPart::Access => access.term(),
                    };
                    check.infer_written(term, environment)
                })
            }
        }
    }

    /// The type of a mend of a finished term.
    #[inline(never)]
    fn infer_mend(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let (type_, shell, pieces, through) = match self.writer.form(term) {
            Form::Primitive {
                type_,
                primitive: Primitive::Mend { shell, pieces },
            } => (type_, shell, pieces, false),
            Form::Primitive {
                type_,
                primitive: Primitive::MendThrough { instance, pieces },
            } => (type_, instance, pieces, true),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => return Err(Wrong::malformed().into()),
        };
        let pieces: Vec<Term> = pieces.iter().map(Inferable::term).collect();
        let node = Self::read_node(term, environment);
        let piece = |position: usize| pieces.get(position).copied().ok_or(Wrong::malformed());
        match through {
            false => {
                let step = self.mend::<Alone>(node, pieces.len());
                self.parts_driven(step, |check, part, _| {
                    let term = match part {
                        MendPart::Type => type_,
                        MendPart::Shell => shell.term(),
                        MendPart::Piece(position) => piece(position)?,
                    };
                    check.infer_written(term, environment)
                })
            }
            true => {
                let step = self.mend::<Through>(node, pieces.len());
                self.parts_driven(step, |check, part, _| {
                    let term = match part {
                        MendThroughPart::Type => type_,
                        MendThroughPart::Instance => shell.term(),
                        MendThroughPart::Piece(position) => piece(position)?,
                    };
                    check.infer_written(term, environment)
                })
            }
        }
    }

    /// The type of a call of a finished term.
    #[inline(never)]
    fn infer_application(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Application {
            function,
            arguments,
        } = self.writer.form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let arguments: Vec<Term> = arguments.iter().collect();
        let subject = self.counting().subject();
        let function = self.infer(function, environment)?;
        let node = Self::read_node(term, environment);
        let step = self.call(node, function, &subject, arguments.len())?;
        self.driven(step, &arguments, environment)
    }

    /// The driver of a finished term of the rule of a call or of a tuple
    /// (`call.rs`): each argument a term written already, checked
    /// against the type of its binder. It gives none last, so the rule
    /// asks none again, and it has no unknown, so no comparison of the
    /// rule waits: the rule is answered what it was given.
    fn driven(
        &mut self,
        mut step: CallStep,
        arguments: &[Term],
        environment: Environment,
    ) -> Rule<Typed> {
        loop {
            step = match step {
                CallStep::Asks(asking) => {
                    let parameter = asking.parameter();
                    let part = self.check_term(
                        arguments[parameter.position],
                        environment,
                        parameter.expected.type_(),
                    )?;
                    asking.answer(self, part)?
                }
                CallStep::AsksAgain(asking) => {
                    let parameter = asking.parameter();
                    let part = self.check_term(
                        arguments[parameter.position],
                        environment,
                        parameter.expected.type_(),
                    )?;
                    asking.answer(self, part)?
                }
                CallStep::OthersWalked(walked) => walked.go_on(self)?,
                CallStep::Waits(waiting) => self.waited(*waiting)?,
                CallStep::Typed(typed) => return Ok(typed),
            }
        }
    }

    /// The rules' answer to a step that waits: it has no unknown, so
    /// what conversion left blocked stays blocked, and the rule refuses
    /// on the unknown it waits on.
    fn waited<S: GoesOn>(&mut self, waiting: Waiting<S>) -> Rule<S::Step> {
        waiting.stays_blocked(self)
    }

    /// The step after one that compared, as the driver of a finished term answers
    /// it (`waited`).
    fn went_on<S: GoesOn>(&mut self, next: Next<S>) -> Rule<S::Step> {
        match next {
            Next::Step(step) => Ok(step),
            Next::Waits(waiting) => self.waited(*waiting),
        }
    }

    /// The driver of a finished term of a rule whose premises are parts
    /// (`parts.rs`): `part` gives the term written already for each
    /// part the rule asks, walked by `part_of`. It has no unknown, so no
    /// comparison of the rule waits: the rule is answered what it was
    /// given.
    fn parts_driven<P: Parts>(
        &mut self,
        mut step: PartStep<P>,
        mut part: impl FnMut(&mut Self, P::Part, Option<Expected>) -> Rule<Typed>,
    ) -> Rule<Typed> {
        loop {
            step = match step {
                PartStep::Asks(asking) => {
                    let given = part(self, asking.part(), asking.expected())?;
                    asking.answer(self, given)?
                }
                PartStep::Waits(waiting) => self.waited(*waiting)?,
                PartStep::Rests(rests) => return Err(rests.refused(self)),
                PartStep::Typed(typed) => return Ok(typed),
            }
        }
    }

    /// A term written already that a rule asks as a part: checked against
    /// the type the rule asks it at, or typed where it asks none.
    fn part_of(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Option<Expected>,
    ) -> Rule<Typed> {
        match expected {
            Some(expected) => self.check_term(term, environment, expected.type_()),
            None => self.infer_written(term, environment),
        }
    }

    /// A case of a finished term at a cursor of its sequence, or a
    /// `match` at the cursor of zero, read with nothing borrowed: its
    /// scrutinee, the body of its motive, the constructors with a branch
    /// of their own, and whether it has a default branch and the proof
    /// of a quotient. O(the branches).
    fn case_read(&self, term: Term, cursor: StatementCursor) -> Result<CaseRead, Wrong> {
        let case = self
            .writer
            .form(term)
            .case_at(cursor.word())
            .ok_or(Wrong::malformed())?;
        let motive = self.writer.branch_form(case.motive());
        if motive.names.len() != 1 {
            return Err(Wrong::BinderCount);
        }
        Ok(CaseRead {
            scrutinee: case.scrutinee(),
            motive: motive.body,
            own: case.own().map(|(number, _)| number).collect(),
            default: case.default().is_some(),
            respects: case.respects().is_some(),
        })
    }

    /// The type of a `match` of a finished term.
    #[inline(never)]
    fn infer_case(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        // A `match` stands at the cursor of zero (`Form::case_at`).
        let cursor = StatementCursor::MATCH;
        let case = self.case_read(term, cursor)?;
        let subject = self.counting().subject();
        let scrutinee = self.infer(case.scrutinee, environment)?;
        let mut read = Asked::new(usize::from(case.respects));
        let node = Self::read_node(term, environment);
        let asking = self.eliminate(node, scrutinee, &subject, case.own, case.default)?;
        let motive = Motive::Family(self.infer_written(case.motive, asking.inside())?);
        let step = asking.answer(self, motive)?;
        let mut ends = self.split_driven(step, term, cursor)?;
        let typed = loop {
            ends = match ends {
                MatchEnds::AsksBranchAt(asking) => {
                    // A class of a quotient is its one constructor.
                    let branch =
                        self.branch_of(term, cursor, Arm::Constructor(ConstructorNumber::ONLY))?;
                    let branch = branch.ok_or(Wrong::MissingBranch(ConstructorNumber::ONLY))?;
                    let value = self.branch_at(branch, asking.environment(), &[asking.field()])?;
                    asking.answer(self, value)?
                }
                MatchEnds::AsksRespects(asking) => {
                    // A proof the term lacks is said by the rule of the
                    // part.
                    if case.respects {
                        read.ask(0)?;
                    }
                    let proof = self.stated_respects(term, cursor, asking.inside())?;
                    asking.answer(self, proof)?
                }
                MatchEnds::Typed(typed) => break typed,
            }
        };
        read.whole()?;
        Ok(typed)
    }

    /// The driver of a finished term of the branches of the case at a
    /// cursor of a sequence of one, its rest's aside: each hypothesis the
    /// type the branch states, each branch its body checked against the
    /// type it has. It has no unknown, so no comparison waits.
    fn split_driven<K: SplitKind>(
        &mut self,
        mut step: SplitStep<K>,
        term: Term,
        statement: StatementCursor,
    ) -> Rule<K::Ends> {
        loop {
            step = match step {
                SplitStep::AsksHypothesis(asking) => {
                    let stated = self.stated_hypothesis(term, statement, &asking.hypothesis())?;
                    asking.answer(self, stated)?
                }
                SplitStep::AsksBranch(mut asking) => {
                    let offer = asking.offer(self)?;
                    let branch = self.branch(term, statement, &offer)?;
                    asking.answer(self, branch)?
                }
                SplitStep::Waits(waiting) => self.waited(*waiting)?,
                SplitStep::Ends(ends) => return Ok(ends),
            }
        }
    }

    /// The type of a `cast` of a finished term.
    #[inline(never)]
    fn infer_cast(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Cast {
            from,
            to,
            proof,
            value,
        } = self.writer.form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let step = self.cast(Self::read_node(term, environment));
        self.parts_driven(step, |check, part, expected| {
            let term = match part {
                CastPart::From => from,
                CastPart::To => to,
                CastPart::Proof => proof.term(),
                CastPart::Value => value,
            };
            check.part_of(term, environment, expected)
        })
    }

    /// The type of a decided hole of a finished term: its goal is read
    /// where no local is visible, so the term reads nothing of the scope.
    #[inline(never)]
    fn infer_decided(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Decided {
            goal,
            locals,
            certificate,
        } = self.writer.form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let step = self.decided(
            Self::read_node(term, environment),
            locals,
            certificate.to_vec(),
        );
        self.parts_driven(step, |check, _, _| {
            check.infer_written(goal, Environment::EMPTY)
        })
    }

    /// The type of an `ap` of a finished term, apart as `infer_cast` is.
    #[inline(never)]
    fn infer_ap(&mut self, term: Term, environment: Environment) -> Rule<Typed> {
        let Form::Ap {
            family,
            left,
            right,
            proof,
        } = self.writer.form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let step = self.ap(Self::read_node(term, environment));
        self.parts_driven(step, |check, part, expected| {
            let term = match part {
                ApPart::Family => family.term(),
                ApPart::Left => left,
                ApPart::Right => right,
                ApPart::Proof => proof.term(),
            };
            check.part_of(term, environment, expected)
        })
    }

    /// The branch of an arm of the case at a cursor of a sequence of a
    /// finished term; none where the arm has no branch of its own.
    fn branch_of(
        &self,
        term: Term,
        cursor: StatementCursor,
        arm: Arm,
    ) -> Result<Option<luminus_terms::Branch>, Wrong> {
        let case = self
            .writer
            .form(term)
            .case_at(cursor.word())
            .ok_or(Wrong::malformed())?;
        Ok(match arm {
            Arm::Constructor(number) => match case.taker(number) {
                luminus_terms::Taker::Own(branch) => Some(branch),
                luminus_terms::Taker::Default(_)
                | luminus_terms::Taker::Rest(_)
                | luminus_terms::Taker::Unreached => None,
            },
            Arm::Default => case.default(),
            Arm::Motive | Arm::Respects => None,
        })
    }

    /// A branch a rule offers, of the case at a cursor of a sequence of a
    /// finished term: it binds the fields and the hypotheses offered, and
    /// its body has the type expected.
    fn branch(
        &mut self,
        term: Term,
        cursor: StatementCursor,
        offer: &Offer<'_>,
    ) -> Rule<BranchPart> {
        let branch = self.branch_of(term, cursor, offer.arm)?;
        let form = self
            .writer
            .branch_form(branch.ok_or_else(|| missing(offer.arm))?);
        if form.names.len() != offer.fields.len() + offer.hypotheses.len()
            || form.hypotheses.len() != offer.hypotheses.len()
        {
            return Err(Wrong::FieldCount.into());
        }
        let body = form.body;
        Ok(BranchPart {
            names: Vec::new(),
            body: self.check_term(body, offer.inside, offer.expected.type_())?,
        })
    }

    /// The proof a case of a finished term on a class of a quotient holds
    /// that related values give one value, typed under the three names
    /// the rule gave.
    fn stated_respects(
        &mut self,
        term: Term,
        cursor: StatementCursor,
        inside: Environment,
    ) -> Rule<Typed> {
        let respects = self
            .writer
            .form(term)
            .case_at(cursor.word())
            .and_then(luminus_terms::CaseAt::respects);
        let Some(proof) = respects else {
            return Err(Wrong::Fault(luminus_work::run::FaultKind::QuotientRead).into());
        };
        let form = self.writer.branch_form(proof);
        if form.names.len() != 3 || !form.hypotheses.is_empty() {
            return Err(Wrong::BinderCount.into());
        }
        self.infer_written(form.body, inside)
    }

    /// The type a finished term states for a hypothesis a rule asks of:
    /// the branch of the arm states it, or, for the constructor of the
    /// rest of the case, the case.
    fn stated_hypothesis(
        &mut self,
        term: Term,
        cursor: StatementCursor,
        hypothesis: &Hypothesis<'_>,
    ) -> Rule<Option<Value>> {
        let rest = self
            .writer
            .form(term)
            .case_at(cursor.word())
            .and_then(luminus_terms::CaseAt::rest)
            .filter(|rest| hypothesis.arm == Arm::Constructor(rest.constructor))
            .map(|rest| rest.hypotheses);
        let stated = match rest {
            Some(stated) => stated,
            None => {
                let branch = self.branch_of(term, cursor, hypothesis.arm)?;
                self.writer
                    .branch_form(branch.ok_or_else(|| missing(hypothesis.arm))?)
                    .hypotheses
            }
        };
        // A branch that states no hypothesis has none, where the rule
        // allows it: a default branch, or one for a constructor that
        // does not fit.
        if stated.is_empty() {
            return Ok(None);
        }
        if hypothesis.position >= stated.len() {
            return Err(Wrong::FieldCount.into());
        }
        // The stated type is typed, and a type, before the rule compares
        // it with its equation: conversion skips a part of it that is a
        // proof, which no rule would read otherwise.
        let type_ = stated.get(hypothesis.position);
        let typed = self.infer_written(type_, hypothesis.inside)?;
        self.stated_type(typed).map(Some)
    }

    /// A type a finished term states that a rule asks for as a value, as
    /// the hypothesis of a branch, which a driver that writes makes as a
    /// value: walked in the position the rule entered for it and taken
    /// there, a type, and its value.
    fn stated_type(&mut self, typed: Typed) -> Rule<Value> {
        self.take(&typed)?;
        self.is_sort(typed.type_())?;
        Ok(self.value(&typed)?)
    }

    /// The rule of a function type over a finished term. The kind the
    /// term holds is stated: whoever wrote the term found it where the
    /// source wrote none, and a type written back keeps the kind it had
    /// before its parameters were given, which the rule would no longer
    /// find. `builds` says the term is the type of a constructor, with
    /// how many binders of its former it starts with.
    fn infer_function_type(
        &mut self,
        term: Term,
        environment: Environment,
        builds: Option<usize>,
    ) -> Rule<Typed> {
        self.infer_function_type_levels(term, environment, builds, None)
            .map(|(typed, _)| typed)
    }

    /// The rule of a function type over a finished term, with the level
    /// of the sort of each binder.
    fn infer_function_type_levels(
        &mut self,
        term: Term,
        environment: Environment,
        builds: Option<usize>,
        signature: Option<AwaitedSignature>,
    ) -> Rule<(Typed, Vec<Found>)> {
        let Form::FunctionType {
            kind,
            binders,
            result,
        } = self.writer.form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        // A finished term states its kind; one the writer wrote back may
        // hold a kind not found yet, which the reading waits on.
        let kind = self.counting().kind_value(kind)?;
        let node = Self::read_node(term, environment);
        let step = self.function_type(node, binders.len(), Some(kind), builds, signature)?;
        let asking = self.binders_walked(step, &binders)?;
        let walked = self.infer_written(result, asking.inside())?;
        let (typed, _, levels) = asking.answer(self, walked)?;
        Ok((typed, levels))
    }

    /// The statements of a sequence of a finished term, each by its rule,
    /// in a loop: the sequence they fill, and its result. One level of
    /// nesting whatever their number. `expected` is the type of the
    /// sequence where it is checked against one.
    fn statements(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Option<Expected>,
    ) -> Rule<(InAttempt<Sequence>, Term)> {
        let Form::Sequence { statements, result } = self.writer.form(term) else {
            return Err(Wrong::malformed().into());
        };
        let (slots, mut cursor) = (statements.slots() as usize, statements.start());
        let mut sequence = self.sequence(Self::read_node(term, environment), expected, slots);
        loop {
            // The statement is read again from its place, so that nothing
            // of the term is held while a rule runs.
            let read: Option<(Statement, StatementCursor)> = match self.writer.form(term) {
                Form::Sequence { statements, .. } => {
                    statements.read(cursor).map(|(statement, next)| {
                        let statement = match statement {
                            SequenceStatement::Bind {
                                type_,
                                mark,
                                constant,
                                value,
                                ..
                            } => Statement::Bind {
                                type_,
                                mark,
                                constant,
                                value,
                            },
                            SequenceStatement::Open { value, names } => Statement::Open {
                                value,
                                count: names.len(),
                            },
                            SequenceStatement::Join {
                                type_, value, ends, ..
                            } => match ends {
                                luminus_terms::Ends::Order(order) => Statement::Join {
                                    type_,
                                    value,
                                    order: Some(order.to_vec()),
                                },
                                luminus_terms::Ends::Unbounded => Statement::Join {
                                    type_,
                                    value,
                                    order: None,
                                },
                                luminus_terms::Ends::Rest(_) => Statement::Label {
                                    type_,
                                    entry: value,
                                },
                            },
                            SequenceStatement::Case(take) => Statement::Case {
                                constructor: take.rest.constructor,
                                count: take.rest.names.len(),
                            },
                        };
                        (statement, next)
                    })
                }
                Form::Variable(_)
                | Form::Mention(..)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Projection { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                | Form::Match(..)
                | Form::Unknown { .. } => None,
            };
            let Some((statement, next)) = read else {
                break;
            };
            self.machine.step()?;
            match statement {
                Statement::Bind {
                    type_,
                    mark,
                    constant,
                    value,
                } => {
                    let inside = sequence.inside();
                    let declaring = self.bind_type(Self::read_node(term, inside), mark, constant);
                    let written = self.infer_written(type_, declaring.inside())?;
                    let binding = declaring.answer(self, Some(written))?;
                    let declared = binding.declared().ok_or(Wrong::malformed())?;
                    let inside = sequence.inside();
                    let value = self.check_term(value, inside, declared)?;
                    let valued = binding.answer(self, value)?;
                    let valued = self.went_on(valued)?;
                    valued.bound(self, &mut sequence, None)?;
                }
                Statement::Join {
                    type_,
                    value,
                    order,
                } => {
                    let inside = sequence.inside();
                    let declaring = self.join_begins(Self::read_node(term, inside), None);
                    let written = self.infer_written(type_, declaring.inside())?;
                    let (binding, body) = declaring.answer(self, &mut sequence, written)?;
                    let inside = sequence.inside();
                    let value = self.check_body(value, inside, binding.type_(), body)?;
                    let walked = binding.function(self, value)?;
                    let walked = self.went_on(walked)?;
                    walked.ends(self, &mut sequence, order.as_deref())?;
                }
                Statement::Label { type_, entry } => {
                    let inside = sequence.inside();
                    let node = Self::read_node(term, inside);
                    let declaring = self.label_begins(node, &sequence, None)?;
                    let written = self.infer_written(type_, declaring.inside())?;
                    let typed = declaring.answer(self, written)?;
                    let typed = self.went_on(typed)?;
                    let binding = typed.bound(self, &mut sequence)?;
                    let inside = sequence.inside();
                    let entry = self.check_term(entry, inside, binding.expected().type_())?;
                    let entry = binding.entry(self, entry)?;
                    let entry = self.went_on(entry)?;
                    let names = vec![None; entry.parameters()];
                    entry.ends(self, &mut sequence, &names)?;
                }
                Statement::Open { value, count } => {
                    let inside = sequence.inside();
                    let subject = self.counting().subject();
                    let value = self.infer(value, inside)?;
                    self.open_statement(&mut sequence, value, &subject, &vec![None; count])?;
                }
                Statement::Case { constructor, count } => {
                    let case = self.case_read(term, cursor)?;
                    let inside = sequence.inside();
                    let subject = self.counting().subject();
                    let value = self.infer(case.scrutinee, inside)?;
                    // A statement that failed left its branches open: the
                    // member is refused whole.
                    let asking = self.take_statement(
                        &sequence,
                        value,
                        subject,
                        constructor,
                        case.own,
                        case.default,
                    )?;
                    let motive = Motive::Family(self.infer_written(case.motive, asking.inside())?);
                    let stated = asking.answer(self, motive)?;
                    let step = self.went_on(stated)?;
                    let rest = self.split_driven(step, term, cursor)?;
                    let mut binding = rest.bind(self, &mut sequence, Vec::new())?;
                    let fields = loop {
                        binding = match binding {
                            RestStep::AsksHypothesis(asking) => {
                                let hypothesis = asking.hypothesis();
                                let stated = self.stated_hypothesis(term, cursor, &hypothesis)?;
                                asking.answer(self, &mut sequence, stated)?
                            }
                            RestStep::Bound(bound) => break bound.len(),
                        }
                    };
                    if fields != count {
                        return Err(Wrong::FieldCount.into());
                    }
                }
            }
            cursor = next;
        }
        if sequence.names.given != sequence.names.slots {
            return Err(Wrong::malformed().into());
        }
        Ok((sequence, result))
    }

    /// One binder of a function or of a function type of a finished term,
    /// typed in the environment of the binders before it.
    fn binder(&mut self, binder: Binder, inside: Environment) -> Rule<BinderPart> {
        Ok(BinderPart {
            name: binder.name,
            mark: binder.mark,
            constant: binder.constant,
            type_: self.infer_written(binder.type_, inside)?,
        })
    }

    /// The default of a binder of a finished term, which has the type of
    /// the binder where it is given.
    fn default(
        &mut self,
        binder: Binder,
        inside: Environment,
        asked: Expected,
    ) -> Rule<DefaultPart> {
        Ok(match binder.default {
            Default::Written => DefaultPart::Written,
            Default::Found => DefaultPart::Found,
            Default::Given(default) => {
                DefaultPart::Given(self.check_term(default, inside, asked.type_())?)
            }
        })
    }

    /// `check` of the function that is the body `body` awaits: its rule
    /// is given the body (`bodies.rs`, `AwaitedBody`).
    ///
    /// # Errors
    ///
    /// As `check`, and `Malformed` where the term is no function.
    fn check_body(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value,
        body: AwaitedBody,
    ) -> Rule<Typed> {
        if !matches!(self.writer.form(term), Form::Function { .. }) {
            return Err(Wrong::malformed().into());
        }
        Self::part(self, |check| {
            check.walk_checked(term, environment, expected, Some(body))
        })
    }

    fn walk_checked(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value,
        body: Option<AwaitedBody>,
    ) -> Rule<Typed> {
        match self.writer.form(term) {
            Form::Function { .. } => {
                return self
                    .nested(|check| check.check_function(term, environment, expected, body));
            }
            Form::Tuple { .. } => {
                return self.nested(|check| check.check_tuple(term, environment, expected));
            }
            Form::Sequence { .. } => {
                return self.nested(|check| check.check_sequence(term, environment, expected));
            }
            // A `match` has its type found.
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Application { .. }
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
            | Form::Unknown { .. } => {}
        }
        let found = self.infer_written(term, environment)?;
        // The part found, at the type expected, by the one rule of a part
        // found where a type is asked, which keeps the part whole. Reading
        // a term written back, a comparison left blocked is handed back
        // to whoever runs the rules, owed, and the part is at its type.
        let checked = match self.checked(found, self.expected(expected))? {
            Next::Waits(waiting) if self.kept.reading_back() => waiting.handed_back(self)?,
            next @ (Next::Step(_) | Next::Waits(_)) => self.went_on(next)?,
        };
        // A part of another type says both, as every refusal of a fit.
        checked.map_err(Refusal::from)
    }

    /// A function of a finished term against the type expected of it,
    /// apart from `check` as the forms of `infer_form` are from it.
    #[inline(never)]
    fn check_function(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value,
        awaited: Option<AwaitedBody>,
    ) -> Rule<Typed> {
        let Form::Function {
            kind,
            binders,
            body,
        } = self.writer.form(term)
        else {
            return Err(Wrong::malformed().into());
        };
        let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        // As a function type's (`infer_function_type_levels`).
        let kind = self.counting().kind_value(kind)?;
        let expected = self.expected(expected);
        let node = Self::read_node(term, environment);
        let mut step = self.function(node, expected, (Some(kind), binders.len()), awaited)?;
        loop {
            step = match step {
                FunctionStep::Binder(asking) => {
                    let binder = binders[asking.position()];
                    let part = self.binder(binder, asking.inside())?;
                    let asking = asking.answer_written(self, part)?;
                    let default = self.default(binder, asking.inside(), asking.expected())?;
                    asking.answer(self, default)?
                }
                FunctionStep::Body(asking) => {
                    let walked =
                        self.check_term(body, asking.inside(), asking.expected().type_())?;
                    asking.answer(self, walked)?
                }
                FunctionStep::Waits(waiting) => self.waited(*waiting)?,
                FunctionStep::Typed(typed) => return Ok(typed),
            }
        }
    }

    /// A tuple of a finished term against the type expected of it.
    #[inline(never)]
    fn check_tuple(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value,
    ) -> Rule<Typed> {
        let Form::Tuple { fields } = self.writer.form(term) else {
            return Err(Wrong::malformed().into());
        };
        let fields: Vec<Term> = fields.iter().collect();
        let expected = self.expected(expected);
        let step = self.tuple(Self::read_node(term, environment), expected, fields.len())?;
        self.driven(step, &fields, environment)
    }

    /// A sequence of a finished term against the type expected of it.
    #[inline(never)]
    fn check_sequence(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value,
    ) -> Rule<Typed> {
        let asked = self.expected(expected);
        let (sequence, result) = self.statements(term, environment, Some(asked))?;
        let inside = sequence.inside();
        let checked = self.check_term(result, inside, expected);
        let result = match checked {
            Ok(result) => result,
            Err(refused) => {
                let mut sequence = sequence.taken(&*self.work)?;
                for opened in sequence.opened.drain(..).rev() {
                    match opened {
                        Opened::Taking(taking) => {
                            let _ = self.take_ends(taking);
                        }
                        Opened::Refined(before) => self.converting().refine_to(before),
                        // The member is refused whole: the label's body
                        // ends as it is.
                        Opened::Label(frame) => {
                            let _ = self.label_frame_ends(frame);
                        }
                    }
                }
                return Err(refused);
            }
        };
        let ended = self.sequence_ends(Self::read_node(term, environment), sequence, result)?;
        self.went_on(ended)
    }
}

/// What a finished term that lacks the branch of an arm a rule offers
/// refuses: the constructor with no branch.
fn missing(arm: Arm) -> Wrong {
    match arm {
        Arm::Constructor(number) => Wrong::MissingBranch(number),
        Arm::Default | Arm::Motive | Arm::Respects => Wrong::malformed(),
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait WalkForRules<'s> {
    /// Refuses unless a term has a type, in an environment whose values
    /// are variables. The part carries the record of its walk, as
    /// `infer` gives it.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    fn check_term(&mut self, term: Term, environment: Environment, expected: Value) -> Rule<Typed>;
}

impl<'s> WalkForRules<'s> for Typing<'_, 's> {
    fn check_term(&mut self, term: Term, environment: Environment, expected: Value) -> Rule<Typed> {
        Self::part(self, |check| {
            check.walk_checked(term, environment, expected, None)
        })
    }
}
