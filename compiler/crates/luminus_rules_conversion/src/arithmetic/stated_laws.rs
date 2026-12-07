//! The laws a member states of a function it computes, each checked by
//! reading (`reader.rs`): that a member computes the polynomial its
//! definition gives (`stated_by_reading`), the role of a difference under
//! its guard (`stated_guarded_difference`), the laws of a fraction type
//! (`stated_law`, `stated_fraction_function`, `stated_fraction_order`), a
//! negation, a signed quotient and an inverse checked at each constructor.
//! What the reading reads of a fraction type rests on the laws the block
//! in work states its holes read, so a law not stated reads less
//! (`fractions.rs`).
//!
//! Time: the reading of the statement and of the definition, each
//! O(the heads read), once for each constructor where a law is checked at
//! each.
//!
//! tidy(as_it_stands): the one reader of numbers: a step of a comparison or of a decider's reading:
//! an unknown it meets is noted (`Readings::met`), and the one maker of "apart" or of a refutation
//! answers blocked where its reading met one (`different_after`, `Failure::refuted`)

use crate::arithmetic::polynomials::add;
use crate::arithmetic::polynomials::always_negative;
use crate::arithmetic::polynomials::arity;
use crate::arithmetic::polynomials::constant;
use crate::arithmetic::polynomials::interpret;
use crate::arithmetic::polynomials::multiplied;
use crate::arithmetic::polynomials::never_negative;
use crate::arithmetic::polynomials::result_sort;
use crate::arithmetic::polynomials::sorts;
use crate::arithmetic::propositions::facts_of;
use crate::arithmetic::reader::Polynomial;
use crate::arithmetic::reader::Reader;
use crate::arithmetic::reader::Said;
use crate::arithmetic::reader::Sort;
use crate::arithmetic::reader::Source;
use crate::arithmetic::reader::Unread;
use crate::enumerations::{IntegerForm, NaturalForm};
use crate::layer::{Aside, Converting};
use crate::rules_only::ConstructorsForRules;
use crate::rules_only::KnownForRules;
use crate::rules_only::QuestionsForRules;
use crate::rules_only::TelescopeForRules;
use crate::value::{Global, Value};
use luminus_rules_block_in_work::run::Wrong;
use luminus_structures::Integer;
use luminus_terms::{FractionLaw, Known, Operation};

impl<'s> Converting<'_, 's> {
    /// Whether a member is the difference of the `Natural` that holds the
    /// proof that its second operand is at most its first: of two
    /// binders of the `Natural` and a third its guard, which is read as
    /// a fact, its body at new variables is their difference, as the
    /// difference of a fraction type with no sign is checked
    /// (`stated_fraction_function`). Its body reads the truncated
    /// difference, which the fact makes exact, so the reading rests on
    /// the equations of that one (`luminus_rules`, `stated_computed`).
    /// O(one reading of its body).
    fn stated_guarded_difference(
        &mut self,
        global: Global,
        natural: Global,
    ) -> Result<bool, Wrong> {
        let of_type = Value::rigid(self.machine.bare(natural)?);
        let type_ = self.machine.type_by_rule(self.writer, global)?;
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(false);
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() != 3 {
            return Ok(false);
        }
        let mut reader = Reader::new(Some(global));
        let mut values = Vec::with_capacity(3);
        let mut read = Vec::with_capacity(2);
        for _ in 0..2 {
            let binder = self.parameter(&telescope)?;
            if !self.converts_as_it_stands(binder, of_type)? {
                return Ok(false);
            }
            let value = Value::from(self.bind(&mut telescope)?);
            let Ok(polynomial) = self.read_number(&mut reader, value, Sort::Natural)? else {
                return Ok(false);
            };
            values.push(value);
            read.push(polynomial);
        }
        if !self.guard_said(&mut reader, global, &values)? {
            return Ok(false);
        }
        values.extend(
            self.open_binders(&mut telescope)?
                .into_iter()
                .map(|(_, variable)| Value::from(variable)),
        );
        let result = self.result(&telescope)?;
        if !self.converts_as_it_stands(result, of_type)? {
            return Ok(false);
        }
        // The reading excludes the member, so it opens the call to its
        // body.
        let call = self.member_called(global, &values)?;
        let Ok(found) = self.read_number(&mut reader, call, Sort::Natural)? else {
            return Ok(false);
        };
        let mut difference = read[0].clone();
        add(&mut difference, read[1].clone(), &Integer::from(-1));
        Ok(reader.form(found) == reader.form(difference))
    }

    /// What the fraction member `fraction` is stated with: its type, its
    /// `top`, its `bottom`, and whether its top has a sign.
    pub(super) fn fraction_parts(
        &mut self,
        fraction: Global,
    ) -> Result<Option<(Global, Global, Global, bool)>, Wrong> {
        let Some(Known::Fraction {
            of,
            top,
            bottom,
            signed,
        }) = self.known_name(fraction)
        else {
            return Ok(None);
        };
        Ok(Some((
            self.companion(fraction, of)?,
            self.companion(fraction, top)?,
            self.companion(fraction, bottom)?,
            signed,
        )))
    }

    /// The tops and the bottoms of new variables of a fraction type, read
    /// at their sorts, and the variables: what a function or an order of
    /// it is checked at.
    #[expect(clippy::type_complexity, reason = "the parts of each variable")]
    // tidy(decides opened_value): a value read as a variable of a fraction type
    fn fraction_variables(
        &mut self,
        reader: &mut Reader,
        global: Global,
        of: Global,
        count: u32,
    ) -> Result<Option<(Vec<Value>, Vec<(Polynomial, Polynomial)>, Value)>, Wrong> {
        let Some((former, top, bottom, signed)) = self.fraction_parts(of)? else {
            return Ok(None);
        };
        let number = if signed { Sort::Integer } else { Sort::Natural };
        let of_type = Value::rigid(self.machine.bare(former)?);
        let type_ = self.machine.type_by_rule(self.writer, global)?;
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() < count {
            return Ok(None);
        }
        let mut values = Vec::new();
        let mut parts = Vec::new();
        for _ in 0..count {
            let binder = self.parameter(&telescope)?;
            if !self.converts_as_it_stands(binder, of_type)? {
                return Ok(None);
            }
            let value = Value::from(self.bind(&mut telescope)?);
            let top_value = self.member_called(top, &[value])?;
            let bottom_value = self.member_called(bottom, &[value])?;
            let (Ok(top_read), Ok(bottom_read)) = (
                self.read_number(reader, top_value, number)?,
                self.read_number(reader, bottom_value, Sort::Natural)?,
            ) else {
                return Ok(None);
            };
            values.push(value);
            parts.push((top_read, bottom_read));
        }
        // The binders after them, as the proof a quotient is given, are
        // new variables that nothing reads.
        let mut given = values.clone();
        given.extend(
            self.open_binders(&mut telescope)?
                .into_iter()
                .map(|(_, variable)| Value::from(variable)),
        );
        let call = self.member_called(global, &given)?;
        // The body at the variables, one step opened.
        let Some(opened) = self.opened_value(call)? else {
            return Ok(None);
        };
        let opened = self.machine.force(self.writer, opened)?;
        Ok(Some((values, parts, opened)))
    }

    /// Reads the binder after the values of a guarded function, at them,
    /// as a fact the reading made: whether it says something.
    fn guard_said(
        &mut self,
        reader: &mut Reader,
        global: Global,
        values: &[Value],
    ) -> Result<bool, Wrong> {
        let type_ = self.machine.type_by_rule(self.writer, global)?;
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(false);
        };
        let mut telescope = self.telescope_of(closure)?;
        for &value in values {
            self.give(&mut telescope, value)?;
        }
        let guard = self.parameter(&telescope)?;
        let source = std::mem::replace(&mut reader.source, Source::Made);
        let said = self.proposition(reader, guard)?;
        let read = match said {
            Ok(said) => {
                reader.say(said);
                true
            }
            Err(Unread) => false,
        };
        reader.source = source;
        Ok(read)
    }

    /// Whether a member is the negation of a fraction type: at each
    /// constructor of the type over new variables for its fields, the top
    /// of its result is the negated top of the value and its bottom the
    /// same bottom. Every value is written with a constructor, so these
    /// fix the ratio. O(the constructors, each a reading).
    fn stated_negation(&mut self, global: Global, of: Global) -> Result<bool, Wrong> {
        let Some((former, top, bottom, signed)) = self.fraction_parts(of)? else {
            return Ok(false);
        };
        let number = if signed { Sort::Integer } else { Sort::Natural };
        let mut reader = Reader::new(Some(global));
        if telescope_count(self, global)? != 1
            || self
                .fraction_variables(&mut reader, global, of, 1)?
                .is_none()
        {
            return Ok(false);
        }
        let former = self.machine.bare(former)?;
        let former = self.machine.region()[former];
        for constructor in self
            .machine
            .constructor_mentions(self.writer, former.mention())
        {
            let (telescope, _) = self.fields_of(former, constructor)?;
            let mut fields = Vec::new();
            if let Some(mut telescope) = telescope {
                fields.extend(
                    self.open_binders(&mut telescope)?
                        .into_iter()
                        .map(|(_, variable)| Value::from(variable)),
                );
            }
            let arguments = (!fields.is_empty()).then(|| self.machine.run_of(&fields));
            let value = self.machine.member_at(
                self.writer,
                crate::value::RigidNode::new(constructor, arguments),
            )?;
            let negated = self.member_called(global, &[value])?;
            let mut reader = Reader::new(Some(global));
            let mut read = |check: &mut Self, member, at, sort| {
                let called = check.member_called(member, &[at])?;
                Ok::<_, Wrong>(check.read_number(&mut reader, called, sort)?.ok())
            };
            let (Some(top_value), Some(bottom_value), Some(top_negated), Some(bottom_negated)) = (
                read(self, top, value, number)?,
                read(self, bottom, value, Sort::Natural)?,
                read(self, top, negated, number)?,
                read(self, bottom, negated, Sort::Natural)?,
            ) else {
                return Ok(false);
            };
            let mut negation = constant(Integer::ZERO);
            add(&mut negation, top_value, &Integer::from(-1));
            if reader.form(top_negated) != reader.form(negation)
                || reader.form(bottom_negated) != reader.form(bottom_value)
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether a member is the difference of a fraction type: its body, at
    /// two new variables, is the sum of the type at the first and the
    /// negation of the type at the second. O(1) past opening the body.
    fn stated_difference(&mut self, global: Global, of: Global) -> Result<bool, Wrong> {
        if telescope_count(self, global)? != 2 {
            return Ok(false);
        }
        let mut reader = Reader::new(Some(global));
        let Some((values, _, opened)) = self.fraction_variables(&mut reader, global, of, 2)? else {
            return Ok(false);
        };
        let stated = |check: &mut Self, value, is: fn(Operation) -> bool| {
            check.stated_call(&reader, value, is, of)
        };
        let Some(sum) = stated(self, opened, |found| found == Operation::Sum)? else {
            return Ok(false);
        };
        let [first, second] = sum[..] else {
            return Ok(false);
        };
        let Some(negation) = stated(self, second, |found| found == Operation::Negation)? else {
            return Ok(false);
        };
        let [negated] = negation[..] else {
            return Ok(false);
        };
        Ok(self.converts_as_it_stands(first, values[0])?
            && self.converts_as_it_stands(negated, values[1])?)
    }

    /// The operands of a value that is a call of a member stated a
    /// function of the fraction type of the member `of`. O(1).
    fn stated_call(
        &mut self,
        reader: &Reader,
        value: Value,
        is: fn(Operation) -> bool,
        of: Global,
    ) -> Result<Option<Vec<Value>>, Wrong> {
        let Some(neutral) = self
            .machine
            .force(self.writer, value)?
            .as_it_stands()
            .neutral()
        else {
            return Ok(None);
        };
        let Some((called, operands)) = self.defined_call(reader, neutral)? else {
            return Ok(None);
        };
        let Some(Known::Operation {
            operation: found,
            of: stated,
        }) = self.known_name(called)
        else {
            return Ok(None);
        };
        let stated = self.companion(called, stated)?;
        Ok((is(found) && self.machine.same_global(stated, of)).then_some(operands))
    }

    /// Whether a member is the quotient of a fraction type with a sign: of
    /// two values and the proof that the second is not zero, its body is
    /// the product of the type at the first and its inverse at the second.
    /// O(1) past opening the body.
    fn stated_signed_quotient(&mut self, global: Global, of: Global) -> Result<bool, Wrong> {
        let mut reader = Reader::new(Some(global));
        if telescope_count(self, global)? != 3 {
            return Ok(false);
        }
        let Some((values, _, opened)) = self.fraction_variables(&mut reader, global, of, 2)? else {
            return Ok(false);
        };
        let product = |found| matches!(found, Operation::Product { .. });
        let Some(product) = self.stated_call(&reader, opened, product, of)? else {
            return Ok(false);
        };
        let [first, second] = product[..] else {
            return Ok(false);
        };
        let inverse = |found| found == Operation::Inverse;
        let Some(inverse) = self.stated_call(&reader, second, inverse, of)? else {
            return Ok(false);
        };
        let [inverted] = inverse[..] else {
            return Ok(false);
        };
        Ok(self.converts_as_it_stands(first, values[0])?
            && self.converts_as_it_stands(inverted, values[1])?)
    }

    /// Whether a member is the inverse of a fraction type with a sign: at
    /// each constructor over new variables for its fields, one whose top
    /// is zero aside, the value is a field of another fraction type, or its
    /// negation, and the result the same constructor over the inverse of
    /// that type at the field. Every value is written with a constructor,
    /// so these fix the inverse wherever the value is not zero, the only
    /// place a quotient reads it. O(the constructors, each a reading).
    fn stated_signed_inverse(&mut self, global: Global, of: Global) -> Result<bool, Wrong> {
        let Some((former, top, bottom, _)) = self.fraction_parts(of)? else {
            return Ok(false);
        };
        let mut reader = Reader::new(Some(global));
        if telescope_count(self, global)? != 1
            || self
                .fraction_variables(&mut reader, global, of, 1)?
                .is_none()
        {
            return Ok(false);
        }
        let former = self.machine.bare(former)?;
        let former = self.machine.region()[former];
        for constructor in self
            .machine
            .constructor_mentions(self.writer, former.mention())
        {
            let (telescope, _) = self.fields_of(former, constructor)?;
            let mut types = Vec::new();
            let mut fields = Vec::new();
            if let Some(mut telescope) = telescope {
                for (type_, variable) in self.open_binders(&mut telescope)? {
                    types.push(type_);
                    fields.push(Value::from(variable));
                }
            }
            let arguments = (!fields.is_empty()).then(|| self.machine.run_of(&fields));
            let value = self.machine.member_at(
                self.writer,
                crate::value::RigidNode::new(constructor, arguments),
            )?;
            let mut reader = Reader::new(Some(global));
            // A value whose top is zero is where no quotient reads it.
            let value_top = self.member_called(top, &[value])?;
            if let Ok(read) = self.read_number(&mut reader, value_top, Sort::Integer)?
                && reader.form(read).is_constant()
            {
                continue;
            }
            let ([field_type], [field]) = (types.as_slice(), fields.as_slice()) else {
                return Ok(false);
            };
            let (field_type, field) = (*field_type, *field);
            // The fraction type of the field, by the inverse the result
            // names.
            let inverted = self.member_called(global, &[value])?;
            let inverted = self.weak_head(inverted)?;
            let Some(result) = inverted
                .as_it_stands()
                .constructor_applied(self.machine.region())
            else {
                return Ok(false);
            };
            if !self
                .machine
                .same_global(result.global(), constructor.global())
            {
                return Ok(false);
            }
            let given = result.fields();
            if given.count() != 1 {
                return Ok(false);
            }
            let inner = self
                .machine
                .region()
                .argument(given, 0)
                .ok_or(Wrong::malformed())?;
            let Some(neutral) = self
                .machine
                .force(self.writer, inner)?
                .as_it_stands()
                .neutral()
            else {
                return Ok(false);
            };
            let Some((called, operands)) = self.defined_call(&reader, neutral)? else {
                return Ok(false);
            };
            let Some(Known::Operation {
                operation: Operation::Inverse,
                of: inner_of,
            }) = self.known_name(called)
            else {
                return Ok(false);
            };
            let inner_of = self.companion(called, inner_of)?;
            let Some((inner_former, inner_top, inner_bottom, inner_signed)) =
                self.fraction_parts(inner_of)?
            else {
                return Ok(false);
            };
            let inner_type = Value::rigid(self.machine.bare(inner_former)?);
            let [argument] = operands[..] else {
                return Ok(false);
            };
            if inner_signed
                || !self.converts_as_it_stands(field_type, inner_type)?
                || !self.converts_as_it_stands(argument, field)?
            {
                return Ok(false);
            }
            // The value is the field, or its negation, by its top and its
            // bottom.
            let mut read = |check: &mut Self, member, at, sort| {
                let called = check.member_called(member, &[at])?;
                Ok::<_, Wrong>(check.read_number(&mut reader, called, sort)?.ok())
            };
            let (Some(top_value), Some(bottom_value), Some(top_field), Some(bottom_field)) = (
                read(self, top, value, Sort::Integer)?,
                read(self, bottom, value, Sort::Natural)?,
                read(self, inner_top, field, Sort::Natural)?,
                read(self, inner_bottom, field, Sort::Natural)?,
            ) else {
                return Ok(false);
            };
            if reader.form(bottom_value) != reader.form(bottom_field.clone()) {
                return Ok(false);
            }
            let (top_value, top_field) = (reader.form(top_value), reader.form(top_field));
            if top_value != top_field && top_value != top_field.negated() {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// How many binders the declared type of a member has; zero for one that
/// is no function type.
fn telescope_count<'s>(check: &mut Converting<'_, 's>, global: Global) -> Result<usize, Wrong> {
    let type_ = check.machine.type_by_rule(check.writer, global)?;
    Ok(
        match check.weak_head(type_)?.as_it_stands().function_type() {
            Some(closure) => check.telescope_of(closure)?.count() as usize,
            None => 0,
        },
    )
}

/// What of `stated_laws.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait StatedLawsForRules<'s> {
    /// Whether a member computes what a function read by its rule is: at
    /// each operand of the `Integer` `.NonNegative(n)` or `.Negative(n)`,
    /// and of the `Natural` `.Zero` or `.Successor(n)`, `n` a new
    /// variable, its call, opened through its definition and read without
    /// its own rule, is the polynomial the rule gives of the operands, or
    /// for the order the fact. Every number is one of the two, so these
    /// cases fix the function; where the operands are constructors their
    /// signs are known, and the rule is one polynomial. O(the cases, each
    /// a reading).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    fn stated_by_reading(
        &mut self,
        global: Global,
        operation: Operation,
        number: Global,
    ) -> Result<bool, Wrong>;
    /// Whether a member states a law of the fraction type `of`, read by
    /// the reading itself: at new variables for its binders, each binder
    /// that is a fact and its result say what the law says of the top, the
    /// bottom and the fraction of `of` (`luminus_terms`, `FractionLaw`).
    /// O(one reading of its type).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    fn stated_law(&mut self, global: Global, law: FractionLaw, of: Global) -> Result<bool, Wrong>;
    /// Whether a member is the function of a fraction type its rule says:
    /// its body, at new variables, is `fraction` of the cross products of
    /// the rule (`luminus_terms`, `Operation`). O(one reading of
    /// its body).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    fn stated_fraction_function(
        &mut self,
        global: Global,
        function: Operation,
        of: Global,
    ) -> Result<bool, Wrong>;
    /// Whether a member is an order of a fraction type: its body, at two
    /// new variables, says the cross products are in that order
    /// (`luminus_terms`, `Operation::Less`, `Operation::LessOrEqual`).
    /// O(one reading of its
    /// body).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    fn stated_fraction_order(
        &mut self,
        global: Global,
        strict: bool,
        of: Global,
    ) -> Result<bool, Wrong>;
}

impl<'s> StatedLawsForRules<'s> for Converting<'_, 's> {
    fn stated_by_reading(
        &mut self,
        global: Global,
        operation: Operation,
        number: Global,
    ) -> Result<bool, Wrong> {
        // The `Integer` with its `Natural`, or the `Natural` alone.
        let (natural, integer, system) = match self.known_name(number) {
            Some(Known::Integer { natural }) => match self.companion(number, natural) {
                Ok(natural) => (natural, number, Sort::Integer),
                Err(_) => return Ok(false),
            },
            Some(Known::Natural) => (number, number, Sort::Natural),
            _ => return Ok(false),
        };
        if (operation, system) == (Operation::Difference, Sort::Natural) {
            return self.stated_guarded_difference(global, natural);
        }
        let Some(sorts) = sorts(operation, system) else {
            return Ok(false);
        };
        let integer = self.machine.bare(integer)?;
        let natural = self.machine.bare(natural)?;
        for case in 0..1u32 << sorts.len() {
            let mut reader = Reader::new(Some(global));
            let mut values = Vec::with_capacity(sorts.len());
            let mut read = Vec::with_capacity(sorts.len());
            for (position, sort) in sorts.iter().enumerate() {
                // The first constructor of its sort where the bit of the
                // position is clear, the second where it is set.
                let second = (case >> position) & 1 == 1;
                // Each constructor but zero has one field, a `Natural`.
                let (former, constructor, field) = match (sort, second) {
                    (Sort::Natural, false) => (natural, NaturalForm::Zero.number(), false),
                    (Sort::Natural, true) => (natural, NaturalForm::Successor.number(), true),
                    (_, false) => (integer, IntegerForm::NonNegative.number(), true),
                    (_, true) => (integer, IntegerForm::Negative.number(), true),
                };
                let arguments = if field {
                    let variable = Value::from(self.machine.values().local(Value::rigid(natural)));
                    self.machine.run_of(&[variable])
                } else {
                    self.machine.run_of(&[])
                };
                let former = self.machine.region()[former];
                let value =
                    self.machine
                        .constructed(self.writer, former, constructor, arguments)?;
                match self.read_number(&mut reader, value, *sort)? {
                    Ok(polynomial) => read.push(polynomial),
                    Err(Unread) => return Ok(false),
                }
                values.push(value);
            }
            let member = self.machine.defined(global)?;
            let arguments = self.machine.run_of(&values);
            let call = self.machine.applied(self.writer, member, arguments)?;
            let holds = match operation {
                Operation::LessOrEqual { .. } => {
                    let mut fact = read[1].clone();
                    add(&mut fact, read[0].clone(), &Integer::from(-1));
                    let fact = reader.form(fact);
                    let always = never_negative(&fact);
                    let never = always_negative(&fact);
                    match self.proposition(&mut reader, call)? {
                        Ok(Said::Facts(found)) => found == [fact],
                        Ok(Said::Holds) => always,
                        Ok(Said::Empty) => never,
                        _ => false,
                    }
                }
                Operation::Sum
                | Operation::Difference
                | Operation::SignedDifference { .. }
                | Operation::Negation
                | Operation::Product { .. }
                | Operation::Half
                | Operation::Quotient
                | Operation::Remainder
                | Operation::FlooredQuotient
                | Operation::Modulo
                | Operation::Minimum
                | Operation::Maximum
                | Operation::Inverse
                | Operation::PowerOfTwo { .. }
                | Operation::QuotientCount
                | Operation::RemainderCount
                | Operation::Less => {
                    let rule = interpret(&mut reader, operation, system, read);
                    match self.read_number(&mut reader, call, result_sort(operation, system))? {
                        // A product is one unknown in either.
                        Ok(found) => reader.form(found) == reader.form(rule),
                        Err(Unread) => false,
                    }
                }
            };
            if !holds {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // tidy(decides spine_step): a binding of a fraction type, no spine
    fn stated_law(&mut self, global: Global, law: FractionLaw, of: Global) -> Result<bool, Wrong> {
        let fraction = of;
        let Some((former, top, bottom, signed)) = self.fraction_parts(fraction)? else {
            return Ok(false);
        };
        let number = if signed { Sort::Integer } else { Sort::Natural };
        let of_type = Value::rigid(self.machine.bare(former)?);
        let type_ = self.machine.type_by_rule(self.writer, global)?;
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(false);
        };
        let mut telescope = self.telescope_of(closure)?;
        let (mut types, mut values) = (Vec::new(), Vec::new());
        for (type_, variable) in self.open_binders(&mut telescope)? {
            types.push(type_);
            values.push(Value::from(variable));
        }
        let result = self.result(&telescope)?;
        let mut reader = Reader::new(Some(global));
        let reader = &mut reader;
        // What a binder or the result says, as facts.
        let says = |check: &mut Self, reader: &mut Reader, value| {
            Ok::<_, Wrong>(match check.proposition(reader, value)? {
                Ok(said) => match facts_of(said) {
                    Said::Facts(forms) => Some(forms),
                    Said::Strict(_)
                    | Said::Difference(_)
                    | Said::Guarded(_)
                    | Said::Empty
                    | Said::Holds
                    | Said::All(_)
                    | Said::Same(_)
                    | Said::Nothing => None,
                },
                Err(Unread) => None,
            })
        };
        // The polynomial of a member at values, at a sort.
        let read = |check: &mut Self, reader: &mut Reader, member, at: &[Value], sort| {
            let value = check.member_called(member, at)?;
            Ok::<_, Wrong>(check.read_number(reader, value, sort)?.ok())
        };
        // `p - 1 >= 0`.
        let positive = |reader: &mut Reader, polynomial: &Polynomial| {
            let mut fact = polynomial.clone();
            add(&mut fact, constant(Integer::ONE), &Integer::from(-1));
            reader.form(fact)
        };
        // `left - right` and its negation, as an `Equal` says.
        let equal = |reader: &mut Reader, mut left: Polynomial, right: Polynomial| {
            add(&mut left, right, &Integer::from(-1));
            let form = reader.form(left);
            vec![form.negated(), form]
        };
        Ok(match law {
            FractionLaw::BottomPositive | FractionLaw::TopPositive => {
                let ([x_type], [x]) = (types.as_slice(), values.as_slice()) else {
                    return Ok(false);
                };
                let (x_type, x) = (*x_type, *x);
                let (member, sort) = if law == FractionLaw::TopPositive {
                    (top, number)
                } else {
                    (bottom, Sort::Natural)
                };
                if !self.converts_as_it_stands(x_type, of_type)? {
                    return Ok(false);
                }
                let Some(read) = read(self, reader, member, &[x], sort)? else {
                    return Ok(false);
                };
                let expected = positive(reader, &read);
                says(self, reader, result)? == Some(vec![expected])
            }
            FractionLaw::KeepsRatio { above } => {
                if values.len() != 3 + usize::from(above) {
                    return Ok(false);
                }
                let (t, b) = (values[0], values[1]);
                let (Ok(Some(t_read)), Ok(Some(b_read))) = (
                    self.read_number(reader, t, number).map(Result::ok),
                    self.read_number(reader, b, Sort::Natural).map(Result::ok),
                ) else {
                    return Ok(false);
                };
                let mut facts = Vec::new();
                if above {
                    facts.push((types[2], positive(reader, &t_read)));
                }
                facts.push((types[types.len() - 1], positive(reader, &b_read)));
                for (binder, expected) in facts {
                    if says(self, reader, binder)? != Some(vec![expected]) {
                        return Ok(false);
                    }
                }
                let made = self.member_called(fraction, &[t, b])?;
                let (Some(top_made), Some(bottom_made)) = (
                    read(self, reader, top, &[made], number)?,
                    read(self, reader, bottom, &[made], Sort::Natural)?,
                ) else {
                    return Ok(false);
                };
                let expected = equal(
                    reader,
                    multiplied(&top_made, &b_read),
                    multiplied(&t_read, &bottom_made),
                );
                says(self, reader, result)? == Some(expected)
            }
            FractionLaw::OneSpelling => {
                let ([a_type, b_type, cross], [a, b, _]) = (types.as_slice(), values.as_slice())
                else {
                    return Ok(false);
                };
                let (a_type, b_type, cross, a, b) = (*a_type, *b_type, *cross, *a, *b);
                if !(self.converts_as_it_stands(a_type, of_type)?
                    && self.converts_as_it_stands(b_type, of_type)?)
                {
                    return Ok(false);
                }
                let (Some(top_a), Some(bottom_b), Some(top_b), Some(bottom_a)) = (
                    read(self, reader, top, &[a], number)?,
                    read(self, reader, bottom, &[b], Sort::Natural)?,
                    read(self, reader, top, &[b], number)?,
                    read(self, reader, bottom, &[a], Sort::Natural)?,
                ) else {
                    return Ok(false);
                };
                let expected = equal(
                    reader,
                    multiplied(&top_a, &bottom_b),
                    multiplied(&top_b, &bottom_a),
                );
                if says(self, reader, cross)? != Some(expected) {
                    return Ok(false);
                }
                let read = self.weak_head(result)?.as_it_stands();
                let Some(equality) = self.equality_read(read) else {
                    return Ok(false);
                };
                self.converts_as_it_stands(equality.of, of_type)?
                    && self.converts_as_it_stands(equality.left, a)?
                    && self.converts_as_it_stands(equality.right, b)?
            }
        })
    }

    // tidy(decides spine_step): a binding of a fraction type, no spine
    fn stated_fraction_function(
        &mut self,
        global: Global,
        function: Operation,
        of: Global,
    ) -> Result<bool, Wrong> {
        let fraction = of;
        let Some((_, _, _, signed)) = self.fraction_parts(fraction)? else {
            return Ok(false);
        };
        match function {
            Operation::Negation => return self.stated_negation(global, of),
            Operation::Difference if signed => return self.stated_difference(global, of),
            Operation::Inverse if signed => return self.stated_signed_inverse(global, of),
            Operation::Quotient if signed => return self.stated_signed_quotient(global, of),
            Operation::Sum
            | Operation::Difference
            | Operation::SignedDifference { .. }
            | Operation::Product { .. }
            | Operation::Half
            | Operation::Quotient
            | Operation::Remainder
            | Operation::FlooredQuotient
            | Operation::Modulo
            | Operation::Minimum
            | Operation::Maximum
            | Operation::Inverse
            | Operation::PowerOfTwo { .. }
            | Operation::QuotientCount
            | Operation::RemainderCount
            | Operation::LessOrEqual { .. }
            | Operation::Less => {}
        }
        let Some(count) = arity(function, signed) else {
            return Ok(false);
        };
        if telescope_count(self, global)? != count {
            return Ok(false);
        }
        let number = if signed { Sort::Integer } else { Sort::Natural };
        let mut reader = Reader::new(Some(global));
        // The difference of a type with no sign is given the proof that
        // its second value is below its first, a fact of the reading.
        let guarded = function == Operation::Difference;
        let count = if guarded { 2 } else { count as u32 };
        let Some((values, parts, opened)) =
            self.fraction_variables(&mut reader, global, of, count)?
        else {
            return Ok(false);
        };
        if guarded && !self.guard_said(&mut reader, global, &values)? {
            return Ok(false);
        }
        let Some(neutral) = opened.as_it_stands().neutral() else {
            return Ok(false);
        };
        let Some((called, operands)) = self.defined_call(&reader, neutral)? else {
            return Ok(false);
        };
        let [made_top, made_bottom] = operands[..] else {
            return Ok(false);
        };
        if !self.machine.same_global(called, fraction) {
            return Ok(false);
        }
        let (Ok(made_top), Ok(made_bottom)) = (
            self.read_number(&mut reader, made_top, number)?,
            self.read_number(&mut reader, made_bottom, Sort::Natural)?,
        ) else {
            return Ok(false);
        };
        let (expected_top, expected_bottom) = match function {
            Operation::Difference => {
                let ((top_x, bottom_x), (top_y, bottom_y)) = (&parts[0], &parts[1]);
                let mut top = multiplied(top_x, bottom_y);
                add(&mut top, multiplied(top_y, bottom_x), &Integer::from(-1));
                (top, multiplied(bottom_x, bottom_y))
            }
            Operation::Sum => {
                let ((top_x, bottom_x), (top_y, bottom_y)) = (&parts[0], &parts[1]);
                let mut top = multiplied(top_x, bottom_y);
                add(&mut top, multiplied(top_y, bottom_x), &Integer::ONE);
                (top, multiplied(bottom_x, bottom_y))
            }
            Operation::Half => {
                let (top_x, bottom_x) = &parts[0];
                let mut bottom = constant(Integer::ZERO);
                add(&mut bottom, bottom_x.clone(), &Integer::from(2));
                (top_x.clone(), bottom)
            }
            Operation::Product { .. } => {
                let ((top_x, bottom_x), (top_y, bottom_y)) = (&parts[0], &parts[1]);
                (multiplied(top_x, top_y), multiplied(bottom_x, bottom_y))
            }
            Operation::Quotient => {
                let ((top_x, bottom_x), (top_y, bottom_y)) = (&parts[0], &parts[1]);
                (multiplied(top_x, bottom_y), multiplied(bottom_x, top_y))
            }
            Operation::Inverse => {
                let (top_x, bottom_x) = &parts[0];
                (bottom_x.clone(), top_x.clone())
            }
            Operation::SignedDifference { .. }
            | Operation::Negation
            | Operation::Remainder
            | Operation::FlooredQuotient
            | Operation::Modulo
            | Operation::Minimum
            | Operation::Maximum
            | Operation::PowerOfTwo { .. }
            | Operation::QuotientCount
            | Operation::RemainderCount
            | Operation::LessOrEqual { .. }
            | Operation::Less => return Ok(false),
        };
        Ok(reader.form(made_top) == reader.form(expected_top)
            && reader.form(made_bottom) == reader.form(expected_bottom))
    }

    fn stated_fraction_order(
        &mut self,
        global: Global,
        strict: bool,
        of: Global,
    ) -> Result<bool, Wrong> {
        let mut reader = Reader::new(Some(global));
        if telescope_count(self, global)? != 2 {
            return Ok(false);
        }
        let Some((_, parts, opened)) = self.fraction_variables(&mut reader, global, of, 2)? else {
            return Ok(false);
        };
        let ((top_x, bottom_x), (top_y, bottom_y)) = (&parts[0], &parts[1]);
        let mut fact = multiplied(top_y, bottom_x);
        add(&mut fact, multiplied(top_x, bottom_y), &Integer::from(-1));
        if strict {
            add(&mut fact, constant(Integer::ONE), &Integer::from(-1));
        }
        let expected = reader.form(fact);
        Ok(match self.proposition(&mut reader, opened)? {
            Ok(said) => matches!(facts_of(said), Said::Facts(found) if found == [expected]),
            Err(Unread) => false,
        })
    }
}
