//! A declared function computed on literals by the equation of its
//! result (`language/values.md`, What the checker evaluates).
//!
//! **The rule.** A declared function has no body, and a call of it is a
//! head nothing opens (`Head::Member`). Where its result is a value and
//! an equation that names it, `(r: FixedInteger(s, w), same: P(r))`, and
//! `P(r)`, with `r` a new variable, comes to `Equal(T, number(r), n)` or
//! `Equal(T, n, number(r))`, where `number` is the number of an integer
//! of a fixed type (`natural` or `integer`, stated a `View`) and `n` is
//! a closed number, the call is `(k, p)`: `k` the integer of the type of
//! `r` whose number is `n`, where the type has one, and `p` a new
//! variable of the type `P(k)`, a proof, which nothing reads. The
//! number of an integer of a fixed type is one to one within its range,
//! so the equation names one value: the call computes to what the type
//! of the declared function already says it gives, and the rule trusts
//! nothing else of the library. Whatever the declared function is
//! called, this reads it by the shape of its type alone; the `fits` it
//! owes is a proof it was given, and a result outside the range of the
//! type leaves the call stuck.
//!
//! The arguments are read through the equation: where one is no
//! literal, `n` is not closed and the call stays as it is. So a sum, a
//! difference, a product, a quotient, a remainder and a conversion of
//! the fixed integers compute on literals. An equation that reads the
//! number modulo the size of the range of the type, as `pattern` reads
//! a signed value, names one value within the range too.
//!
//! **One side.** A result of two constructors of one field each, a
//! `Decision` or a checked form's `Result`, is the first side whose field
//! computes: a record whose equation names its value, or a proposition
//! the reading proves on closed numbers alone (or that computes to
//! `Unit`), its field then a new variable of the proposition. `Not(P)`
//! is proved where `P` is refuted, so on literals a decision is one side
//! or the other, with no rule of its own.
//!
//! **Where it is read.** A rule that compares reads it, as a rule of
//! computation is read (`computation.rs`): `Check::weak_head` asks it of
//! a call used whole, a rigid value, and of a value that waits on such a
//! call, through the projections and the `match` on it, and evaluation
//! alone does not. A call at its keys and then at the rest is one call.
//!
//! Time: the binders of the declared type, and the steps that read the
//! equation. Space: the values those make.

use luminus_terms::{Declaration, Known, NumberOf, Operation};

use crate::rules::check::Check;
use crate::rules::numbers::Numeric;
use crate::rules::run::{Part, Run, Wrong};
use crate::rules::value::{Elimination, Head, LiteralNode, Neutral, Value};

impl<'s, R: Run<'s>> Check<'s, R> {
    /// A value that waits on a call of a declared function whose result
    /// names its value, with the call computed and what waits on it
    /// eliminated again; none where it is no such value.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub(crate) fn equation_step(
        &mut self,
        neutral: Neutral<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        // The call at the bottom of the spine, and what waits on it.
        let mut eliminations = Vec::new();
        let mut at = neutral;
        // A declared member is called by an elimination of the member
        // alone, or stands at its arguments under what eliminates it.
        let (rigid, arguments) = loop {
            let node = self.state.region.neutrals[at.0];
            match (node.of, node.elimination, node.head) {
                (None, Some(elimination), Head::Member(rigid)) => {
                    match (self.state.region.rigids[rigid.0].arguments, elimination) {
                        (Some(arguments), _) => {
                            eliminations.push(elimination);
                            break (rigid, arguments);
                        }
                        (None, Elimination::Apply(arguments)) => break (rigid, arguments),
                        (None, _) => return Ok(None),
                    }
                }
                (Some(of), Some(elimination), _) => {
                    eliminations.push(elimination);
                    at = of;
                }
                _ => return Ok(None),
            }
        };
        let member = self.state.region.rigids[rigid.0];
        // A call at its keys and then at the rest is one call: the runs
        // of arguments that follow are taken while they are applications.
        let mut runs = vec![arguments];
        let computed = loop {
            if let Some(computed) = self.called_value(member, &runs)? {
                break computed;
            }
            match eliminations.last() {
                Some(Elimination::Apply(more)) => {
                    runs.push(*more);
                    eliminations.pop();
                }
                _ => return Ok(None),
            }
        };
        let mut value = computed;
        while let Some(elimination) = eliminations.pop() {
            value = self.state.eliminate_value(&self.run, value, elimination)?;
        }
        Ok(Some(value))
    }

    /// What a call of a declared function at its arguments is, where its
    /// result names its value (`named_by_equation`) or is one side of a
    /// decision or a checked form (`one_side`): a rigid value, as a call
    /// used whole is, or the bottom of a spine. None where it is no
    /// declared function, the arguments are not one for each binder, or
    /// the result names nothing.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn declared_value(
        &mut self,
        rigid: crate::rules::value::Rigid,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let member = self.state.region.rigids[rigid.0];
        let Some(arguments) = member.arguments else {
            return Ok(None);
        };
        self.called_value(member, &[arguments])
    }

    /// A declared member called on runs of arguments, computed as
    /// `declared_value` says.
    fn called_value(
        &mut self,
        member: crate::rules::value::RigidNode,
        runs: &[crate::rules::value::Arguments],
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        if !matches!(
            self.state
                .declaration(&self.run, member.global(), Part::Kind),
            Some(Declaration::External { .. })
        ) {
            return Ok(None);
        }
        match self.known_name(member.global()) {
            Some(Known::Layout) => return self.layout_call(member, runs),
            Some(Known::Rep { .. }) => return self.rep_call(member, runs),
            // In a run of the checker an allocation never fails.
            Some(Known::Allocates) if self.state.checker => {
                return self.allocated_call(member, runs);
            }
            // Its result is the float literal itself.
            Some(Known::FromBits { .. }) => return Ok(None),
            // `unpack(pack(x))` and `pack(unpack(x))` are `x`: the bits
            // are the same.
            Some(Known::Packing { packs, .. }) => {
                let [run] = runs else {
                    return Ok(None);
                };
                if run.count != 2 {
                    return Ok(None);
                }
                let item = self
                    .state
                    .region
                    .value(run.start + 1)
                    .ok_or(Wrong::Malformed)?;
                let Value::Rigid(rigid) = self.weak_head(item)? else {
                    return Ok(None);
                };
                let inner = self.state.region.rigids[rigid.0];
                let Some(given) = inner.arguments.filter(|given| given.count == 2) else {
                    return Ok(None);
                };
                return Ok(match self.known_name(inner.global()) {
                    Some(Known::Packing { packs: other, .. }) if other != packs => Some(
                        self.state
                            .region
                            .value(given.start + 1)
                            .ok_or(Wrong::Malformed)?,
                    ),
                    _ => None,
                });
            }
            // `outer` of the address of a field is the record's address.
            Some(Known::Outer) => {
                let [run] = runs else {
                    return Ok(None);
                };
                if run.count != 4 {
                    return Ok(None);
                }
                let field = self
                    .state
                    .region
                    .value(run.start + 2)
                    .ok_or(Wrong::Malformed)?;
                let field = self.weak_head(field)?;
                return Ok(self.address_of_field(field)?.map(|(record, _)| record));
            }
            _ => {}
        }
        let type_ = self.state.declared_type(&self.run, member.mention)?;
        let Value::FunctionType(closure) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        let given: u32 = runs.iter().map(|run| run.count).sum();
        if given != telescope.count() {
            return Ok(None);
        }
        for run in runs {
            for position in 0..run.count {
                let argument = self
                    .state
                    .region
                    .value(run.start + position)
                    .ok_or(Wrong::Malformed)?;
                self.give(&mut telescope, argument)?;
            }
        }
        let result = self.result(&telescope)?;
        match self.named_by_equation(result)? {
            Some(computed) => Ok(Some(computed)),
            None => self.one_side(result),
        }
    }

    /// The value of a result type `(r: FixedInteger(s, w), same: P(r))`
    /// whose equation names `r`, as the top of the module says.
    fn named_by_equation(
        &mut self,
        result: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let Value::TupleType(closure) = self.weak_head(result)? else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() != 2 {
            return self.named_by_constructor(closure);
        }
        let word_type = self.parameter(&telescope)?;
        let (signed, bits) = match self.numeric(word_type) {
            Ok(Numeric::Fixed {
                signed: Some(signed),
                bits: Some(bits),
            }) => (signed, bits),
            Ok(Numeric::Float { double: Some(_) }) => {
                return self.float_by_equation(closure, word_type);
            }
            // A sign or a width not known yet: a comparison that asked
            // waits on it.
            Err(crate::rules::run::Refusal::Stuck(unknown)) => {
                self.rule_waits.get_or_insert(unknown);
                return Ok(None);
            }
            Err(crate::rules::run::Refusal::Wrong(wrong)) => return Err(wrong),
            Ok(Numeric::Other) => return self.named_by_constructor(closure),
            // A number of a type whose sign, width or precision is open
            // is named by no constructor: the call stays as it is, and a
            // comparison that asked waits on an unknown the type holds.
            Ok(_) => {
                if let Some(unknown) = self.unknown_held(word_type)? {
                    self.rule_waits.get_or_insert(unknown);
                }
                return Ok(None);
            }
        };
        let variable = self.bind(&mut telescope)?;
        let equation = self.parameter(&telescope)?;
        let Some(equal) = self.equality(equation)? else {
            return Ok(None);
        };
        let (left, right) = (equal.left, equal.right);
        let (read, number) = match self.number_side(left, variable, bits)? {
            Some(read) => (read, right),
            None => match self.number_side(right, variable, bits)? {
                Some(read) => (read, left),
                None => return Ok(None),
            },
        };
        let Some((mut negative, mut magnitude)) = self.closed_integer(number)? else {
            // A number that waits on an unknown may be closed once it is
            // solved: a comparison that asked waits on it.
            if let Some(unknown) = self.unknown_held(number)? {
                self.rule_waits.get_or_insert(unknown);
            }
            return Ok(None);
        };
        // The number modulo the size of the range: within the range one
        // value has it, the number itself below half the size and that
        // less the size above.
        if read == Side::Modulo {
            use luminus_structures::natural;
            let size = natural::shifted_left(&[1], u64::from(bits));
            let half = natural::shifted_left(&[1], u64::from(bits - 1));
            if negative || !natural::compare(&magnitude, &size).is_lt() {
                return Ok(None);
            }
            if !natural::compare(&magnitude, &half).is_lt() {
                magnitude = natural::difference(&size, &magnitude).ok_or(Wrong::Malformed)?;
                negative = true;
            }
        }
        if !fits(signed, bits, negative, &magnitude) {
            return Ok(None);
        }
        let magnitude = self.state.region.magnitude(&magnitude);
        let word = self.state.region.literal(LiteralNode::Word {
            of: word_type,
            negative,
            magnitude,
        });
        // The proof is a new variable of the equation at the value.
        let mut at_value = self.telescope_of(closure)?;
        self.give(&mut at_value, word)?;
        let proof_type = self.parameter(&at_value)?;
        let proof = self.state.region.local(proof_type);
        let fields = self.state.run_of(&[word, proof]);
        Ok(Some(self.state.region.tuple(fields)))
    }

    /// A call of an allocator in a run of the checker
    /// (`language/values.md`, The checker's memory): it never fails, and
    /// gives its last field the second constructor at a new address and
    /// new tokens, of origin `Allocated`, and its other fields new tokens.
    /// No store is kept: what a cell holds is the content of its access,
    /// which each read and write takes as an argument, so a read names
    /// its value from it (`named_by_constructor`). Two allocations are
    /// two variables, never one value, whatever order they run in.
    fn allocated_call(
        &mut self,
        member: crate::rules::value::RigidNode,
        runs: &[crate::rules::value::Arguments],
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let type_ = self.state.declared_type(&self.run, member.mention)?;
        let Value::FunctionType(closure) = self.weak_head(type_)? else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        let given: u32 = runs.iter().map(|run| run.count).sum();
        if given != telescope.count() {
            return Ok(None);
        }
        for run in runs {
            for position in 0..run.count {
                let argument = self
                    .state
                    .region
                    .value(run.start + position)
                    .ok_or(Wrong::Malformed)?;
                self.give(&mut telescope, argument)?;
            }
        }
        let result = self.result(&telescope)?;
        let Value::TupleType(closure) = self.weak_head(result)? else {
            return Ok(None);
        };
        let mut fields = self.telescope_of(closure)?;
        let mut values = Vec::with_capacity(fields.count() as usize);
        while fields.given() + 1 < fields.count() {
            let type_ = self.parameter(&fields)?;
            let token = self.state.region.allocated(type_);
            self.give(&mut fields, token)?;
            values.push(token);
        }
        let made = self.parameter(&fields)?;
        let Value::Rigid(of) = self.weak_head(made)? else {
            return Ok(None);
        };
        let parameters = self.state.region.rigids[of.0]
            .arguments
            .unwrap_or(crate::rules::value::Arguments::NONE);
        if parameters.count != 1 {
            return Ok(None);
        }
        let held = self
            .state
            .region
            .value(parameters.start)
            .ok_or(Wrong::Malformed)?;
        let inside = match self.weak_head(held)? {
            Value::TupleType(closure) => {
                let mut parts = self.telescope_of(closure)?;
                let mut inside = Vec::with_capacity(parts.count() as usize);
                while parts.given() < parts.count() {
                    let type_ = self.parameter(&parts)?;
                    let part = self.state.region.allocated(type_);
                    self.give(&mut parts, part)?;
                    inside.push(part);
                }
                let inside = self.state.run_of(&inside);
                self.state.region.tuple(inside)
            }
            _ => self.state.region.allocated(held),
        };
        let arguments = self.state.run_of(&[held, inside]);
        let some = self.state.constructed(&self.run, of, 1, arguments)?;
        values.push(some);
        let values = self.state.run_of(&values);
        Ok(Some(self.state.region.tuple(values)))
    }

    /// The value of a result type `(r: T, same: P(r), ...)` whose
    /// equation names `r` through a constructor: `P(r)` comes to
    /// `Equal(C(.., r, ..), C(.., v, ..))`, one constructor on both sides,
    /// so `r` is `v` by its injectivity, as `read` names the value it
    /// gives by its content (`language/memory.md`, `Access`: reading is
    /// knowing). Each field after the first is a new variable of its
    /// type, a proof or a token, which nothing reads. None for any other
    /// result. O(the fields, and the weak heads of the two sides).
    fn named_by_constructor(
        &mut self,
        closure: crate::rules::value::Closure,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() < 2 {
            return Ok(None);
        }
        let variable = self.bind(&mut telescope)?;
        let equation = self.parameter(&telescope)?;
        let Some(equal) = self.equality(equation)? else {
            return Ok(None);
        };
        let side = |check: &mut Self, value| -> Result<Option<Written<R::Unknown>>, Wrong> {
            let head = check.weak_head(value)?;
            let Some((rigid, _)) = check.state.constructor_of(&check.run, head)? else {
                return Ok(None);
            };
            let given = rigid
                .arguments
                .unwrap_or(crate::rules::value::Arguments::NONE);
            let mut fields = Vec::with_capacity(given.count as usize);
            for position in 0..given.count {
                fields.push(
                    check
                        .state
                        .region
                        .value(given.start + position)
                        .ok_or(Wrong::Malformed)?,
                );
            }
            Ok(Some((rigid, fields)))
        };
        let (Some((left, written)), Some((right, values))) =
            (side(self, equal.left)?, side(self, equal.right)?)
        else {
            return Ok(None);
        };
        if !self.state.same_global(left.global(), right.global()) || written.len() != values.len() {
            return Ok(None);
        }
        let mut named = None;
        for (field, value) in written.iter().zip(&values) {
            if self.state.force(&self.run, *field)? == variable {
                named = Some(*value);
            }
        }
        let Some(value) = named else {
            return Ok(None);
        };
        let mut at_value = self.telescope_of(closure)?;
        self.give(&mut at_value, value)?;
        let mut fields = vec![value];
        while at_value.given() < at_value.count() {
            let type_ = self.parameter(&at_value)?;
            let field = self.state.region.local(type_);
            self.give(&mut at_value, field)?;
            fields.push(field);
        }
        let fields = self.state.run_of(&fields);
        Ok(Some(self.state.region.tuple(fields)))
    }

    /// The value of a result type `(r: Float(p), same: P(r))` whose
    /// equation names the bits of `r`: the float literal of those bits
    /// (`floats.rs`).
    fn float_by_equation(
        &mut self,
        closure: crate::rules::value::Closure,
        float_type: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let mut telescope = self.telescope_of(closure)?;
        let variable = self.bind(&mut telescope)?;
        let equation = self.parameter(&telescope)?;
        let Some(equal) = self.equality(equation)? else {
            return Ok(None);
        };
        let (from_bits, number) = match self.reads_bits_of(equal.left, variable)? {
            Some(from_bits) => (from_bits, equal.right),
            None => match self.reads_bits_of(equal.right, variable)? {
                Some(from_bits) => (from_bits, equal.left),
                None => return Ok(None),
            },
        };
        let Some((false, magnitude)) = self.closed_integer(number)? else {
            if let Some(unknown) = self.unknown_held(number)? {
                self.rule_waits.get_or_insert(unknown);
            }
            return Ok(None);
        };
        let Value::Rigid(float) = self.weak_head(float_type)? else {
            return Ok(None);
        };
        let given = self.state.region.rigids[float.0]
            .arguments
            .unwrap_or(crate::rules::value::Arguments::NONE);
        let precision = self
            .state
            .region
            .value(given.start)
            .ok_or(Wrong::Malformed)?;
        let Some(literal) = self.float_of_bits(from_bits, precision, &magnitude)? else {
            return Ok(None);
        };
        let mut at_value = self.telescope_of(closure)?;
        self.give(&mut at_value, literal)?;
        let proof_type = self.parameter(&at_value)?;
        let proof = self.state.region.local(proof_type);
        let fields = self.state.run_of(&[literal, proof]);
        Ok(Some(self.state.region.tuple(fields)))
    }

    /// The value of a result type of two constructors of one field each,
    /// `Decision(P)` or a checked form's `Result(T, E)`: the first whose
    /// field computes, a record whose equation names its value
    /// (`named_by_equation`), or a proposition proved on closed numbers
    /// alone (`proved_closed`), with its field that value or a new
    /// variable of the proposition, a proof nothing reads. `Not(P)` is
    /// proved where `P` is refuted, so a decision on literals is one side
    /// or the other. O(the fields, each a reading with no hypothesis).
    fn one_side(&mut self, result: Value<R::Unknown>) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let Value::Rigid(of) = self.weak_head(result)? else {
            return Ok(None);
        };
        let former = self.state.region.rigids[of.0];
        let constructors = self.state.constructor_mentions(&self.run, former.mention);
        if constructors.len() != 2 {
            return Ok(None);
        }
        let parameters = self.state.parameters(&self.run, former.global())?;
        for (number, constructor) in constructors.into_iter().enumerate() {
            let (Some(telescope), _) = self.fields_of(former, constructor)? else {
                return Ok(None);
            };
            if telescope.count() != parameters + 1 {
                return Ok(None);
            }
            let field = self.parameter(&telescope)?;
            let value = match self.named_by_equation(field)? {
                Some(value) => value,
                None => {
                    if !self.proved_closed(field)? {
                        continue;
                    }
                    self.state.region.local(field)
                }
            };
            let given = former
                .arguments
                .unwrap_or(crate::rules::value::Arguments::NONE);
            let mut arguments = Vec::with_capacity(parameters as usize + 1);
            for position in 0..parameters {
                arguments.push(
                    self.state
                        .region
                        .value(given.start + position)
                        .ok_or(Wrong::Malformed)?,
                );
            }
            arguments.push(value);
            let arguments = self.state.run_of(&arguments);
            return Ok(Some(
                self.state.constructed(&self.run, of, number, arguments)?,
            ));
        }
        Ok(None)
    }

    /// Whether a proposition holds on closed values alone: it computes
    /// to `Unit`; it is an `Equal` whose row is `Unit`, or the negation
    /// of one `refuted_closed` refutes, as two constructors written out;
    /// it is a tuple of such, each under the fields before it; or the
    /// reading of it with no hypothesis has no unknown and what it says,
    /// negated, cannot hold. A proposition that reads a number not closed
    /// is not proved here. O(the fields, each a row or a reading).
    fn proved_closed(&mut self, proposition: Value<R::Unknown>) -> Result<bool, Wrong> {
        self.nested(|check| check.proved_closed_here(proposition))
    }

    fn proved_closed_here(&mut self, proposition: Value<R::Unknown>) -> Result<bool, Wrong> {
        let known = |check: &mut Self,
                     row: Option<crate::rules::equality::Row<R::Unknown>>,
                     wanted| {
            Ok::<_, Wrong>(match row {
                Some(crate::rules::equality::Row::Type(type_)) => match check.weak_head(type_)? {
                    Value::Rigid(rigid) => {
                        let node = check.state.region.rigids[rigid.0];
                        check.known_name(node.global()) == Some(wanted)
                    }
                    _ => false,
                },
                _ => false,
            })
        };
        match self.weak_head(proposition)? {
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                if matches!(self.known_name(node.global()), Some(Known::Unit)) {
                    return Ok(true);
                }
                if let Some(equal) = self.equality(proposition)? {
                    let row = self.row(equal)?;
                    if known(self, row, Known::Unit)? {
                        return Ok(true);
                    }
                }
            }
            Value::TupleType(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                while telescope.given() < telescope.count() {
                    let field = self.parameter(&telescope)?;
                    if !self.proved_closed(field)? {
                        return Ok(false);
                    }
                    self.bind(&mut telescope)?;
                }
                return Ok(true);
            }
            // `Not(P)`: a function of one binder to `Empty`.
            Value::FunctionType(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                if telescope.count() == 1 {
                    let negated = self.parameter(&telescope)?;
                    self.bind(&mut telescope)?;
                    let result = self.result(&telescope)?;
                    let empty = match self.weak_head(result)? {
                        Value::Rigid(rigid) => {
                            let node = self.state.region.rigids[rigid.0];
                            self.known_name(node.global()) == Some(Known::Empty)
                        }
                        _ => false,
                    };
                    if empty && self.refuted_closed(negated)? {
                        return Ok(true);
                    }
                }
            }
            _ => {}
        }
        let Some(reading) = self.read_hole(&[], proposition)? else {
            return Ok(false);
        };
        Ok(reading.problem.unknowns == 0 && !reading.problem.holds(&[]))
    }

    /// Whether a proposition fails on closed values alone: it is
    /// `Empty`, an `Equal` whose row is `Empty`, the negation of one
    /// `proved_closed` proves, a tuple with such a field, or the reading
    /// of it with no hypothesis has no unknown and what it says, negated,
    /// holds. O(the fields, each a row or a reading).
    fn refuted_closed(&mut self, proposition: Value<R::Unknown>) -> Result<bool, Wrong> {
        self.nested(|check| check.refuted_closed_here(proposition))
    }

    fn refuted_closed_here(&mut self, proposition: Value<R::Unknown>) -> Result<bool, Wrong> {
        match self.weak_head(proposition)? {
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                if matches!(self.known_name(node.global()), Some(Known::Empty)) {
                    return Ok(true);
                }
                if let Some(equal) = self.equality(proposition)?
                    && let Some(crate::rules::equality::Row::Type(type_)) = self.row(equal)?
                    && let Value::Rigid(row) = self.weak_head(type_)?
                {
                    let row = self.state.region.rigids[row.0];
                    if self.known_name(row.global()) == Some(Known::Empty) {
                        return Ok(true);
                    }
                }
            }
            Value::TupleType(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                while telescope.given() < telescope.count() {
                    let field = self.parameter(&telescope)?;
                    if self.refuted_closed(field)? {
                        return Ok(true);
                    }
                    self.bind(&mut telescope)?;
                }
                return Ok(false);
            }
            Value::FunctionType(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                if telescope.count() == 1 {
                    let negated = self.parameter(&telescope)?;
                    self.bind(&mut telescope)?;
                    let result = self.result(&telescope)?;
                    if let Value::Rigid(rigid) = self.weak_head(result)? {
                        let node = self.state.region.rigids[rigid.0];
                        if self.known_name(node.global()) == Some(Known::Empty) {
                            return self.proved_closed(negated);
                        }
                    }
                }
            }
            _ => {}
        }
        let Some(reading) = self.read_hole(&[], proposition)? else {
            return Ok(false);
        };
        Ok(reading.problem.unknowns == 0 && reading.problem.holds(&[]))
    }

    /// How one side of an equation reads the number of a variable of a
    /// fixed integer type of `bits` bits: as it is (`natural` or
    /// `integer` of it), or modulo the size of the range of the type, as
    /// `pattern` reads a signed value. Each step the side opens to is
    /// looked at, so `pattern(r)` is read through its definition. None
    /// for a side that reads it neither way. O(the steps opened).
    fn number_side(
        &mut self,
        side: Value<R::Unknown>,
        variable: Value<R::Unknown>,
        bits: u32,
    ) -> Result<Option<Side>, Wrong> {
        let mut at = side;
        loop {
            self.state.step()?;
            if self.reads_number_of(at, variable)? {
                return Ok(Some(Side::Number));
            }
            if self.modulo_of_number(at, variable, bits)? {
                return Ok(Some(Side::Modulo));
            }
            let forced = self.state.force(&self.run, at)?;
            match self.opened_value(forced)? {
                Some(next) => at = next,
                None => return Ok(None),
            }
        }
    }

    /// Whether a value is `modulo` of the number of a variable by the
    /// size of the range of its type, two to the `bits`: a call of the
    /// member stated to be `Modulo`.
    fn modulo_of_number(
        &mut self,
        value: Value<R::Unknown>,
        variable: Value<R::Unknown>,
        bits: u32,
    ) -> Result<bool, Wrong> {
        let Value::Neutral(neutral) = self.state.force(&self.run, value)? else {
            return Ok(false);
        };
        let node = self.state.region.neutrals[neutral.0];
        let (Head::Definition(mention), Some(of), Some(Elimination::Apply(arguments))) =
            (node.head, node.of, node.elimination)
        else {
            return Ok(false);
        };
        let global = mention.global();
        let below = self.state.region.neutrals[of.0];
        if below.of.is_some() || below.elimination.is_some() || arguments.count != 2 {
            return Ok(false);
        }
        if !matches!(
            self.operation_of(global)?,
            Some((Operation::Modulo, Some(Known::Integer { .. })))
        ) {
            return Ok(false);
        }
        let operand = |check: &Self, at: u32| {
            check
                .state
                .region
                .value(arguments.start + at)
                .ok_or(Wrong::Malformed)
        };
        let (read, by) = (operand(self, 0)?, operand(self, 1)?);
        if !self.reads_number_of(read, variable)? {
            return Ok(false);
        }
        let size = luminus_structures::natural::shifted_left(&[1], u64::from(bits));
        Ok(matches!(
            self.closed_integer(by)?,
            Some((false, magnitude)) if luminus_structures::natural::compare(&magnitude, &size).is_eq()
        ))
    }

    /// Whether a value is the number of a variable of a fixed integer
    /// type: `natural` or `integer` of it.
    pub(crate) fn reads_number_of(
        &mut self,
        value: Value<R::Unknown>,
        variable: Value<R::Unknown>,
    ) -> Result<bool, Wrong> {
        let Value::Neutral(neutral) = self.state.force(&self.run, value)? else {
            return Ok(false);
        };
        let node = self.state.region.neutrals[neutral.0];
        let (None, Some(Elimination::Apply(arguments)), Head::Member(rigid)) =
            (node.of, node.elimination, node.head)
        else {
            return Ok(false);
        };
        let global = self.state.region.rigids[rigid.0].global();
        if !matches!(
            self.known_name(global),
            Some(Known::NumberOf {
                number: NumberOf::Natural { .. } | NumberOf::Integer { .. },
                ..
            })
        ) || arguments.count == 0
        {
            return Ok(false);
        }
        let read = self
            .state
            .region
            .value(arguments.start + arguments.count - 1)
            .ok_or(Wrong::Malformed)?;
        Ok(self.state.force(&self.run, read)? == variable)
    }
}

/// Whether an integer is within the range of a fixed sign and width:
/// from zero to below `2^bits` unsigned, and from `-2^(bits-1)` to below
/// `2^(bits-1)` signed. O(the words).
fn fits(signed: bool, bits: u32, negative: bool, magnitude: &[u32]) -> bool {
    use luminus_structures::natural;
    let width = if signed { bits - 1 } else { bits };
    let limit = natural::shifted_left(&[1], u64::from(width));
    match (signed, negative) {
        (false, true) => false,
        (_, false) => natural::compare(magnitude, &limit).is_lt(),
        (true, true) => natural::compare(magnitude, &limit).is_le(),
    }
}

/// A value written with a constructor, and its arguments.
type Written<U> = (crate::rules::value::RigidNode, Vec<Value<U>>);

/// How an equation reads the number of the value it names.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Side {
    /// As it is.
    Number,
    /// Modulo the size of the range of its type.
    Modulo,
}
