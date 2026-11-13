//! How a hole of decided arithmetic is read into a problem
//! (`language/proofs.md`, Decided arithmetic: Goals, Terms, The problem).
//! It is one text, run by an elaborator to search and by the kernel to
//! check: both read the same goal and the same hypotheses into the same
//! problem, its unknowns numbered in the order they are met, so a
//! certificate found over one refutes the other.
//!
//! **A proposition** is read by its head as it stands, before it is
//! computed: `m <= n` at the `Natural` (the member stated `LessOrEqual`)
//! is the fact `n - m >= 0`, an `Equal` at the `Natural` or the `Integer`
//! two facts, `Empty` a fact below zero. A function type whose binders
//! are facts is a guarded fact, its result the terms; to `Empty` it is
//! the negation, and a negation of one `Equal` a difference. Where the
//! head is none of those it is opened one step and read again, so
//! `a < b` is read through its definition as `.Successor(a) <= b`, and
//! `Not(P)` as the function type it is. A proposition that comes to none
//! states nothing.
//!
//! **A number** is read the same way into a polynomial over atoms: a
//! closed number is its value, `.Successor` one more, the sum and the
//! signed difference their parts, `.NonNegative(n)` the `n` and
//! `.Negative(p)` `-1 - p`, a product the product of its two
//! polynomials, multiplied out. `truncated_difference(a, b)` is an
//! unknown `d` with two guarded facts, `d = a - b` where `a >= b` and
//! `d = 0` where `a < b`; `half(n)` an unknown `h` with `2h <= n <= 2h +
//! 1`, and two calls on the same polynomials are one unknown. Anything
//! else is opened one step; where it is stuck it is an atom, the value as
//! it was met, and two atoms are one where they convert as they stand.
//! An atom of the `Natural` is an unknown, one of the `Integer` two,
//! `u - v`. A monomial of two unknowns or more is an unknown of its own,
//! the same for the same factors.
//!
//! A value that meets an unknown of whoever runs the rules is not read:
//! the hypothesis that holds it states nothing (`Unread`), so what is
//! read never waits.
//!
//! Time: O(the heads read), each atom compared with the atoms of its
//! sort met before, and a product O(the monomials of one times those of
//! the other). Space: the problem and the atoms.

use std::collections::HashMap;

use luminus_structures::Integer;
use luminus_terms::arithmetic::{Form, Guarded, Problem};
use luminus_terms::{Computed, Interpreted, Known};

use crate::rules::check::Check;
use crate::rules::run::{Conversion, Run, Wrong};
use crate::rules::value::{Elimination, Global, Head, Value};

/// What each unknown of the problem stands for.
#[derive(Clone, Debug)]
pub enum StandsFor<U> {
    /// An atom of the `Natural`.
    Natural(Value<U>),
    /// The part above zero of an atom of the `Integer`, `u` of `u - v`.
    Above(Value<U>),
    /// The part below zero, `v` of `u - v`.
    Below(Value<U>),
    /// What a call of `truncated_difference` or of `half` stands for.
    Made,
    /// A product of other unknowns, each once for each time it is a
    /// factor.
    Product(Vec<u32>),
}

/// Where a fact, a difference or a guarded fact of the problem was read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Source {
    /// The hypothesis at that place of the list.
    Hypothesis(usize),
    /// The goal, or a binder of its function type.
    Goal,
    /// What a call the problem reads states of the unknown it makes.
    Made,
}

/// A hole read: the problem, where each of its statements comes from,
/// and what each unknown stands for.
#[derive(Debug)]
pub struct Reading<U> {
    pub problem: Problem,
    pub facts: Vec<Source>,
    pub differences: Vec<Source>,
    pub guarded: Vec<Source>,
    pub unknowns: Vec<StandsFor<U>>,
}

/// What the reading of a value met: an unknown of whoever runs the
/// rules, so the value is not read.
pub(crate) struct Unread;

/// The two sorts a number is read at.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Sort {
    Natural,
    Integer,
}

/// A polynomial: a coefficient for each product of unknowns, sorted;
/// the empty product is the constant.
type Polynomial = HashMap<Vec<u32>, Integer>;

/// What a proposition says.
enum Said {
    /// Each form is at least zero.
    Facts(Vec<Form>),
    /// The form is not zero.
    Difference(Form),
    /// Where the guards are at least zero, so are the terms.
    Guarded(Guarded),
    /// It does not hold.
    Empty,
    /// It holds, whatever the numbers are.
    Holds,
    /// Each of these holds: the fields of a record of propositions.
    All(Vec<Said>),
    /// It says nothing the problem reads.
    Nothing,
}

/// A call of a function of the `Integer` read by its rule, and its
/// operands.
type InterpretedCall<U> = (Interpreted, Vec<Value<U>>);

/// A function type opened: the type of each binder, under a new
/// variable for those before it, and the result.
struct Opened<U> {
    binders: Vec<Value<U>>,
    result: Value<U>,
}

/// The state of one reading.
struct Reader<U> {
    problem: Problem,
    facts: Vec<Source>,
    differences: Vec<Source>,
    guarded: Vec<Source>,
    unknowns: Vec<StandsFor<U>>,
    /// The atoms met, each with its sort and its first unknown.
    atoms: Vec<(Value<U>, Sort, u32)>,
    products: HashMap<Vec<u32>, u32>,
    /// The calls read as unknowns: which call, and its operands.
    made: HashMap<(u8, Vec<Form>), u32>,
    /// Where what is read now comes from.
    source: Source,
    /// A member that is not read by its rule: the one whose statement
    /// is checked (`stated_interpreted`).
    excluded: Option<Global>,
}

impl<U: Copy> Reader<U> {
    fn new(excluded: Option<Global>) -> Self {
        Self {
            problem: Problem::default(),
            facts: Vec::new(),
            differences: Vec::new(),
            guarded: Vec::new(),
            unknowns: Vec::new(),
            atoms: Vec::new(),
            products: HashMap::new(),
            made: HashMap::new(),
            source: Source::Goal,
            excluded,
        }
    }
}

impl<U: Copy> Reader<U> {
    fn new_unknown(&mut self, stands_for: StandsFor<U>) -> u32 {
        let unknown = self.problem.unknowns;
        self.problem.unknowns += 1;
        self.unknowns.push(stands_for);
        unknown
    }

    fn fact(&mut self, form: Form) {
        self.problem.facts.push(form);
        self.facts.push(self.source);
    }

    /// States what a proposition says. The fields of a record of
    /// records are taken from a stack of their own, so a record nested
    /// deep nests nothing here.
    fn say(&mut self, said: Said) {
        let mut work = vec![said];
        while let Some(said) = work.pop() {
            match said {
                Said::Facts(forms) => {
                    for form in forms {
                        self.fact(form);
                    }
                }
                Said::Difference(form) => {
                    self.problem.differences.push(form);
                    self.differences.push(self.source);
                }
                Said::Guarded(guarded) => self.guarded_fact(guarded),
                Said::Empty => self.fact(Form::constant(Integer::from(-1))),
                Said::All(each) => work.extend(each.into_iter().rev()),
                Said::Holds | Said::Nothing => {}
            }
        }
    }

    /// States a guarded fact. A guard with no unknown is decided as it is
    /// read: one that holds is no guard, and one that fails makes the
    /// whole say nothing, so a reading does not depend on whether a
    /// closed number was computed before it.
    fn guarded_fact(&mut self, guarded: Guarded) {
        let mut guards = Vec::with_capacity(guarded.guards.len());
        for guard in guarded.guards {
            if !guard.is_constant() {
                guards.push(guard);
            } else if guard.constant.is_negative() {
                return;
            }
        }
        if guards.is_empty() {
            for term in guarded.terms {
                self.fact(term);
            }
            return;
        }
        self.problem.guarded.push(Guarded {
            guards,
            terms: guarded.terms,
        });
        self.guarded.push(self.source);
    }

    /// The form of a polynomial: each product of two unknowns or more
    /// an unknown of its own.
    fn form(&mut self, polynomial: Polynomial) -> Form {
        let mut entries: Vec<(Vec<u32>, Integer)> = polynomial.into_iter().collect();
        entries.sort();
        let mut constant = Integer::ZERO;
        let mut terms = Vec::with_capacity(entries.len());
        for (product, coefficient) in entries {
            match product.as_slice() {
                [] => constant = coefficient,
                [unknown] => terms.push((*unknown, coefficient)),
                _ => {
                    let unknown = match self.products.get(&product) {
                        Some(unknown) => *unknown,
                        None => {
                            let unknown = self.new_unknown(StandsFor::Product(product.clone()));
                            self.products.insert(product, unknown);
                            unknown
                        }
                    };
                    terms.push((unknown, coefficient));
                }
            }
        }
        Form::of(constant, terms)
    }
}

fn constant(value: Integer) -> Polynomial {
    let mut polynomial = Polynomial::new();
    if !value.is_zero() {
        polynomial.insert(Vec::new(), value);
    }
    polynomial
}

fn single(unknown: u32) -> Polynomial {
    let mut polynomial = Polynomial::new();
    polynomial.insert(vec![unknown], Integer::ONE);
    polynomial
}

fn add(polynomial: &mut Polynomial, other: Polynomial, times: &Integer) {
    for (product, coefficient) in other {
        let sum = polynomial.get(&product).map_or_else(
            || coefficient.times(times),
            |known| known.plus(&coefficient.times(times)),
        );
        if sum.is_zero() {
            polynomial.remove(&product);
        } else {
            polynomial.insert(product, sum);
        }
    }
}

fn multiplied(left: &Polynomial, right: &Polynomial) -> Polynomial {
    let mut product = Polynomial::new();
    for (one, of_one) in left {
        for (other, of_other) in right {
            let mut factors = one.clone();
            factors.extend_from_slice(other);
            factors.sort_unstable();
            let mut term = Polynomial::new();
            term.insert(factors, of_one.times(of_other));
            add(&mut product, term, &Integer::ONE);
        }
    }
    product
}

/// The tags of the calls read as unknowns.
const TRUNCATED: u8 = 0;
const HALF: u8 = 1;

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Reads a hole: the types of its hypotheses, in order, then its goal,
    /// negated. None where the goal is no goal form, or meets an unknown.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn read_hole(
        &mut self,
        hypotheses: &[Value<R::Unknown>],
        goal: Value<R::Unknown>,
    ) -> Result<Option<Reading<R::Unknown>>, Wrong> {
        let mut reader = Reader::new(None);
        for (place, hypothesis) in hypotheses.iter().enumerate() {
            reader.source = Source::Hypothesis(place);
            let said = self.proposition(&mut reader, *hypothesis)?;
            if let Ok(said) = said {
                reader.say(said);
            }
        }
        reader.source = Source::Goal;
        // The binders of a goal of function type are hypotheses read
        // after every other, and its result is the goal.
        let mut goal = goal;
        while let Some(Opened { binders, result }) = self.goal_function(goal)? {
            for binder in binders {
                match self.proposition(&mut reader, binder)? {
                    Ok(said) => reader.say(said),
                    Err(Unread) => return Ok(None),
                }
            }
            goal = result;
        }
        let said = match self.proposition(&mut reader, goal)? {
            Ok(said) => facts_of(said),
            Err(Unread) => return Ok(None),
        };
        match said {
            Said::Facts(forms) => match forms.as_slice() {
                [form] => reader.fact(negation(form)),
                [one, other] if *other == one.negated() => {
                    reader.say(Said::Difference(one.clone()))
                }
                _ => reader.say(Said::Guarded(Guarded {
                    guards: forms,
                    terms: vec![Form::constant(Integer::from(-1))],
                })),
            },
            Said::Empty => {}
            Said::Difference(_) | Said::Guarded(_) | Said::All(_) | Said::Holds | Said::Nothing => {
                return Ok(None);
            }
        }
        Ok(Some(Reading {
            problem: reader.problem,
            facts: reader.facts,
            differences: reader.differences,
            guarded: reader.guarded,
            unknowns: reader.unknowns,
        }))
    }

    /// Whether a type is a goal the checker decides, as it stands.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn is_decided_goal(&mut self, goal: Value<R::Unknown>) -> Result<bool, Wrong> {
        Ok(self.read_hole(&[], goal)?.is_some())
    }

    /// The binders and the result of a goal that is a function type to a
    /// goal, each binder a new variable. None for any other type.
    fn goal_function(
        &mut self,
        goal: Value<R::Unknown>,
    ) -> Result<Option<Opened<R::Unknown>>, Wrong> {
        let mut value = self.state.force(&self.run, goal)?;
        loop {
            if self.state.flexible(value).is_some() {
                return Ok(None);
            }
            if let Value::FunctionType(closure) = value {
                let mut telescope = self.telescope_of(closure)?;
                let mut binders = Vec::with_capacity(telescope.count() as usize);
                for _ in 0..telescope.count() {
                    binders.push(self.parameter(&telescope)?);
                    self.bind(&mut telescope)?;
                }
                let result = self.result(&telescope)?;
                return Ok(Some(Opened { binders, result }));
            }
            if self.goal_head(value)? {
                return Ok(None);
            }
            match self.opened_value(value)? {
                Some(next) => value = self.state.force(&self.run, next)?,
                None => return Ok(None),
            }
        }
    }

    /// Whether a value, as it stands, has the head of a goal form.
    fn goal_head(&mut self, value: Value<R::Unknown>) -> Result<bool, Wrong> {
        if let Value::Neutral(neutral) = value
            && let Some(call) = self.state.computed_call(&self.run, neutral)
        {
            return Ok(matches!(call.computed, Computed::LessOrEqual { .. }));
        }
        if let Value::Rigid(rigid) = value {
            let node = self.state.region.rigids[rigid.0];
            return Ok(matches!(
                self.known_name(node.global),
                Some(Known::Equal { .. } | Known::Empty)
            ));
        }
        Ok(false)
    }

    /// What a proposition says, read by its head.
    fn proposition(
        &mut self,
        reader: &mut Reader<R::Unknown>,
        type_: Value<R::Unknown>,
    ) -> Result<Result<Said, Unread>, Wrong> {
        let mut value = self.state.force(&self.run, type_)?;
        loop {
            self.state.step()?;
            if self.state.flexible(value).is_some() {
                return Ok(Err(Unread));
            }
            match value {
                Value::Neutral(neutral) => {
                    if let Some(call) = self.state.computed_call(&self.run, neutral)
                        && matches!(call.computed, Computed::LessOrEqual { .. })
                    {
                        let (low, high) =
                            (self.state.operand(&call, 0)?, self.state.operand(&call, 1)?);
                        let low = match self.read_number(reader, low, Sort::Natural)? {
                            Ok(low) => low,
                            Err(unread) => return Ok(Err(unread)),
                        };
                        let mut high = match self.read_number(reader, high, Sort::Natural)? {
                            Ok(high) => high,
                            Err(unread) => return Ok(Err(unread)),
                        };
                        add(&mut high, low, &Integer::from(-1));
                        return Ok(Ok(Said::Facts(vec![reader.form(high)])));
                    }
                    if let Some((Interpreted::LessOrEqual, operands)) =
                        self.interpreted_call(reader, neutral)?
                    {
                        let low = match self.read_number(reader, operands[0], Sort::Integer)? {
                            Ok(low) => low,
                            Err(unread) => return Ok(Err(unread)),
                        };
                        let mut high = match self.read_number(reader, operands[1], Sort::Integer)? {
                            Ok(high) => high,
                            Err(unread) => return Ok(Err(unread)),
                        };
                        add(&mut high, low, &Integer::from(-1));
                        return Ok(Ok(Said::Facts(vec![reader.form(high)])));
                    }
                }
                Value::Rigid(rigid) => {
                    let node = self.state.region.rigids[rigid.0];
                    match self.known_name(node.global) {
                        Some(Known::Empty) => return Ok(Ok(Said::Empty)),
                        Some(Known::Unit) => return Ok(Ok(Said::Holds)),
                        Some(Known::Equal { .. }) => return self.equation(reader, value),
                        _ => {}
                    }
                }
                Value::FunctionType(closure) => return self.guarded_fact(reader, closure),
                _ => {}
            }
            if matches!(value, Value::TupleType(_) | Value::Rigid(_))
                && let Some(record) = self.record(value)?
                && let Some(mut telescope) = record.telescope
            {
                return self.read_fields(reader, &mut telescope);
            }
            match self.opened_value(value)? {
                Some(next) => value = self.state.force(&self.run, next)?,
                None => return Ok(Ok(Said::Nothing)),
            }
        }
    }

    /// What the fields of a record of propositions say, each under a new
    /// variable for those before it: all of it.
    fn read_fields(
        &mut self,
        reader: &mut Reader<R::Unknown>,
        telescope: &mut crate::rules::typing::Telescope,
    ) -> Result<Result<Said, Unread>, Wrong> {
        let mut each = Vec::new();
        while telescope.given() < telescope.count() {
            let field = self.parameter(telescope)?;
            match self.nested(|check| check.proposition(reader, field))? {
                Ok(said) => each.push(said),
                Err(unread) => return Ok(Err(unread)),
            }
            self.bind(telescope)?;
        }
        Ok(Ok(Said::All(each)))
    }

    /// What an `Equal` says: two facts at the `Natural` or the
    /// `Integer`, and nothing at any other type.
    fn equation(
        &mut self,
        reader: &mut Reader<R::Unknown>,
        type_: Value<R::Unknown>,
    ) -> Result<Result<Said, Unread>, Wrong> {
        let Some(equality) = self.equality(type_)? else {
            return Ok(Ok(Said::Nothing));
        };
        let of = self.weak_head(equality.of)?;
        if self.state.flexible(of).is_some() {
            return Ok(Err(Unread));
        }
        let sort = match self.known_head(of)? {
            Some(Known::Natural) => Sort::Natural,
            Some(Known::Integer { .. }) => Sort::Integer,
            _ => return Ok(Ok(Said::Nothing)),
        };
        let mut left = match self.read_number(reader, equality.left, sort)? {
            Ok(left) => left,
            Err(unread) => return Ok(Err(unread)),
        };
        let right = match self.read_number(reader, equality.right, sort)? {
            Ok(right) => right,
            Err(unread) => return Ok(Err(unread)),
        };
        add(&mut left, right, &Integer::from(-1));
        let form = reader.form(left);
        Ok(Ok(Said::Facts(vec![form.negated(), form])))
    }

    /// What a function type says: where its binders are facts, a guarded
    /// fact whose terms are what its result says; to `Empty` from one
    /// fact, that fact's negation, and from one `Equal`, a difference.
    fn guarded_fact(
        &mut self,
        reader: &mut Reader<R::Unknown>,
        closure: crate::rules::value::Closure,
    ) -> Result<Result<Said, Unread>, Wrong> {
        let mut telescope = self.telescope_of(closure)?;
        let mut guards = Vec::new();
        let mut differences = Vec::new();
        for _ in 0..telescope.count() {
            let binder = self.parameter(&telescope)?;
            match self
                .nested(|check| check.proposition(reader, binder))?
                .map(facts_of)
            {
                Ok(Said::Facts(forms)) => guards.extend(forms),
                Ok(Said::Difference(form)) => differences.push(form),
                Ok(_) => return Ok(Ok(Said::Nothing)),
                Err(unread) => return Ok(Err(unread)),
            }
            self.bind(&mut telescope)?;
        }
        let result = self.result(&telescope)?;
        let said = match self.nested(|check| check.proposition(reader, result))? {
            Ok(said) => facts_of(said),
            Err(unread) => return Ok(Err(unread)),
        };
        Ok(Ok(
            match (said, guards.as_slice(), differences.as_slice()) {
                // A negation of a negation of a difference.
                (Said::Empty, [], [difference]) => {
                    Said::Facts(vec![difference.clone(), difference.negated()])
                }
                (_, _, [_, ..]) => Said::Nothing,
                (Said::Empty, [fact], []) => Said::Facts(vec![negation(fact)]),
                (Said::Empty, [one, other], []) if *other == one.negated() => {
                    Said::Difference(one.clone())
                }
                (Said::Empty, [], []) => Said::Empty,
                (Said::Empty, _, []) => Said::Guarded(Guarded {
                    guards,
                    terms: vec![Form::constant(Integer::from(-1))],
                }),
                (Said::Facts(terms), [], []) => Said::Facts(terms),
                (Said::Facts(terms), _, []) => Said::Guarded(Guarded { guards, terms }),
                _ => Said::Nothing,
            },
        ))
    }

    /// A call, with every operand, of a member stated to be a function
    /// of the `Integer` read by its rule, but the member whose statement
    /// is checked. O(1).
    fn interpreted_call(
        &mut self,
        reader: &Reader<R::Unknown>,
        neutral: crate::rules::value::Neutral<R::Unknown>,
    ) -> Result<Option<InterpretedCall<R::Unknown>>, Wrong> {
        let node = self.state.region.neutrals[neutral.0];
        let Some(Elimination::Apply(arguments)) = node.elimination else {
            return Ok(None);
        };
        let global = match (node.head, node.of) {
            (Head::Definition { global, .. }, Some(of)) => {
                let below = self.state.region.neutrals[of.0];
                if below.of.is_some() || below.elimination.is_some() {
                    return Ok(None);
                }
                global
            }
            _ => return Ok(None),
        };
        if reader
            .excluded
            .is_some_and(|excluded| self.state.same_global(excluded, global))
        {
            return Ok(None);
        }
        let Some(Known::Interpreted { function, .. }) = self.known_name(global) else {
            return Ok(None);
        };
        if arguments.count != arity(function) {
            return Ok(None);
        }
        let operands = (0..arguments.count)
            .map(|position| {
                self.state
                    .region
                    .value(arguments.start + position)
                    .ok_or(Wrong::Malformed)
            })
            .collect::<Result<_, _>>()?;
        Ok(Some((function, operands)))
    }

    /// Whether a member computes what a function of the `Integer` read by
    /// its rule is: at each operand `.NonNegative(n)` or `.Negative(n)`,
    /// `n` a new variable, its call, opened through its definition and
    /// read without its own rule, is the polynomial the rule gives of the
    /// operands, or for the order the fact. Every integer is one of the
    /// two, so these cases fix the function. O(the cases, each a
    /// reading).
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn stated_interpreted(
        &mut self,
        global: Global,
        function: Interpreted,
        integer: Global,
    ) -> Result<bool, Wrong> {
        let Some(Known::Integer { natural }) = self.known_name(integer) else {
            return Ok(false);
        };
        let natural = match self.companion(integer, natural) {
            Ok(natural) => natural,
            Err(_) => return Ok(false),
        };
        let integer = self.state.bare(integer);
        let natural = Value::Rigid(self.state.bare(natural));
        let operands = arity(function);
        for case in 0..1u32 << operands {
            let mut reader = Reader::new(Some(global));
            let mut values = Vec::with_capacity(operands as usize);
            let mut read = Vec::with_capacity(operands as usize);
            for position in 0..operands {
                let variable = self.state.region.local(natural);
                let arguments = self.state.run_of(&[variable]);
                let value = self.state.constructed(
                    &self.run,
                    integer,
                    ((case >> position) & 1) as usize,
                    arguments,
                )?;
                match self.read_number(&mut reader, value, Sort::Integer)? {
                    Ok(polynomial) => read.push(polynomial),
                    Err(Unread) => return Ok(false),
                }
                values.push(value);
            }
            let member = self.state.defined(global);
            let arguments = self.state.run_of(&values);
            let call = self.state.applied(&self.run, member, arguments)?;
            let holds = match function {
                Interpreted::LessOrEqual => {
                    let mut fact = read[1].clone();
                    add(&mut fact, read[0].clone(), &Integer::from(-1));
                    let fact = reader.form(fact);
                    let always = fact.terms.iter().all(|(_, of)| !of.is_negative())
                        && !fact.constant.is_negative();
                    let never = fact.terms.iter().all(|(_, of)| !of.is_positive())
                        && fact.constant.is_negative();
                    match self.proposition(&mut reader, call)? {
                        Ok(Said::Facts(found)) => found == [fact],
                        Ok(Said::Holds) => always,
                        Ok(Said::Empty) => never,
                        _ => false,
                    }
                }
                _ => match self.read_number(&mut reader, call, Sort::Integer)? {
                    Ok(found) => found == interpret(function, &read),
                    Err(Unread) => false,
                },
            };
            if !holds {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The polynomial of a number of a sort.
    fn read_number(
        &mut self,
        reader: &mut Reader<R::Unknown>,
        value: Value<R::Unknown>,
        sort: Sort,
    ) -> Result<Result<Polynomial, Unread>, Wrong> {
        let met = self.state.force(&self.run, value)?;
        let mut value = met;
        loop {
            self.state.step()?;
            if self.state.flexible(value).is_some() {
                return Ok(Err(Unread));
            }
            // A number of the `Natural`, or one more than a value.
            let layer = self.state.layer(&self.run, value);
            if layer.of.is_some() {
                let closed = constant(Integer::from_natural(&layer.closed));
                return Ok(match layer.rest {
                    None => Ok(closed),
                    Some(rest) => {
                        match self.nested(|check| check.read_number(reader, rest, sort))? {
                            Ok(mut rest) => {
                                add(&mut rest, closed, &Integer::ONE);
                                Ok(rest)
                            }
                            Err(unread) => Err(unread),
                        }
                    }
                });
            }
            if let Some((number, field)) = self.integer_constructor(value) {
                let field =
                    match self.nested(|check| check.read_number(reader, field, Sort::Natural))? {
                        Ok(field) => field,
                        Err(unread) => return Ok(Err(unread)),
                    };
                if number == crate::rules::numbers::NEGATIVE {
                    let mut negative = constant(Integer::from(-1));
                    add(&mut negative, field, &Integer::from(-1));
                    return Ok(Ok(negative));
                }
                return Ok(Ok(field));
            }
            if let Value::Neutral(neutral) = value
                && let Some(call) = self.state.computed_call(&self.run, neutral)
            {
                let operands: Vec<Value<R::Unknown>> = (0..call.operands)
                    .map(|position| self.state.operand(&call, position))
                    .collect::<Result<_, _>>()?;
                let mut read = Vec::with_capacity(operands.len());
                if matches!(
                    call.computed,
                    Computed::Sum { .. }
                        | Computed::SignedDifference { .. }
                        | Computed::Product { .. }
                        | Computed::TruncatedDifference { .. }
                        | Computed::Half { .. }
                ) {
                    for operand in &operands {
                        match self
                            .nested(|check| check.read_number(reader, *operand, Sort::Natural))?
                        {
                            Ok(polynomial) => read.push(polynomial),
                            Err(unread) => return Ok(Err(unread)),
                        }
                    }
                }
                let mut read = read.into_iter();
                let mut next = || read.next().unwrap_or_default();
                match call.computed {
                    Computed::Sum { .. } => {
                        let mut sum = next();
                        add(&mut sum, next(), &Integer::ONE);
                        return Ok(Ok(sum));
                    }
                    Computed::SignedDifference { .. } => {
                        let mut difference = next();
                        add(&mut difference, next(), &Integer::from(-1));
                        return Ok(Ok(difference));
                    }
                    Computed::Product { .. } => {
                        let left = next();
                        return Ok(Ok(multiplied(&left, &next())));
                    }
                    // On closed numbers each is the number it computes
                    // to, whether or not it was computed before.
                    Computed::TruncatedDifference { .. } => {
                        let (left, right) = (next(), next());
                        let (left, right) = (reader.form(left), reader.form(right));
                        if left.is_constant() && right.is_constant() {
                            let difference = left.constant.minus(&right.constant);
                            return Ok(Ok(constant(if difference.is_negative() {
                                Integer::ZERO
                            } else {
                                difference
                            })));
                        }
                        return Ok(Ok(single(truncated(reader, left, right))));
                    }
                    Computed::Half { .. } => {
                        let whole = reader.form(next());
                        if whole.is_constant() {
                            return Ok(Ok(constant(
                                whole.constant.floor_divided(&Integer::from(2)).0,
                            )));
                        }
                        return Ok(Ok(single(half(reader, whole))));
                    }
                    _ => {}
                }
            }
            if let Value::Neutral(neutral) = value
                && let Some((function, operands)) = self.interpreted_call(reader, neutral)?
                && function != Interpreted::LessOrEqual
            {
                let mut read = Vec::with_capacity(operands.len());
                for operand in operands {
                    match self.nested(|check| check.read_number(reader, operand, Sort::Integer))? {
                        Ok(polynomial) => read.push(polynomial),
                        Err(unread) => return Ok(Err(unread)),
                    }
                }
                return Ok(Ok(interpret(function, &read)));
            }
            match self.opened_value(value)? {
                Some(next) => value = self.state.force(&self.run, next)?,
                None => break,
            }
        }
        // An atom: the value as it was met.
        let mut found = None;
        for at in 0..reader.atoms.len() {
            let (atom, of, unknown) = reader.atoms[at];
            if of != sort {
                continue;
            }
            match self.atoms_compared(atom, met)? {
                Conversion::Equal => {
                    found = Some(unknown);
                    break;
                }
                Conversion::Stuck(_) => return Ok(Err(Unread)),
                Conversion::Different => {}
            }
        }
        let first = match found {
            Some(first) => first,
            None => {
                let first = match sort {
                    Sort::Natural => reader.new_unknown(StandsFor::Natural(met)),
                    Sort::Integer => {
                        let above = reader.new_unknown(StandsFor::Above(met));
                        reader.new_unknown(StandsFor::Below(met));
                        above
                    }
                };
                reader.atoms.push((met, sort, first));
                first
            }
        };
        Ok(Ok(match sort {
            Sort::Natural => single(first),
            Sort::Integer => {
                let mut difference = single(first);
                add(&mut difference, single(first + 1), &Integer::from(-1));
                difference
            }
        }))
    }
}

/// What a record of propositions says, as facts where each field says
/// facts or holds; anything else as it is. A loop over a stack of its
/// own.
fn facts_of(said: Said) -> Said {
    let Said::All(each) = said else {
        return said;
    };
    let mut facts = Vec::new();
    let mut work: Vec<Said> = each.into_iter().rev().collect();
    while let Some(said) = work.pop() {
        match said {
            Said::Facts(forms) => facts.extend(forms),
            Said::Holds => {}
            Said::All(inner) => work.extend(inner.into_iter().rev()),
            other => {
                work.push(other);
                work.push(Said::Facts(facts));
                work.reverse();
                return Said::All(work);
            }
        }
    }
    Said::Facts(facts)
}

/// What a function of the `Integer` read by its rule gives of the
/// polynomials of its operands.
fn interpret(function: Interpreted, operands: &[Polynomial]) -> Polynomial {
    match function {
        Interpreted::Negation => {
            let mut negated = Polynomial::new();
            add(&mut negated, operands[0].clone(), &Integer::from(-1));
            negated
        }
        Interpreted::Sum => {
            let mut sum = operands[0].clone();
            add(&mut sum, operands[1].clone(), &Integer::ONE);
            sum
        }
        Interpreted::Product => multiplied(&operands[0], &operands[1]),
        // Not a number: its fact is read where a proposition is.
        Interpreted::LessOrEqual => Polynomial::new(),
    }
}

/// How many operands a function of the `Integer` read by its rule takes.
fn arity(function: Interpreted) -> u32 {
    match function {
        Interpreted::Negation => 1,
        Interpreted::Sum | Interpreted::Product | Interpreted::LessOrEqual => 2,
    }
}

/// `-t - 1`: what a fact `t >= 0` that does not hold says.
fn negation(form: &Form) -> Form {
    form.negated().plus(&Form::constant(Integer::from(-1)))
}

/// The unknown of `truncated_difference(a, b)`, with its two guarded
/// facts where it is new.
fn truncated<U: Copy>(reader: &mut Reader<U>, a: Form, b: Form) -> u32 {
    let key = (TRUNCATED, vec![a.clone(), b.clone()]);
    if let Some(unknown) = reader.made.get(&key) {
        return *unknown;
    }
    let unknown = reader.new_unknown(StandsFor::Made);
    reader.made.insert(key, unknown);
    let difference = a.plus(&b.negated());
    let d = Form::unknown(unknown);
    let source = std::mem::replace(&mut reader.source, Source::Made);
    reader.say(Said::Guarded(Guarded {
        guards: vec![difference.clone()],
        terms: vec![d.plus(&difference.negated()), difference.plus(&d.negated())],
    }));
    reader.say(Said::Guarded(Guarded {
        guards: vec![negation(&difference)],
        terms: vec![d.negated()],
    }));
    reader.source = source;
    unknown
}

/// The unknown of `half(n)`, with its two facts where it is new.
fn half<U: Copy>(reader: &mut Reader<U>, whole: Form) -> u32 {
    let key = (HALF, vec![whole.clone()]);
    if let Some(unknown) = reader.made.get(&key) {
        return *unknown;
    }
    let unknown = reader.new_unknown(StandsFor::Made);
    reader.made.insert(key, unknown);
    let twice = Form::unknown(unknown).times(&Integer::from(2));
    let source = std::mem::replace(&mut reader.source, Source::Made);
    reader.fact(whole.plus(&twice.negated()));
    reader.fact(
        twice
            .plus(&Form::constant(Integer::ONE))
            .plus(&whole.negated()),
    );
    reader.source = source;
    unknown
}
