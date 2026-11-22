//! How a decided hole of arithmetic is read into a problem
//! (`language/proofs.md`, Decided arithmetic: Goals, Terms, Hypotheses).
//! The elaborator searched a problem read by the same rules and wrote a
//! certificate over it; the certificate names facts by their place and
//! unknowns by their number, so this reading numbers them as they are
//! met, in the order of the text: the hypotheses in order, the binders of
//! a goal of function type, then the goal, negated.
//!
//! **A proposition** is read by its head as it stands, before it is
//! opened: an order of the `Natural` or of the `Integer`, `m <= n`, is the
//! fact `n - m >= 0`; an `Equal` at the `Natural` or the `Integer` two
//! facts; `Empty` a fact below zero; the `Unit` holds; a record or a
//! tuple of propositions says what each field says. A function type whose
//! binders are facts is a guarded fact, its result the terms; to `Empty`
//! it is the negation, and the negation of one `Equal` a difference. At
//! any other head it is opened one step and read again, so `a < b` is
//! read through its definition; one that opens no further says nothing.
//!
//! **A number** is read into a polynomial over unknowns: a closed number
//! is its value, one more than a value one more, a constructor of the
//! `Integer` its field or `-1 -` its field, and a call of an operation of
//! the `Natural` or the `Integer` by its rule, whatever its body
//! (`Known::Operation`). A sum, a difference and a negation are their
//! parts; a product is multiplied out, each product of two unknowns or
//! more an unknown of its own, the same for the same factors. A truncated
//! difference, a half, a quotient and a remainder are each an unknown
//! with the facts that pin it, made once for the same operands; a
//! function of the `Integer` that reads the signs of its operands is read
//! in a case for each sign not known. Anything else is opened one step;
//! where it opens no further it is an atom, the value as it was met, and
//! two atoms of one sort are one unknown where they convert. An atom of
//! the `Natural` is one unknown, one of the `Integer` two, `u - v`.
//!
//! **`depth(P)`** is the largest of the bounds `P` reaches
//! (`features/properties/depth.rs`), read in order as nested maxima,
//! `natural_maximum(a, b)` being `b + (a - b)`, and `0` where it reaches
//! none; a part nothing computes reaches `depth` of itself, an atom.
//! Where `P` reaches a bound above every level, or a part that is `P`
//! itself, `depth(P)` is an atom. What `P` reaches is the answer of a
//! question, which whoever reads the hole asks: a reading that meets a
//! `depth` not given says which it wants (`Reading::wanted`), and is read
//! again with it.
//!
//! **A fraction type**, `Part`, `Rational` or one a block declares, is
//! read at the rational sort, by the laws the block states it reads of it
//! (`reading/fractions.rs`). A fact of it is strict where it says `<`, and
//! the negation of a goal over rationals is strict where the fact was
//! not; a guarded fact names the integer sort alone.
//!
//! What another feature decides is refused with its name: the `nodes` of
//! a value. A layout not answered yet stops the reading there
//! (`waiting.rs`): whoever reads the hole asks it and goes on.
//!
//! Time: O(the heads read), each atom compared with the atoms of its sort
//! met before, a product O(the monomials of one times those of the
//! other). Space: the problem and the atoms.

use std::collections::BTreeMap;

use luminus_rules::{Owned, Run, Values, waits};
use luminus_structures::{Integer, Map, Rational};
use luminus_terms::arithmetic::{Form, Guarded, Problem};
use luminus_terms::{Declaration, Known, Operation, Read as _};

mod fractions;

use self::fractions::crossed;
pub(crate) use self::fractions::stated_law;

use crate::arithmetic::System;
use crate::certificate::Read;
use crate::convert::Comparison;
use crate::evaluate::Reader;
use crate::features::properties::depth::{Bound, Reach};
use crate::values::{Closure, Elimination, Head, Node, Spine, Value};
use crate::waiting::step;
use crate::world::Wrong;

/// A polynomial: a coefficient for each product of unknowns, sorted;
/// the empty product is the constant.
type Polynomial = BTreeMap<Vec<u32>, Rational>;

/// The sorts a number is read at.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Sort {
    Natural,
    Integer,
    /// A fraction type, by its place among those the reading met.
    Fraction(u32),
}

/// Where a fact, a difference or a guarded fact of the problem was read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Source {
    /// The hypothesis at that place of the list.
    Hypothesis(usize),
    /// The goal, or a binder of its function type.
    Goal,
    /// What a call the problem reads states of the unknown it makes.
    Made,
}

/// What a proposition says.
#[derive(Clone)]
enum Said {
    /// Each form is at least zero.
    Facts(Vec<Form>),
    /// Each form, of the rational sort, is above zero.
    Strict(Vec<Form>),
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
    /// One proposition read two ways, each saying all of it: an order of
    /// fractions as rationals and as its cross products. As a goal each
    /// is negated.
    Same(Vec<Said>),
    /// It says nothing the problem reads.
    Nothing,
}

/// A hole read: the problem, and where each of its statements comes
/// from.
#[derive(Clone)]
pub(crate) struct Reading {
    pub(crate) problem: Problem,
    /// The atoms read, in order, each with its first unknown.
    atoms: Vec<(Value, u32)>,
    facts: Vec<Source>,
    differences: Vec<Source>,
    guarded: Vec<Source>,
}

/// A `depth(P)` a reading met and was not given: `P`, and the types of
/// the variables the reading bound that are in scope there.
#[derive(Clone, Debug)]
pub(crate) struct Wanted {
    pub(crate) of: Value,
    pub(crate) bound: Vec<Value>,
}

impl Reading {
    /// The places of the hypotheses whose statements a certificate read,
    /// in order, each once. O(the statements read).
    pub(crate) fn named(&self, read: &Read) -> Vec<usize> {
        let mut named = Vec::new();
        for (read, sources) in [
            (&read.facts, &self.facts),
            (&read.differences, &self.differences),
            (&read.guarded, &self.guarded),
        ] {
            for index in read {
                if let Some(Source::Hypothesis(place)) = sources.get(*index as usize) {
                    named.push(*place);
                }
            }
        }
        named.sort_unstable();
        named.dedup();
        named
    }

    /// Each atom read, with its first unknown.
    pub(crate) fn atom_unknowns(&self) -> impl Iterator<Item = (Value, u32)> + '_ {
        self.atoms.iter().copied()
    }
}

/// What one reading read so far, and where it reads: owned by the run
/// that reads (`Owned`), and changed in place between its waits.
#[derive(Clone)]
pub(crate) struct State {
    /// The variables in scope: those of the goal, and those a binder
    /// read inside a proposition opened.
    depth: u32,
    /// The types of the variables a binder read made, in order.
    bound: Vec<Value>,
    /// What each type a `depth` reads reaches, where it is given.
    depths: Map<Value, Reach>,
    /// The types a `depth` reads that were not given.
    wanted: Vec<Wanted>,
    problem: Problem,
    facts: Vec<Source>,
    differences: Vec<Source>,
    guarded: Vec<Source>,
    /// For each unknown, the unknowns it is the product of, where it is
    /// one.
    factors: Vec<Option<Vec<u32>>>,
    /// The atoms met, each with its sort and its first unknown.
    atoms: Vec<(Value, Sort, u32)>,
    /// What each value met was read as, at a sort: a value met again is
    /// read once.
    read: Map<(Value, Sort), Polynomial>,
    products: Map<Vec<u32>, u32>,
    /// The calls read as unknowns: which call, and its operands.
    made: Map<(u8, Vec<Form>), u32>,
    /// Where what is read now comes from.
    source: Source,
    /// The fraction types met.
    fractions: Vec<fractions::FractionSort>,
    /// The unknowns of the rational sort above zero: an atom of a
    /// fraction type whose top is, and a product of those.
    positive: Vec<u32>,
    /// The goal is read: an `Equal` of two fractions is read only where
    /// its one spelling is.
    goal: bool,
}

/// A reading: where it reads. What it read so far is its `State`, which
/// each of its waiting functions is handed.
#[derive(Clone, Copy)]
pub(crate) struct Hole<'w, 'b> {
    reader: Reader<'w, 'b>,
}

/// What a value read as a number is, before it is read: a `depth` or a
/// `nodes` the reading reads by its rule.
#[derive(Clone, Copy)]
enum Counted {
    Depth((crate::values::Global, crate::values::Instance), Value),
    Nodes(
        (crate::values::Global, crate::values::Instance),
        Value,
        Value,
    ),
}

/// The tags of the calls read as unknowns.
const TRUNCATED: u8 = 0;
const HALF: u8 = 1;
const QUOTIENT: u8 = 2;
const REMAINDER: u8 = 3;
const EXACT_QUOTIENT: u8 = 4;
/// A function read in cases, by its place among them above this
/// (`cases_tag`).
const CASES: u8 = 5;

impl State {
    /// A reading under `depth` variables, the binders of a closed goal,
    /// given what the types a `depth` reads reach.
    fn new(depth: u32, depths: Map<Value, Reach>) -> State {
        State {
            depth,
            bound: Vec::new(),
            depths,
            wanted: Vec::new(),
            problem: Problem::default(),
            facts: Vec::new(),
            differences: Vec::new(),
            guarded: Vec::new(),
            factors: Vec::new(),
            atoms: Vec::new(),
            read: Map::default(),
            products: Map::default(),
            made: Map::default(),
            source: Source::Goal,
            fractions: Vec::new(),
            positive: Vec::new(),
            goal: false,
        }
    }

    /// The reading, where it read all it was given and wants nothing:
    /// what it wants otherwise.
    fn finished(&mut self) -> Result<Reading, Vec<Wanted>> {
        if !self.wanted.is_empty() {
            return Err(std::mem::take(&mut self.wanted));
        }
        Ok(Reading {
            problem: std::mem::take(&mut self.problem),
            atoms: self
                .atoms
                .iter()
                .map(|(atom, _, first)| (*atom, *first))
                .collect(),
            facts: std::mem::take(&mut self.facts),
            differences: std::mem::take(&mut self.differences),
            guarded: std::mem::take(&mut self.guarded),
        })
    }

    /// A new variable of `type_`, after those in scope.
    fn variable(&mut self, store: &crate::values::Store, type_: Value) -> Value {
        let variable = store.variable(self.depth);
        self.depth += 1;
        self.bound.push(type_);
        variable
    }

    /// What a goal says, negated, stated: none where the goal is no goal
    /// form.
    fn goal_negated(&mut self, said: Said) -> Option<()> {
        match said {
            Said::Facts(forms) => match forms.as_slice() {
                [form] => {
                    let negated = self.negated(form, false);
                    self.say(negated);
                }
                [one, other] if *other == one.negated() => {
                    self.say(Said::Difference(one.clone()));
                }
                // A guarded fact names the integer sort alone.
                _ if forms.iter().any(|form| self.problem.of_rationals(form)) => {
                    return None;
                }
                _ => self.say(Said::Guarded(Guarded {
                    guards: forms,
                    terms: vec![Form::constant(Integer::from(-1))],
                })),
            },
            Said::Strict(forms) => match forms.as_slice() {
                [form] => {
                    let negated = self.negated(form, true);
                    self.say(negated);
                }
                _ => return None,
            },
            // Each reading of one proposition is negated.
            Said::Same(each) => {
                let mut read = false;
                for said in each {
                    let negated = match said {
                        Said::Facts(forms) if forms.len() == 1 => self.negated(&forms[0], false),
                        Said::Strict(forms) if forms.len() == 1 => self.negated(&forms[0], true),
                        _ => continue,
                    };
                    self.say(negated);
                    read = true;
                }
                if !read {
                    return None;
                }
            }
            Said::Empty => {}
            Said::Difference(_) | Said::Guarded(_) | Said::All(_) | Said::Holds | Said::Nothing => {
                return None;
            }
        }
        Some(())
    }

    /// What a function type says, its binders read into `guards`,
    /// `strict` and `differences`, its result saying `said`.
    fn guarded(
        &mut self,
        (guards, strict, differences): (Vec<Form>, Vec<Form>, Vec<Form>),
        said: Said,
    ) -> Said {
        // A strict fact is a guard of nothing: its negation alone is read.
        if !strict.is_empty() {
            return match (facts_of(said), guards.as_slice(), strict.as_slice()) {
                (Said::Empty, [], [fact]) => self.negated(fact, true),
                _ => Said::Nothing,
            };
        }
        // A guarded fact names the integer sort alone.
        if guards.iter().any(|guard| self.problem.of_rationals(guard)) {
            return match (facts_of(said), guards.as_slice()) {
                (Said::Empty, [fact]) => self.negated(fact, false),
                (Said::Empty, [one, other]) if *other == one.negated() => {
                    Said::Difference(one.clone())
                }
                _ => Said::Nothing,
            };
        }
        match (
            crossed(facts_of(said)),
            guards.as_slice(),
            differences.as_slice(),
        ) {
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
            // A guarded fact names the integer sort alone.
            (Said::Facts(terms), _, [])
                if terms.iter().any(|term| self.problem.of_rationals(term)) =>
            {
                Said::Nothing
            }
            (Said::Facts(terms), _, []) => Said::Guarded(Guarded { guards, terms }),
            _ => Said::Nothing,
        }
    }
}

impl<'w, 'b> Hole<'w, 'b> {
    /// A reading by `reader`.
    pub(crate) fn new(reader: Reader<'w, 'b>) -> Hole<'w, 'b> {
        Hole { reader }
    }

    /// Reads the types of the hypotheses, in order, then the goal,
    /// negated, under `depth` variables, the binders of a closed goal,
    /// given what the types a `depth` reads reach. None where the goal is
    /// no goal form. A reading that wants what a type reaches is no
    /// reading, and says what it wants.
    #[waits]
    pub(crate) fn read_hole<'a>(
        self,
        (depth, depths): (u32, Owned<Map<Value, Reach>>),
        hypotheses: &'a [Value],
        goal: Value,
    ) -> Result<Result<Option<Reading>, Vec<Wanted>>, Wrong> {
        let state = Owned::new(run, State::new(depth, depths.get(run)));
        let read = self.read_all(state, hypotheses, goal).await?;
        Ok(state.with(run, |state| {
            state.finished().map(|reading| read.map(|()| reading))
        }))
    }

    /// Reads `facts`, each a hypothesis, and no goal: for what the facts
    /// of a record leave its fields (`layout.rs`). A reading that wants
    /// what a type reaches says what it wants.
    #[waits]
    pub(crate) fn read_facts(
        self,
        facts: Values<Value>,
    ) -> Result<Result<Reading, Vec<Wanted>>, Wrong> {
        let state = Owned::new(run, State::new(self.reader.depth, Map::default()));
        for place in 0..facts.len(run) {
            state.with(run, |state| state.source = Source::Hypothesis(place));
            let said = self.proposition(state, facts.get(run, place)).await?;
            state.with(run, |state| state.say(said));
        }
        Ok(state.with(run, State::finished))
    }

    #[waits]
    fn read_all<'a>(
        self,
        state: Owned<State>,
        hypotheses: &'a [Value],
        goal: Value,
    ) -> Result<Option<()>, Wrong> {
        for place in 0..hypotheses.len() {
            state.with(run, |state| state.source = Source::Hypothesis(place));
            let said = self.proposition(state, hypotheses[place]).await?;
            state.with(run, |state| state.say(said));
        }
        state.with(run, |state| state.source = Source::Goal);
        // The binders of a goal of function type are hypotheses read
        // after every other, and its result is the goal.
        let mut goal = goal;
        loop {
            let binders = Values::new(run);
            let Some(result) = self.goal_function(state, goal, binders).await? else {
                break;
            };
            for binder in binders {
                let said = self.proposition(state, binder).await?;
                state.with(run, |state| state.say(said));
            }
            goal = result;
        }
        state.with(run, |state| state.goal = true);
        let said = facts_of(self.proposition(state, goal).await?);
        Ok(state.with(run, |state| {
            state.goal = false;
            state.goal_negated(said)
        }))
    }

    fn store(self) -> &'w crate::values::Store {
        self.reader.store()
    }

    /// A new variable of `type_`, after those in scope.
    fn variable(self, run: Run<'_, '_>, state: Owned<State>, type_: Value) -> Value {
        let store = self.store();
        state.with(run, |state| state.variable(store, type_))
    }

    /// The result of a goal that is a function type to a goal, its
    /// binders pushed to `binders`, each binder a new variable. None for
    /// a goal that is a goal form as it stands, or that opens to no
    /// function type.
    #[waits]
    fn goal_function(
        self,
        state: Owned<State>,
        goal: Value,
        binders: Values<Value>,
    ) -> Result<Option<Value>, Wrong> {
        let mut value = goal;
        loop {
            step(run)?;
            if self.is_goal_form(value) {
                return Ok(None);
            }
            match self.store().node(value) {
                Node::FunctionType { closure, .. } => {
                    let values = Values::new(run);
                    self.opened(state, closure, (binders, values)).await?;
                    return Ok(Some(self.reader.result(closure, values).await?));
                }
                Node::Waits { .. } => match self.reader.open(value).await? {
                    Some(next) => value = next,
                    None => return Ok(None),
                },
                _ => return Ok(None),
            }
        }
    }

    /// The types of the binders of a function type or a tuple type, each
    /// under a new variable for those before it, pushed to `types`, and
    /// those variables, pushed to `values`.
    #[waits]
    fn opened(
        self,
        state: Owned<State>,
        closure: Closure,
        (types, values): (Values<Value>, Values<Value>),
    ) -> Result<(), Wrong> {
        let count = self.reader.binders(closure);
        for _ in 0..count {
            let type_ = self.reader.binder_type(closure, values).await?;
            types.push(run, type_);
            values.push(run, self.variable(run, state, type_));
        }
        Ok(())
    }

    /// Whether a value, as it stands, has the head of a goal form: an
    /// order of the `Natural`, an `Equal` or `Empty`.
    fn is_goal_form(self, value: Value) -> bool {
        if let Some((Operation::LessOrEqual { .. }, System::Natural, _)) =
            self.reader.operation(value)
        {
            return true;
        }
        match self.store().node(value) {
            Node::Rigid { global, .. } => matches!(
                self.reader.known(global),
                Some(Known::Equal { .. } | Known::Empty)
            ),
            _ => false,
        }
    }

    /// What a proposition says, read by its head, opened a step at a time
    /// until a head says something.
    #[waits]
    fn proposition(self, state: Owned<State>, type_: Value) -> Result<Said, Wrong> {
        let mut value = type_;
        loop {
            step(run)?;
            if let Some(said) = self.said_at(state, value).await? {
                return Ok(said);
            }
            match self.store().node(value) {
                Node::Waits { .. } => match self.reader.open(value).await? {
                    Some(next) => value = next,
                    None => return Ok(Said::Nothing),
                },
                _ => return Ok(Said::Nothing),
            }
        }
    }

    /// What a proposition says at its head as it stands: none at a head
    /// that says nothing yet, which is opened a step.
    #[waits]
    fn said_at(self, state: Owned<State>, value: Value) -> Result<Option<Said>, Wrong> {
        let store = self.store();
        match store.node(value) {
            Node::Waits { .. } => {
                let order = self
                    .reader
                    .operation(value)
                    .map(|(operation, system, operands)| {
                        (operation, system, <[Value; 2]>::try_from(operands).ok())
                    });
                if let Some((operation, system, operands)) = order {
                    let sort = match (operation, system) {
                        (Operation::LessOrEqual { .. }, System::Natural) => Sort::Natural,
                        (Operation::LessOrEqual { .. }, System::Integer) => Sort::Integer,
                        (Operation::LessOrEqual { .. } | Operation::Less, System::Fraction) => {
                            return self.fraction_order(state, value).await;
                        }
                        _ => return Ok(None),
                    };
                    let Some([low, high]) = operands else {
                        return Ok(None);
                    };
                    let low = self.read_number(state, low, sort).await?;
                    let low = Owned::new(run, low);
                    let mut high = self.read_number(state, high, sort).await?;
                    add(&mut high, low.with(run, std::mem::take), &Integer::from(-1));
                    return Ok(Some(Said::Facts(vec![
                        state.with(run, |state| state.form(high)),
                    ])));
                }
            }
            Node::Rigid { global, .. } => match self.reader.known(global) {
                Some(Known::Empty) => return Ok(Some(Said::Empty)),
                Some(Known::Unit) => return Ok(Some(Said::Holds)),
                Some(Known::Equal { .. }) => return self.equation(state, value).await.map(Some),
                _ => {}
            },
            Node::FunctionType { closure, .. } => {
                return self.guarded_fact(state, closure).await.map(Some);
            }
            Node::TupleType(_) => {}
            _ => return Ok(None),
        }
        let before = Values::new(run);
        match self.fields(value, before).await? {
            Some(closure) => self.read_fields(state, closure, before).await.map(Some),
            None => Ok(None),
        }
    }

    /// The binders of the fields of a tuple type or of a `type` of one
    /// constructor applied to its parameters, with the values they are
    /// read under before the first field pushed to `before`: none for a
    /// tuple type, the parameters for a constructor. A `type` with an
    /// index is no record: which constructor a value is of says what its
    /// indices are.
    #[waits]
    fn fields(self, value: Value, before: Values<Value>) -> Result<Option<Closure>, Wrong> {
        let store = self.store();
        let (global, instance, arguments) = match store.node(value) {
            Node::TupleType(closure) => return Ok(Some(closure)),
            Node::Rigid {
                global,
                instance,
                arguments,
            } => (global, instance, store.list(arguments)),
            _ => return Ok(None),
        };
        let Some(Declaration::Former { parameters, .. }) = self.reader.declaration(global) else {
            return Ok(None);
        };
        let block = self.reader.world.source(global.source);
        let [constructor] = *block.constructors(global.member) else {
            return Ok(None);
        };
        if arguments.len() != parameters as usize {
            return Ok(None);
        }
        let declaration = block.declaration(constructor).ok_or(Wrong::Malformed)?;
        let declared = self
            .reader
            .evaluate(
                global.source,
                instance,
                crate::values::Environment::EMPTY,
                declaration.type_(),
            )
            .await?;
        match store.node(declared) {
            Node::FunctionType { closure, .. } => {
                for argument in arguments {
                    before.push(run, *argument);
                }
                Ok(Some(closure))
            }
            _ => Ok(None),
        }
    }

    /// What the fields of a record of propositions say, each under a new
    /// variable for those before it, the first read under `values`: all
    /// of it.
    #[waits]
    fn read_fields(
        self,
        state: Owned<State>,
        closure: Closure,
        values: Values<Value>,
    ) -> Result<Said, Wrong> {
        let each = Owned::new(run, Vec::<Said>::new());
        for _ in values.len(run)..self.reader.binders(closure) {
            let field = self.reader.binder_type(closure, values).await?;
            let said = self.proposition(state, field).await?;
            each.with(run, |each| each.push(said));
            values.push(run, self.variable(run, state, field));
        }
        Ok(Said::All(each.with(run, std::mem::take)))
    }

    /// What an `Equal` says: two facts at the `Natural` or the
    /// `Integer`, and nothing at any other type.
    #[waits]
    fn equation(self, state: Owned<State>, value: Value) -> Result<Said, Wrong> {
        let Node::Rigid { arguments, .. } = self.store().node(value) else {
            return Ok(Said::Nothing);
        };
        let [of, left, right] = *self.store().list(arguments) else {
            return Ok(Said::Nothing);
        };
        let of = self.reader.weak_head(of).await?;
        let reader = self.reader;
        let sort = match self.store().node(of) {
            Node::Rigid { global, .. } => match reader.known(global) {
                Some(Known::Natural) => Sort::Natural,
                Some(Known::Integer { .. }) => Sort::Integer,
                // A fraction type: two values of one ratio are one only by
                // their one spelling.
                _ => match state.with(run, |state| {
                    let sort = state.fraction_sort(reader, global);
                    sort.filter(|sort| !state.goal || state.fractions[*sort as usize].one_spelling)
                }) {
                    Some(sort) => Sort::Fraction(sort),
                    None => return Ok(Said::Nothing),
                },
            },
            _ => return Ok(Said::Nothing),
        };
        let left = self.read_number(state, left, sort).await?;
        let left = Owned::new(run, left);
        let right = self.read_number(state, right, sort).await?;
        let mut left = left.with(run, std::mem::take);
        add(&mut left, right, &Integer::from(-1));
        let form = state.with(run, |state| state.form(left));
        Ok(Said::Facts(vec![form.negated(), form]))
    }

    /// What a function type says: where its binders are facts, a guarded
    /// fact whose terms are what its result says; to `Empty` from one
    /// fact, that fact's negation, and from one `Equal`, a difference.
    #[waits]
    fn guarded_fact(self, state: Owned<State>, closure: Closure) -> Result<Said, Wrong> {
        let parts = Owned::new(
            run,
            (Vec::<Form>::new(), Vec::<Form>::new(), Vec::<Form>::new()),
        );
        let values = Values::new(run);
        for _ in 0..self.reader.binders(closure) {
            let binder = self.reader.binder_type(closure, values).await?;
            let said = crossed(facts_of(self.proposition(state, binder).await?));
            let fact = parts.with(run, |(guards, strict, differences)| {
                match said {
                    Said::Facts(forms) => guards.extend(forms),
                    Said::Strict(forms) => strict.extend(forms),
                    Said::Difference(form) => differences.push(form),
                    _ => return false,
                }
                true
            });
            if !fact {
                return Ok(Said::Nothing);
            }
            values.push(run, self.variable(run, state, binder));
        }
        let result = self.reader.result(closure, values).await?;
        let said = self.proposition(state, result).await?;
        let parts = parts.with(run, std::mem::take);
        Ok(state.with(run, |state| state.guarded(parts, said)))
    }

    /// A number read at a sort, or what it was read as where it was met
    /// before.
    #[waits]
    fn read_number(
        self,
        state: Owned<State>,
        value: Value,
        sort: Sort,
    ) -> Result<Polynomial, Wrong> {
        if let Some(read) = state.with(run, |state| state.read.get(&(value, sort)).cloned()) {
            return Ok(read);
        }
        let read = self.read_number_once(state, value, sort).await?;
        state.with(run, |state| state.read.insert((value, sort), read.clone()));
        Ok(read)
    }

    #[waits]
    fn read_number_once(
        self,
        state: Owned<State>,
        met: Value,
        sort: Sort,
    ) -> Result<Polynomial, Wrong> {
        if let Sort::Fraction(fraction) = sort {
            return self.read_fraction(state, met, fraction).await;
        }
        let mut value = met;
        loop {
            step(run)?;
            let store = self.store();
            match store.node(value) {
                Node::Natural { magnitude, .. } => {
                    return Ok(constant(Integer::from_natural(store.words(magnitude))));
                }
                Node::Offset { by, rest, .. } => {
                    let mut read = self.read_number(state, rest, sort).await?;
                    add(
                        &mut read,
                        constant(Integer::from_natural(store.words(by))),
                        &Integer::ONE,
                    );
                    return Ok(read);
                }
                Node::Rigid { .. } => {
                    if let Some((number, field)) = self.reader.integer_constructor(value) {
                        let field = self.read_number(state, field, Sort::Natural).await?;
                        if number == 0 {
                            return Ok(field);
                        }
                        let mut negative = constant(Integer::from(-1));
                        add(&mut negative, field, &Integer::from(-1));
                        return Ok(negative);
                    }
                }
                _ => {}
            }
            let counted =
                self.reader
                    .applied(value)
                    .and_then(|(global, instance, arguments)| {
                        match (self.reader.known(global), &arguments[..]) {
                            (Some(Known::Depth { .. }), [of]) => {
                                Some(Counted::Depth((global, instance), *of))
                            }
                            (Some(Known::Nodes { .. }), [of, counted]) => {
                                Some(Counted::Nodes((global, instance), *of, *counted))
                            }
                            _ => None,
                        }
                    });
            match counted {
                Some(Counted::Depth(depth, of)) => match self.read_depth(state, depth, of).await? {
                    Some(read) => return Ok(read),
                    None => break,
                },
                Some(Counted::Nodes(nodes, of, counted)) => {
                    match self.read_nodes(state, nodes, of, counted).await? {
                        Some(read) => return Ok(read),
                        None => break,
                    }
                }
                None => {}
            }
            let operation = self
                .reader
                .operation(value)
                .map(|(operation, system, operands)| {
                    (operation, system, Values::of(run, &operands))
                });
            if let Some((operation, system, operands)) = operation
                && let Some(read) = self.operation(state, operation, system, operands).await?
            {
                return Ok(read);
            }
            match self.reader.open(value).await? {
                Some(next) => value = next,
                None => break,
            }
        }
        self.atom(state, met, sort).await
    }

    /// `depth(of)`, the member `depth` its head: the largest of the
    /// bounds `of` reaches, `0` where it reaches none. None where it is an
    /// atom: `of` reaches a bound above every level, or itself.
    #[waits]
    fn read_depth(
        self,
        state: Owned<State>,
        depth: (crate::values::Global, crate::values::Instance),
        of: Value,
    ) -> Result<Option<Polynomial>, Wrong> {
        let bounds = match state.with(run, |state| state.depths.get(&of).cloned()) {
            Some(Reach::Bounds(bounds)) => Values::of(run, &bounds),
            Some(_) => return Ok(None),
            None => {
                state.with(run, |state| {
                    let bound = state.bound.clone();
                    state.wanted.push(Wanted { of, bound });
                });
                return Ok(Some(Polynomial::default()));
            }
        };
        let whole = self.reader.weak_head(of).await?;
        let largest = Owned::new(run, None::<Form>);
        for bound in bounds {
            let read = match bound {
                Bound::Number(number) => self.read_number(state, number, Sort::Natural).await?,
                Bound::Part(part) => {
                    let at = state.with(run, |state| state.depth);
                    if self
                        .reader
                        .compare(at, whole, part, Comparison::Same)
                        .await?
                    {
                        return Ok(None);
                    }
                    // A part nothing computes reaches itself: its `depth`
                    // is an atom.
                    state.with(run, |state| state.depths.insert(part, Reach::Atom));
                    let store = self.store();
                    let applied = Elimination::Apply(store.values(&[part]));
                    let part_depth = store.value(Node::Waits {
                        head: Head::Global(depth.0, depth.1),
                        spine: store.extend(Spine::NONE, applied),
                    });
                    self.read_number(state, part_depth, Sort::Natural).await?
                }
            };
            largest.with(run, |largest| {
                state.with(run, |state| {
                    let read = state.form(read);
                    *largest = Some(match largest.take() {
                        None => read,
                        Some(before) => state.natural_extreme(false, before, read),
                    });
                });
            });
        }
        let largest = largest.with(run, Option::take);
        Ok(Some(match largest {
            None => Polynomial::default(),
            Some(largest) => state.with(run, |state| state.polynomial_of(&largest)),
        }))
    }

    /// `nodes(T, v)` (`language/values.md`, How it ends): one for the
    /// constructor `v` is written with and the `nodes` of each of its
    /// fields, and `n + 1` for a closed `Natural` `n`. None where it stays
    /// an atom: `T` is no `type` whose constructors count (a proposition,
    /// whose two proofs are one value, or a quotient, whose related
    /// classes are), or `v` is written with none. The count of the
    /// constructors of a closed value is a model, so the reading is sound.
    #[waits]
    fn read_nodes(
        self,
        state: Owned<State>,
        nodes: (crate::values::Global, crate::values::Instance),
        of: Value,
        counted: Value,
    ) -> Result<Option<Polynomial>, Wrong> {
        let store = self.store();
        let reader = self.reader;
        let of = reader.weak_head(of).await?;
        let Node::Rigid { global: former, .. } = store.node(of) else {
            return Ok(None);
        };
        if !matches!(reader.declaration(former), Some(Declaration::Former { .. }))
            || matches!(reader.known(former), Some(Known::Quotient { .. }))
            || reader.is_proposition(of).await?
        {
            return Ok(None);
        }
        let nodes_of = move |type_: Value, value: Value| {
            let applied = Elimination::Apply(store.values(&[type_, value]));
            store.value(Node::Waits {
                head: Head::Global(nodes.0, nodes.1),
                spine: store.extend(Spine::NONE, applied),
            })
        };
        let counted = reader.weak_head(counted).await?;
        match store.node(counted) {
            Node::Natural { magnitude, .. } => {
                let mut read = constant(Integer::from_natural(store.words(magnitude)));
                add(&mut read, constant(Integer::ONE), &Integer::ONE);
                return Ok(Some(read));
            }
            Node::Offset { by, rest, .. } => {
                let mut read = self
                    .read_number(state, nodes_of(of, rest), Sort::Natural)
                    .await?;
                add(
                    &mut read,
                    constant(Integer::from_natural(store.words(by))),
                    &Integer::ONE,
                );
                return Ok(Some(read));
            }
            _ => {}
        }
        let Some((constructor, instance, arguments)) =
            reader
                .rigid_parts(counted)
                .map(|(constructor, instance, arguments)| {
                    (constructor, instance, Values::of(run, &arguments))
                })
        else {
            return Ok(None);
        };
        let Some(Declaration::Constructor {
            former: of_former, ..
        }) = reader.declaration(constructor)
        else {
            return Ok(None);
        };
        if of_former != former.member || constructor.source != former.source {
            return Err(Wrong::Malformed);
        }
        let parameters = reader.parameters_of_constructor(constructor)? as usize;
        let read = Owned::new(run, constant(Integer::ONE));
        let declared = reader.declared_type(constructor, instance).await?;
        if let Node::FunctionType { closure, .. } = store.node(declared) {
            for position in parameters..arguments.len(run) {
                let before = Values::of(run, &arguments.read(&run)[..position]);
                let field_type = reader.binder_type(closure, before).await?;
                let part = self
                    .read_number(
                        state,
                        nodes_of(field_type, arguments.get(run, position)),
                        Sort::Natural,
                    )
                    .await?;
                read.with(run, |read| add(read, part, &Integer::ONE));
            }
        }
        Ok(Some(read.with(run, std::mem::take)))
    }

    /// A call of an operation of the `Natural` or the `Integer` read by
    /// its rule: none for one that is not, which is opened.
    #[waits]
    fn operation(
        self,
        state: Owned<State>,
        operation: Operation,
        system: System,
        operands: Values<Value>,
    ) -> Result<Option<Polynomial>, Wrong> {
        let system = match system {
            System::Natural => Sort::Natural,
            System::Integer => Sort::Integer,
            System::Fraction => return Ok(None),
        };
        if system == Sort::Natural {
            // What the `Natural` computes, each operand a `Natural`.
            let arity = match operation {
                Operation::Sum
                | Operation::SignedDifference { .. }
                | Operation::Product { .. }
                | Operation::Difference => Some(2),
                Operation::Half => Some(1),
                Operation::QuotientCount => Some(4),
                Operation::RemainderCount => Some(3),
                _ => None,
            };
            if let Some(arity) = arity {
                if operands.len(run) != arity {
                    return Ok(None);
                }
                let read = Owned::new(run, Vec::<Polynomial>::with_capacity(operands.len(run)));
                for operand in operands {
                    let number = self.read_number(state, operand, Sort::Natural).await?;
                    read.with(run, |read| read.push(number));
                }
                let read = read.with(run, std::mem::take);
                return Ok(state.with(run, |state| state.computed(operation, read)));
            }
        }
        if matches!(operation, Operation::LessOrEqual { .. }) {
            return Ok(None);
        }
        let Some(sorts) = sorts(operation, system).filter(|sorts| sorts.len() == operands.len(run))
        else {
            return Ok(None);
        };
        let read = Owned::new(run, Vec::<Polynomial>::with_capacity(operands.len(run)));
        for index in 0..operands.len(run) {
            let number = self
                .read_number(state, operands.get(run, index), sorts[index])
                .await?;
            read.with(run, |read| read.push(number));
        }
        let read = read.with(run, std::mem::take);
        Ok(Some(state.with(run, |state| {
            state.interpret(operation, system, read)
        })))
    }

    /// An atom: the value as it was met, one unknown with each atom of
    /// its sort it converts with.
    #[waits]
    fn atom(self, state: Owned<State>, met: Value, sort: Sort) -> Result<Polynomial, Wrong> {
        let (depth, atoms) = state.with(run, |state| (state.depth, Values::of(run, &state.atoms)));
        let mut found = None;
        for (atom, of, unknown) in atoms {
            if of == sort
                && self
                    .reader
                    .compare(depth, atom, met, Comparison::Same)
                    .await?
            {
                found = Some(unknown);
                break;
            }
        }
        let first = match found {
            Some(first) => first,
            None => state.with(run, |state| {
                let first = state.new_unknown(None);
                if sort == Sort::Integer {
                    state.new_unknown(None);
                }
                state.atoms.push((met, sort, first));
                first
            }),
        };
        Ok(atom_polynomial(first, sort))
    }
}

impl State {
    /// What an operation the `Natural` computes gives of the polynomials
    /// of its operands; none where its rule reads no polynomial of them.
    fn computed(&mut self, operation: Operation, operands: Vec<Polynomial>) -> Option<Polynomial> {
        let mut operands = operands.into_iter();
        let mut next = || operands.next().unwrap_or_default();
        match operation {
            Operation::Sum => {
                let mut sum = next();
                add(&mut sum, next(), &Integer::ONE);
                Some(sum)
            }
            Operation::SignedDifference { .. } => {
                let mut difference = next();
                add(&mut difference, next(), &Integer::from(-1));
                Some(difference)
            }
            Operation::Product { .. } => {
                let left = next();
                Some(multiplied(&left, &next()))
            }
            // On closed numbers each is the number it computes to.
            Operation::Difference => {
                let (left, right) = (next(), next());
                let (left, right) = (self.form(left), self.form(right));
                let difference = self.truncated_of(left, right);
                Some(self.polynomial_of(&difference))
            }
            Operation::Half => {
                let whole = self.form(next());
                if whole.is_constant() {
                    return Some(constant(whole.constant.floor_divided(&Integer::from(2)).0));
                }
                Some(single(self.half(whole)))
            }
            Operation::QuotientCount => {
                let forms: Vec<Form> = (0..4).map(|_| next()).map(|p| self.form(p)).collect();
                self.counted(&forms, true)
            }
            Operation::RemainderCount => {
                let forms: Vec<Form> = (0..3).map(|_| next()).map(|p| self.form(p)).collect();
                let forms = [
                    forms[0].clone(),
                    forms[1].clone(),
                    Form::default(),
                    forms[2].clone(),
                ];
                self.counted(&forms, false)
            }
            _ => None,
        }
    }

    fn new_unknown(&mut self, product: Option<Vec<u32>>) -> u32 {
        let unknown = self.problem.unknowns;
        self.problem.unknowns += 1;
        self.factors.push(product);
        self.problem.rational.push(false);
        unknown
    }

    /// A new unknown of the rational sort.
    fn new_rational(&mut self) -> u32 {
        let unknown = self.new_unknown(None);
        self.problem.rational[unknown as usize] = true;
        unknown
    }

    fn fact(&mut self, form: Form) {
        self.problem.facts.push(form);
        self.problem.strict.push(false);
        self.facts.push(self.source);
    }

    /// A fact of the rational sort above zero.
    fn strict_fact(&mut self, form: Form) {
        self.problem.facts.push(form);
        self.problem.strict.push(true);
        self.facts.push(self.source);
    }

    /// That an unknown of the rational sort is above zero, which the
    /// reading made.
    fn positive_made(&mut self, unknown: u32) {
        self.positive.push(unknown);
        let source = std::mem::replace(&mut self.source, Source::Made);
        self.strict_fact(Form::of(Integer::ZERO, vec![(unknown, Integer::ONE)]));
        self.source = source;
    }

    /// Where a fact does not hold: of the rational sort the opposite,
    /// above zero where it was at least zero and at least zero where it
    /// was above; of the integer sort, `-f - 1 >= 0`.
    fn negated(&self, form: &Form, strict: bool) -> Said {
        if self.problem.of_rationals(form) {
            if strict {
                Said::Facts(vec![form.negated()])
            } else {
                Said::Strict(vec![form.negated()])
            }
        } else {
            Said::Facts(vec![negation(form)])
        }
    }

    /// States what a proposition says. The fields of a record of
    /// records are taken from a stack of their own.
    fn say(&mut self, said: Said) {
        let mut work = vec![said];
        while let Some(said) = work.pop() {
            match said {
                Said::Facts(forms) => {
                    for form in forms {
                        self.fact(form);
                    }
                }
                Said::Strict(forms) => {
                    for form in forms {
                        self.strict_fact(form);
                    }
                }
                Said::Difference(form) => {
                    self.problem.differences.push(form);
                    self.differences.push(self.source);
                }
                Said::Guarded(guarded) => self.guarded_said(guarded),
                Said::Empty => self.fact(Form::constant(Integer::from(-1))),
                Said::All(each) | Said::Same(each) => work.extend(each.into_iter().rev()),
                Said::Holds | Said::Nothing => {}
            }
        }
    }

    /// What a call the problem reads states of the unknown it makes.
    fn say_made(&mut self, said: Said) {
        let source = std::mem::replace(&mut self.source, Source::Made);
        self.say(said);
        self.source = source;
    }

    /// States a guarded fact. A guard with no unknown is decided as it is
    /// read: one that holds is no guard, and one that fails makes the
    /// whole say nothing.
    fn guarded_said(&mut self, guarded: Guarded) {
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

    /// The form of a polynomial: each product of two unknowns or more an
    /// unknown of its own, numbered in the order of its factors.
    fn form(&mut self, polynomial: Polynomial) -> Form {
        self.scaled_form(polynomial).0
    }

    /// The form of a polynomial and the whole number it was multiplied
    /// by: a rational coefficient is made whole by the least common
    /// multiple of the denominators, which keeps the sign of a fact and
    /// whether it is zero. A product of unknowns of the rational sort is
    /// one, above zero where each factor is.
    fn scaled_form(&mut self, polynomial: Polynomial) -> (Form, Integer) {
        let mut common = Integer::ONE;
        for coefficient in polynomial.values() {
            let denominator = coefficient.denominator();
            let gcd = common.gcd(denominator);
            common = common.times(denominator).floor_divided(&gcd).0;
        }
        let scale = Rational::whole(common.clone());
        let mut constant = Integer::ZERO;
        let mut terms = Vec::with_capacity(polynomial.len());
        for (product, coefficient) in polynomial {
            let coefficient = coefficient.times(&scale).floor();
            match product.as_slice() {
                [] => constant = coefficient,
                [unknown] => terms.push((*unknown, coefficient)),
                _ => {
                    let unknown = match self.products.get(&product) {
                        Some(unknown) => *unknown,
                        None => self.product_unknown(product),
                    };
                    terms.push((unknown, coefficient));
                }
            }
        }
        (Form::of(constant, terms), common)
    }

    /// The unknown of a product of unknowns met for the first time.
    fn product_unknown(&mut self, product: Vec<u32>) -> u32 {
        let unknown = self.new_unknown(Some(product.clone()));
        self.problem.products.push((unknown, product.clone()));
        if product
            .iter()
            .all(|factor| self.problem.is_rational(*factor))
        {
            self.problem.rational[unknown as usize] = true;
            if product.iter().all(|factor| self.positive.contains(factor)) {
                self.positive_made(unknown);
            }
        }
        self.products.insert(product, unknown);
        unknown
    }

    /// The polynomial of a form, each unknown that stands for a product
    /// written as its factors, so a product is never the factor of
    /// another.
    fn polynomial_of(&self, form: &Form) -> Polynomial {
        let mut polynomial = constant(form.constant.clone());
        for (unknown, coefficient) in &form.terms {
            let monomial = match &self.factors[*unknown as usize] {
                Some(factors) => factors.clone(),
                None => vec![*unknown],
            };
            let mut term = Polynomial::default();
            term.insert(monomial, Rational::whole(Integer::ONE));
            add(&mut polynomial, term, coefficient);
        }
        polynomial
    }

    /// What an operation of the `Natural` or the `Integer` read by its
    /// rule gives of the polynomials of its operands.
    fn interpret(
        &mut self,
        operation: Operation,
        system: Sort,
        operands: Vec<Polynomial>,
    ) -> Polynomial {
        let mut operands = operands.into_iter();
        let mut next = || operands.next().unwrap_or_default();
        match (operation, system) {
            (Operation::Negation, _) => {
                let mut negated = Polynomial::default();
                add(&mut negated, next(), &Integer::from(-1));
                negated
            }
            (Operation::Sum, _) => {
                let mut sum = next();
                add(&mut sum, next(), &Integer::ONE);
                sum
            }
            (Operation::Product { .. }, _) => {
                let left = next();
                multiplied(&left, &next())
            }
            (Operation::Quotient, Sort::Natural) => {
                let (a, n) = (next(), next());
                let (a, n) = (self.form(a), self.form(n));
                self.quotient(a, n)
            }
            (Operation::Remainder, Sort::Natural) => {
                let (a, n) = (next(), next());
                let (a, n) = (self.form(a), self.form(n));
                self.remainder(a, n)
            }
            (
                Operation::Quotient
                | Operation::Remainder
                | Operation::FlooredQuotient
                | Operation::Modulo
                | Operation::Minimum
                | Operation::Maximum,
                _,
            ) => {
                let (x, y) = (next(), next());
                let (x, y) = (self.form(x), self.form(y));
                self.by_signs(operation, x, y)
            }
            // An order is no number: its fact is read where a proposition
            // is.
            _ => Polynomial::default(),
        }
    }

    /// `a / n` rounded down, of forms whose values are natural where it
    /// is read: `0` by zero, and otherwise an unknown `q` with
    /// `a - n·q >= 0` and `n·q + n - 1 - a >= 0`, guarded by `a >= 0` and
    /// `n >= 1` where they are not known, and `q = 0` where `n` is not
    /// above zero. A quotient and a remainder of the same forms share
    /// `q`.
    fn quotient(&mut self, a: Form, n: Form) -> Polynomial {
        if n.is_constant() && n.constant.is_zero() {
            return Polynomial::default();
        }
        single(self.quotient_unknown(a, n))
    }

    fn quotient_unknown(&mut self, a: Form, n: Form) -> u32 {
        let key = (QUOTIENT, vec![a.clone(), n.clone()]);
        if let Some(unknown) = self.made.get(&key) {
            return *unknown;
        }
        let q = self.new_unknown(None);
        self.made.insert(key, q);
        let times = multiplied(&self.polynomial_of(&n), &single(q));
        let times = self.form(times);
        let below = a.plus(&times.negated());
        let above = times
            .plus(&n)
            .plus(&Form::constant(Integer::from(-1)))
            .plus(&a.negated());
        let positive = n.plus(&Form::constant(Integer::from(-1)));
        let mut guards = guard(a.clone());
        guards.extend(guard(positive.clone()));
        self.say_made(Said::Guarded(Guarded {
            guards,
            terms: vec![below, above],
        }));
        if !never_negative(&positive) {
            self.say_made(Said::Guarded(Guarded {
                guards: vec![n.negated()],
                terms: vec![Form::unknown(q).negated()],
            }));
        }
        q
    }

    /// What `a / n` rounded down leaves: `a - n·q`, or `a` by zero. By a
    /// form that may be zero, an unknown `r`, `a - n·q` where `n >= 1` and
    /// `a` where `n <= 0`.
    fn remainder(&mut self, a: Form, n: Form) -> Polynomial {
        if n.is_constant() && n.constant.is_zero() {
            return self.polynomial_of(&a);
        }
        let positive = n.plus(&Form::constant(Integer::from(-1)));
        let q = self.quotient_unknown(a.clone(), n.clone());
        let mut left = self.polynomial_of(&a);
        add(
            &mut left,
            multiplied(&self.polynomial_of(&n), &single(q)),
            &Integer::from(-1),
        );
        if never_negative(&positive) {
            return left;
        }
        let key = (REMAINDER, vec![a.clone(), n.clone()]);
        if let Some(unknown) = self.made.get(&key) {
            return single(*unknown);
        }
        let r = self.new_unknown(None);
        self.made.insert(key, r);
        let left = self.form(left);
        for (positive, value) in [(positive, left), (n.negated(), a.clone())] {
            let difference = Form::unknown(r).plus(&value.negated());
            let mut guards = vec![positive];
            guards.extend(guard(a.clone()));
            self.say_made(Said::Guarded(Guarded {
                guards,
                terms: vec![difference.negated(), difference],
            }));
        }
        single(r)
    }

    /// A truncated difference of two forms: the number where both are
    /// closed, and the unknown of `truncated` otherwise.
    fn truncated_of(&mut self, a: Form, b: Form) -> Form {
        if a.is_constant() && b.is_constant() {
            let difference = a.constant.minus(&b.constant);
            return Form::constant(if difference.is_negative() {
                Integer::ZERO
            } else {
                difference
            });
        }
        self.truncated(a, b)
    }

    /// `truncated_difference(a, b)`: `a - b` where a fact this reading
    /// made states `a - b >= 0` with no guard, or where it is never below
    /// zero; otherwise an unknown `d` with its two guarded facts where it
    /// is new. Only what the reading made is looked at, so the hypotheses
    /// read change nothing here.
    fn truncated(&mut self, a: Form, b: Form) -> Form {
        let difference = a.plus(&b.negated());
        let stated = self
            .problem
            .facts
            .iter()
            .zip(&self.facts)
            .any(|(fact, source)| {
                *source == Source::Made
                    && fact.terms == difference.terms
                    && fact.constant <= difference.constant
            });
        if stated || never_negative(&difference) {
            return difference;
        }
        let key = (TRUNCATED, vec![a, b]);
        if let Some(unknown) = self.made.get(&key) {
            return Form::unknown(*unknown);
        }
        let unknown = self.new_unknown(None);
        self.made.insert(key, unknown);
        let d = Form::unknown(unknown);
        self.say_made(Said::Guarded(Guarded {
            guards: vec![difference.clone()],
            terms: vec![d.plus(&difference.negated()), difference.plus(&d.negated())],
        }));
        self.say_made(Said::Guarded(Guarded {
            guards: vec![negation(&difference)],
            terms: vec![d.negated()],
        }));
        Form::unknown(unknown)
    }

    /// The unknown of `half(n)`, with its two facts where it is new.
    fn half(&mut self, whole: Form) -> u32 {
        let key = (HALF, vec![whole.clone()]);
        if let Some(unknown) = self.made.get(&key) {
            return *unknown;
        }
        let unknown = self.new_unknown(None);
        self.made.insert(key, unknown);
        let twice = Form::unknown(unknown).times(&Integer::from(2));
        self.say_made(Said::Facts(vec![
            whole.plus(&twice.negated()),
            twice
                .plus(&Form::constant(Integer::ONE))
                .plus(&whole.negated()),
        ]));
        unknown
    }

    /// `quotient_count(a, d, q, u)` or, with `count` false,
    /// `remainder_count(a, d, u)`: where `u <= d` is known,
    /// `q + (a + d - u) / (d + 1)` and `d - (a + d - u) % (d + 1)`; on
    /// closed numbers what they compute. None for any other.
    fn counted(&mut self, forms: &[Form], count: bool) -> Option<Polynomial> {
        let [a, d, q, u] = forms else { return None };
        if forms.iter().all(Form::is_constant) {
            let (a, d, q, u) = (&a.constant, &d.constant, &q.constant, &u.constant);
            let one = Integer::ONE;
            let step = d.plus(&one);
            let (wraps, left) = if a <= u {
                (Integer::ZERO, u.minus(a))
            } else {
                let (times, rest) = a.minus(u).minus(&one).floor_divided(&step);
                (times.plus(&one), d.minus(&rest))
            };
            return Some(constant(if count { q.plus(&wraps) } else { left }));
        }
        let room = d.plus(&u.negated());
        if !never_negative(&room) {
            return None;
        }
        let steps = a.plus(&room);
        let step = d.plus(&Form::constant(Integer::ONE));
        if count {
            let mut read = self.quotient(steps, step);
            add(&mut read, self.polynomial_of(q), &Integer::ONE);
            Some(read)
        } else {
            let mut read = self.polynomial_of(d);
            let remainder = self.remainder(steps, step);
            add(&mut read, remainder, &Integer::from(-1));
            Some(read)
        }
    }

    /// A function of the `Integer` that reads the signs of its operands:
    /// in a case for each sign not known, each the polynomial its
    /// definition gives of the magnitudes (`library/prelude.lus`), over
    /// the quotients, remainders and truncated differences of those. One
    /// case is that polynomial; several are a new integer, `u - v`, with
    /// a guarded fact for each.
    fn by_signs(&mut self, function: Operation, x: Form, y: Form) -> Polynomial {
        let signed = |form: &Form| -> Vec<(bool, Option<Form>)> {
            if never_negative(form) {
                vec![(true, None)]
            } else if always_negative(form) {
                vec![(false, None)]
            } else {
                vec![(true, Some(form.clone())), (false, Some(negation(form)))]
            }
        };
        let natural_second = matches!(function, Operation::FlooredQuotient | Operation::Modulo);
        let first = signed(&x);
        let second = if natural_second {
            vec![(true, None)]
        } else {
            signed(&y)
        };
        let minus_one = Form::constant(Integer::from(-1));
        // `p` of `.Negative(p)`: `-1 - x`.
        let below = |form: &Form| minus_one.plus(&form.negated());
        let magnitude = |form: &Form, above: bool| {
            if above { form.clone() } else { form.negated() }
        };
        let mut cases = Vec::with_capacity(first.len() * second.len());
        for (x_above, x_guard) in &first {
            for (y_above, y_guard) in &second {
                let (a, n) = (magnitude(&x, *x_above), magnitude(&y, *y_above));
                let read = match function {
                    Operation::Quotient => {
                        let mut read = Polynomial::default();
                        let sign = if x_above == y_above { 1 } else { -1 };
                        add(&mut read, self.quotient(a, n), &Integer::from(sign));
                        read
                    }
                    Operation::Remainder => {
                        let mut read = Polynomial::default();
                        let sign = if *x_above { 1 } else { -1 };
                        add(&mut read, self.remainder(a, n), &Integer::from(sign));
                        read
                    }
                    Operation::FlooredQuotient if *x_above => self.quotient(x.clone(), y.clone()),
                    Operation::FlooredQuotient => {
                        let mut read = constant(Integer::from(-1));
                        add(
                            &mut read,
                            self.quotient(below(&x), y.clone()),
                            &Integer::from(-1),
                        );
                        read
                    }
                    Operation::Modulo if *x_above => self.remainder(x.clone(), y.clone()),
                    Operation::Modulo => {
                        let last = self.truncated_of(y.clone(), Form::constant(Integer::ONE));
                        let left = self.remainder(below(&x), y.clone());
                        let left = self.form(left);
                        let difference = self.truncated_of(last, left);
                        self.polynomial_of(&difference)
                    }
                    Operation::Minimum | Operation::Maximum => {
                        let least = function == Operation::Minimum;
                        match (*x_above, *y_above) {
                            (true, false) => self.polynomial_of(if least { &y } else { &x }),
                            (false, true) => self.polynomial_of(if least { &x } else { &y }),
                            // Of two naturals: the minimum `a - (a - b)`
                            // and the maximum `b + (a - b)`, truncated.
                            (true, true) => {
                                let extreme = self.natural_extreme(least, x.clone(), y.clone());
                                self.polynomial_of(&extreme)
                            }
                            // Of two below zero the lesser has the greater
                            // `p`: `.Negative` of the other extreme.
                            (false, false) => {
                                let p = self.natural_extreme(!least, below(&x), below(&y));
                                self.polynomial_of(&minus_one.plus(&p.negated()))
                            }
                        }
                    }
                    _ => Polynomial::default(),
                };
                let guards: Vec<Form> = x_guard.iter().chain(y_guard).cloned().collect();
                cases.push((guards, read));
            }
        }
        if let [(_, read)] = cases.as_slice() {
            return read.clone();
        }
        let key = (cases_tag(function), vec![x, y]);
        let above = match self.made.get(&key) {
            Some(above) => *above,
            None => {
                let above = self.new_unknown(None);
                self.new_unknown(None);
                self.made.insert(key, above);
                let value = Form::of(
                    Integer::ZERO,
                    vec![(above, Integer::ONE), (above + 1, Integer::from(-1))],
                );
                for (guards, read) in cases {
                    let difference = value.plus(&self.form(read).negated());
                    self.say_made(Said::Guarded(Guarded {
                        guards,
                        terms: vec![difference.negated(), difference],
                    }));
                }
                above
            }
        };
        atom_polynomial(above, Sort::Integer)
    }

    /// `natural_minimum(a, b)`, `a - (a - b)`, or `natural_maximum(a, b)`,
    /// `b + (a - b)`, as their definitions read.
    fn natural_extreme(&mut self, least: bool, a: Form, b: Form) -> Form {
        let over = self.truncated_of(a.clone(), b.clone());
        if least {
            self.truncated_of(a, over)
        } else {
            b.plus(&over)
        }
    }
}

fn constant(value: Integer) -> Polynomial {
    let mut polynomial = Polynomial::default();
    if !value.is_zero() {
        polynomial.insert(Vec::new(), Rational::whole(value));
    }
    polynomial
}

fn single(unknown: u32) -> Polynomial {
    let mut polynomial = Polynomial::default();
    polynomial.insert(vec![unknown], Rational::whole(Integer::ONE));
    polynomial
}

/// The polynomial of an atom of a sort: its unknown, and for the
/// `Integer` the difference of its two.
fn atom_polynomial(unknown: u32, sort: Sort) -> Polynomial {
    let mut polynomial = single(unknown);
    if sort == Sort::Integer {
        add(&mut polynomial, single(unknown + 1), &Integer::from(-1));
    }
    polynomial
}

fn add(polynomial: &mut Polynomial, other: Polynomial, times: &Integer) {
    let times = Rational::whole(times.clone());
    for (product, coefficient) in other {
        let sum = polynomial.get(&product).map_or_else(
            || coefficient.times(&times),
            |known| known.plus(&coefficient.times(&times)),
        );
        if sum.is_zero() {
            polynomial.remove(&product);
        } else {
            polynomial.insert(product, sum);
        }
    }
}

fn multiplied(left: &Polynomial, right: &Polynomial) -> Polynomial {
    let mut product = Polynomial::default();
    for (one, of_one) in left {
        for (other, of_other) in right {
            let mut factors = one.clone();
            factors.extend_from_slice(other);
            factors.sort_unstable();
            let mut term = Polynomial::default();
            term.insert(factors, of_one.times(of_other));
            add(&mut product, term, &Integer::ONE);
        }
    }
    product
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

/// The sort of each operand of an operation of the `Natural` or the
/// `Integer` read by its rule; none for one not read so.
fn sorts(operation: Operation, system: Sort) -> Option<&'static [Sort]> {
    Some(match (operation, system) {
        (Operation::Quotient | Operation::Remainder, Sort::Natural) => {
            &[Sort::Natural, Sort::Natural]
        }
        (Operation::Negation, Sort::Integer) => &[Sort::Integer],
        (
            Operation::Sum
            | Operation::Product { .. }
            | Operation::LessOrEqual { .. }
            | Operation::Quotient
            | Operation::Remainder
            | Operation::Minimum
            | Operation::Maximum,
            Sort::Integer,
        ) => &[Sort::Integer, Sort::Integer],
        (Operation::FlooredQuotient | Operation::Modulo, Sort::Integer) => {
            &[Sort::Integer, Sort::Natural]
        }
        _ => return None,
    })
}

/// The tag of an operation of the `Integer` read in cases (`by_signs`):
/// two calls of one operation on the same forms are one unknown.
fn cases_tag(operation: Operation) -> u8 {
    CASES
        + match operation {
            Operation::Quotient => 0,
            Operation::Remainder => 1,
            Operation::FlooredQuotient => 2,
            Operation::Modulo => 3,
            Operation::Minimum => 4,
            _ => 5,
        }
}

/// Whether a form is at least zero at every natural value of its
/// unknowns.
fn never_negative(form: &Form) -> bool {
    !form.constant.is_negative() && form.terms.iter().all(|(_, of)| !of.is_negative())
}

/// Whether a form is below zero at every natural value of its unknowns.
fn always_negative(form: &Form) -> bool {
    form.constant.is_negative() && form.terms.iter().all(|(_, of)| !of.is_positive())
}

/// The guards that a form is at least zero, none where it always is.
fn guard(form: Form) -> Vec<Form> {
    if never_negative(&form) {
        Vec::new()
    } else {
        vec![form]
    }
}

/// `-t - 1`: what a fact `t >= 0` that does not hold says.
fn negation(form: &Form) -> Form {
    form.negated().plus(&Form::constant(Integer::from(-1)))
}
