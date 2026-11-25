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

use luminus_rules::{FrozenArray, FrozenMap, InRun, Region, waits};
use luminus_structures::{Identified, Integer, Rational};
use luminus_terms::arithmetic::{Form, Guarded, Problem};
use luminus_terms::{Declaration, Known, Operation};

mod fractions;

use self::fractions::crossed;
pub(crate) use self::fractions::stated_law;

use crate::arithmetic::System;
use crate::certificate::Read;
use crate::convert::Comparison;
use crate::evaluate::Reader;
use crate::features::properties::depth::{Bound, Reach};
use crate::values::{Closure, Elimination, Head, HolesThrough, Node, Spine, Value};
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
    pub(crate) fn atom_unknowns(&self) -> &[(Value, u32)] {
        &self.atoms
    }
}

/// One unknown of the problem: the unknowns it is the product of, where
/// it is one, and whether it is of the rational sort.
#[derive(Clone, Copy)]
struct Unknown<'w> {
    factors: Option<&'w [u32]>,
    rational: bool,
}

/// What one reading read so far, and where it reads: a value of the
/// run's region, which each waiting function of the reading is handed
/// and gives back changed, and which its plain methods change between
/// waits. Each list is a `FrozenArray`, pushed in O(1) amortized and read
/// in place; each map and set a `FrozenMap`, O(log32 n) a read or an
/// insert. `finished` builds the problem from them, in order.
#[derive(Clone, Copy)]
pub(crate) struct State<'w> {
    region: Region<'w>,
    /// The variables in scope: those of the goal, and those a binder
    /// read inside a proposition opened.
    depth: u32,
    /// The types of the variables a binder read made, in order.
    bound: FrozenArray<'w, Value>,
    /// What each type a `depth` reads reaches, where it is given.
    depths: FrozenMap<'w, Identified<Value>, &'w Reach>,
    /// The types a `depth` reads that were not given, each with the
    /// types bound where it was met.
    wanted: FrozenArray<'w, (Value, FrozenArray<'w, Value>)>,
    /// The unknowns, by number.
    unknowns: FrozenArray<'w, Unknown<'w>>,
    /// The facts, in order: each form, whether it is strict, and where
    /// it was read.
    facts: FrozenArray<'w, (&'w Form, bool, Source)>,
    differences: FrozenArray<'w, (&'w Form, Source)>,
    guarded: FrozenArray<'w, (&'w Guarded, Source)>,
    /// The unknowns that stand for a product, in order, each with its
    /// factors.
    products: FrozenArray<'w, (u32, &'w [u32])>,
    /// The atoms met, each with its sort and its first unknown.
    atoms: FrozenArray<'w, (Value, Sort, u32)>,
    /// What each value met was read as, at a sort: a value met again is
    /// read once.
    read: FrozenMap<'w, (Identified<Value>, Sort), &'w Polynomial>,
    /// The unknown of each product of unknowns met.
    product_unknowns: FrozenMap<'w, &'w [u32], u32>,
    /// The calls read as unknowns: which call, and its operands.
    made: FrozenMap<'w, (u8, &'w [&'w Form]), u32>,
    /// Where what is read now comes from.
    source: Source,
    /// The fraction types met.
    fractions: FrozenArray<'w, fractions::FractionSort>,
    /// The unknowns of the rational sort above zero: an atom of a
    /// fraction type whose top is, and a product of those.
    positive: FrozenMap<'w, u32, ()>,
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

impl<'w> State<'w> {
    /// A reading in `region` under `depth` variables, the binders of a
    /// closed goal, given what the types a `depth` reads reach.
    fn new(
        region: Region<'w>,
        depth: u32,
        depths: FrozenMap<'w, Identified<Value>, &'w Reach>,
    ) -> Self {
        State {
            region,
            depth,
            bound: FrozenArray::new(),
            depths,
            wanted: FrozenArray::new(),
            unknowns: FrozenArray::new(),
            facts: FrozenArray::new(),
            differences: FrozenArray::new(),
            guarded: FrozenArray::new(),
            products: FrozenArray::new(),
            atoms: FrozenArray::new(),
            read: FrozenMap::new(),
            product_unknowns: FrozenMap::new(),
            made: FrozenMap::new(),
            source: Source::Goal,
            fractions: FrozenArray::new(),
            positive: FrozenMap::new(),
            goal: false,
        }
    }

    /// The reading, where it read all it was given and wants nothing:
    /// what it wants otherwise. O(the problem).
    fn finished(self) -> Result<Reading, Vec<Wanted>> {
        if !self.wanted.is_empty() {
            return Err(self
                .wanted
                .iter()
                .map(|&(of, bound)| Wanted {
                    of,
                    bound: bound.to_vec(),
                })
                .collect());
        }
        let problem = Problem {
            unknowns: self.unknown_count(),
            facts: self
                .facts
                .iter()
                .map(|(fact, ..)| (*fact).clone())
                .collect(),
            differences: self
                .differences
                .iter()
                .map(|(difference, _)| (*difference).clone())
                .collect(),
            guarded: self
                .guarded
                .iter()
                .map(|(guarded, _)| (*guarded).clone())
                .collect(),
            products: self
                .products
                .iter()
                .map(|&(unknown, factors)| (unknown, factors.to_vec()))
                .collect(),
            rational: self
                .unknowns
                .iter()
                .map(|unknown| unknown.rational)
                .collect(),
            strict: self.facts.iter().map(|&(_, strict, _)| strict).collect(),
        };
        Ok(Reading {
            problem,
            atoms: self
                .atoms
                .iter()
                .map(|&(atom, _, first)| (atom, first))
                .collect(),
            facts: self.facts.iter().map(|&(.., source)| source).collect(),
            differences: self.differences.iter().map(|&(_, source)| source).collect(),
            guarded: self.guarded.iter().map(|&(_, source)| source).collect(),
        })
    }

    /// A new variable of `type_`, after those in scope.
    fn variable(&mut self, store: &crate::values::Store, type_: Value) -> Value {
        let variable = store.variable(self.depth);
        self.depth += 1;
        self.bound = self.bound.push(self.region, type_);
        variable
    }

    /// The fraction type of the sort `sort`.
    fn fraction(&self, sort: u32) -> fractions::FractionSort {
        self.fractions[sort as usize]
    }

    fn unknown_count(&self) -> u32 {
        u32::try_from(self.unknowns.len()).expect("the unknowns are numbered by `u32`")
    }

    /// Whether an unknown is of the rational sort.
    fn is_rational(&self, unknown: u32) -> bool {
        self.unknowns
            .get(unknown as usize)
            .is_some_and(|unknown| unknown.rational)
    }

    /// Whether a form is of the rational sort: its unknowns are
    /// (`Problem::of_rationals`).
    fn of_rationals(&self, form: &Form) -> bool {
        form.terms
            .first()
            .is_some_and(|(unknown, _)| self.is_rational(*unknown))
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
                _ if forms.iter().any(|form| self.of_rationals(form)) => {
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
        if guards.iter().any(|guard| self.of_rationals(guard)) {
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
            (Said::Facts(terms), _, []) if terms.iter().any(|term| self.of_rationals(term)) => {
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
        (depth, depths): (u32, FrozenMap<'w, Identified<Value>, &'w Reach>),
        hypotheses: &'a [Value],
        goal: Value,
    ) -> Result<Result<Option<Reading>, Vec<Wanted>>, Wrong> {
        let state = State::new(self.reader.region, depth, depths);
        let (state, read) = self.read_all(state, hypotheses, goal).await?;
        Ok(state.finished().map(|reading| read.map(|()| reading)))
    }

    /// Reads `facts`, each a hypothesis, and no goal: for what the facts
    /// of a record leave its fields (`layout.rs`). A reading that wants
    /// what a type reaches says what it wants.
    #[waits]
    pub(crate) fn read_facts(
        self,
        facts: &'w [Value],
    ) -> Result<Result<Reading, Vec<Wanted>>, Wrong> {
        let mut state = State::new(self.reader.region, self.reader.depth, FrozenMap::new());
        for place in 0..facts.len() {
            state.source = Source::Hypothesis(place);
            let (read, said) = self.proposition(state, facts[place]).await?;
            state = read;
            state.say(said);
        }
        Ok(state.finished())
    }

    #[waits]
    fn read_all<'a>(
        self,
        state: State<'w>,
        hypotheses: &'a [Value],
        goal: Value,
    ) -> Result<(State<'w>, Option<()>), Wrong> {
        let mut state = state;
        for place in 0..hypotheses.len() {
            state.source = Source::Hypothesis(place);
            let (read, said) = self.proposition(state, hypotheses[place]).await?;
            state = read;
            state.say(said);
        }
        state.source = Source::Goal;
        // The binders of a goal of function type are hypotheses read
        // after every other, and its result is the goal.
        let mut goal = goal;
        loop {
            let (read, function) = self.goal_function(state, goal).await?;
            state = read;
            let Some((result, binders)) = function else {
                break;
            };
            for binder in binders {
                let (read, said) = self.proposition(state, *binder).await?;
                state = read;
                state.say(said);
            }
            goal = result;
        }
        state.goal = true;
        let (read, said) = self.proposition(state, goal).await?;
        state = read;
        let said = facts_of(said);
        state.goal = false;
        let negated = state.goal_negated(said);
        Ok((state, negated))
    }

    fn store(self) -> &'w crate::values::Store {
        self.reader.store()
    }

    /// The result of a goal that is a function type to a goal, and its
    /// binders, each binder a new variable. None for a goal that is a
    /// goal form as it stands, or that opens to no function type.
    #[waits]
    fn goal_function(
        self,
        state: State<'w>,
        goal: Value,
    ) -> Result<(State<'w>, Option<(Value, &'w [Value])>), Wrong> {
        let mut value = goal;
        loop {
            let read = self.reader.holes_read(value).await?;
            if self.is_goal_form(read).await? {
                return Ok((state, None));
            }
            match self.store().node(read) {
                Node::FunctionType { closure, .. } => {
                    let (state, types, values) = self.opened(state, closure).await?;
                    let result = self.reader.result(closure, values).await?;
                    return Ok((state, Some((result, types))));
                }
                Node::Waits { .. } => match self.reader.open(read.value()).await? {
                    Some(next) => value = next,
                    None => return Ok((state, None)),
                },
                _ => return Ok((state, None)),
            }
        }
    }

    /// The types of the binders of a function type or a tuple type, each
    /// under a new variable for those before it, and those variables.
    #[waits]
    fn opened(
        self,
        state: State<'w>,
        closure: Closure,
    ) -> Result<(State<'w>, &'w [Value], &'w [Value]), Wrong> {
        let mut state = state;
        let store = self.store();
        let count = self.reader.binders(closure);
        // The variables `variable` makes, in order: nothing between reads
        // another.
        let depth = state.depth;
        let values = self
            .reader
            .freeze_each((0..count).map(|place| store.variable(depth + place as u32)));
        let mut types = FrozenArray::new();
        for place in 0..count {
            let type_ = self.reader.binder_type(closure, &values[..place]).await?;
            types = types.push(self.reader, type_);
            state.variable(store, type_);
        }
        Ok((state, types.read(), values))
    }

    /// Whether a value, before a definition is opened, has the head of a
    /// goal form: an order of the `Natural`, an `Equal` or `Empty`.
    #[waits]
    fn is_goal_form(self, read: HolesThrough) -> Result<bool, Wrong> {
        if let Some((Operation::LessOrEqual { .. }, System::Natural, _)) =
            self.reader.operation(read.value()).await?
        {
            return Ok(true);
        }
        Ok(match self.store().node(read) {
            Node::Rigid { global, .. } => matches!(
                self.reader.known(global),
                Some(Known::Equal { .. } | Known::Empty)
            ),
            _ => false,
        })
    }

    /// What a proposition says, read by its head, opened a step at a time
    /// until a head says something.
    #[waits]
    fn proposition(self, state: State<'w>, type_: Value) -> Result<(State<'w>, Said), Wrong> {
        let mut state = state;
        let mut value = type_;
        loop {
            let read = self.reader.holes_read(value).await?;
            match self.said_at(state, read).await? {
                (said_by, Some(said)) => return Ok((said_by, said)),
                (said_by, None) => state = said_by,
            }
            match self.store().node(read) {
                Node::Waits { .. } => match self.reader.open(read.value()).await? {
                    Some(next) => value = next,
                    None => return Ok((state, Said::Nothing)),
                },
                _ => return Ok((state, Said::Nothing)),
            }
        }
    }

    /// What a proposition says at its head before a definition is
    /// opened: none at a head that says nothing yet, which is opened a
    /// step.
    #[waits]
    fn said_at(
        self,
        state: State<'w>,
        read: HolesThrough,
    ) -> Result<(State<'w>, Option<Said>), Wrong> {
        let store = self.store();
        let value = read.value();
        match store.node(read) {
            Node::Waits { .. } => {
                let order =
                    self.reader
                        .operation(value)
                        .await?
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
                        _ => return Ok((state, None)),
                    };
                    let Some([low, high]) = operands else {
                        return Ok((state, None));
                    };
                    let (state, low) = self.read_number(state, low, sort).await?;
                    let low = self.reader.own(low);
                    let (mut state, mut high) = self.read_number(state, high, sort).await?;
                    add(&mut high, low.clone(), &Integer::from(-1));
                    let form = state.form(high);
                    return Ok((state, Some(Said::Facts(vec![form]))));
                }
            }
            Node::Rigid { global, .. } => match self.reader.known(global) {
                Some(Known::Empty) => return Ok((state, Some(Said::Empty))),
                Some(Known::Unit) => return Ok((state, Some(Said::Holds))),
                Some(Known::Equal { .. }) => {
                    let (state, said) = self.equation(state, read).await?;
                    return Ok((state, Some(said)));
                }
                _ => {}
            },
            Node::FunctionType { closure, .. } => {
                let (state, said) = self.guarded_fact(state, closure).await?;
                return Ok((state, Some(said)));
            }
            Node::TupleType(_) => {}
            _ => return Ok((state, None)),
        }
        match self.fields(read).await? {
            Some((closure, before)) => {
                let (state, said) = self.read_fields(state, closure, before).await?;
                Ok((state, Some(said)))
            }
            None => Ok((state, None)),
        }
    }

    /// The binders of the fields of a tuple type or of a `type` of one
    /// constructor applied to its parameters, with the values they are
    /// read under before the first field: none for a tuple type, the
    /// parameters for a constructor. A `type` with an index is no record:
    /// which constructor a value is of says what its indices are.
    #[waits]
    fn fields(self, read: HolesThrough) -> Result<Option<(Closure, &'w [Value])>, Wrong> {
        let store = self.store();
        let (global, instance, arguments) = match store.node(read) {
            Node::TupleType(closure) => return Ok(Some((closure, &[]))),
            Node::Rigid {
                global,
                instance,
                arguments,
            } => (global, instance, store.list(arguments)),
            _ => return Ok(None),
        };
        let Some((Declaration::Former { parameters, .. }, _)) =
            self.reader.declaration(global).await?
        else {
            return Ok(None);
        };
        let block = self.reader.world.source(global.source);
        let [constructor] = *block.constructors(global.member) else {
            return Ok(None);
        };
        if arguments.len() != parameters as usize {
            return Ok(None);
        }
        let constructor = crate::values::Global {
            source: global.source,
            member: constructor,
        };
        let (declaration, source) = self
            .reader
            .declaration_whole(constructor)
            .await?
            .ok_or(Wrong::Malformed)?;
        let declared = self
            .reader
            .evaluate(
                source,
                instance,
                crate::values::Environment::EMPTY,
                declaration.type_(),
            )
            .await?;
        let declared = self.reader.weak_head(declared).await?;
        match store.node(declared) {
            Node::FunctionType { closure, .. } => Ok(Some((closure, arguments))),
            _ => Ok(None),
        }
    }

    /// What the fields of a record of propositions say, each under a new
    /// variable for those before it, the first read under `values`: all
    /// of it.
    #[waits]
    fn read_fields(
        self,
        state: State<'w>,
        closure: Closure,
        values: &'w [Value],
    ) -> Result<(State<'w>, Said), Wrong> {
        let mut state = state;
        let store = self.store();
        let mut values = FrozenArray::of(self.reader, values);
        let mut each = FrozenArray::new();
        for _ in values.len()..self.reader.binders(closure) {
            let field = self.reader.binder_type(closure, values.read()).await?;
            let (read, said) = self.proposition(state, field).await?;
            state = read;
            each = each.push(self.reader, self.reader.own(said));
            values = values.push(self.reader, state.variable(store, field));
        }
        let each = each.iter().map(|said| (*said).clone()).collect();
        Ok((state, Said::All(each)))
    }

    /// What an `Equal` says: two facts at the `Natural` or the
    /// `Integer`, and nothing at any other type.
    #[waits]
    fn equation(self, state: State<'w>, read: HolesThrough) -> Result<(State<'w>, Said), Wrong> {
        let mut state = state;
        let Node::Rigid { arguments, .. } = self.store().node(read) else {
            return Ok((state, Said::Nothing));
        };
        let [of, left, right] = *self.store().list(arguments) else {
            return Ok((state, Said::Nothing));
        };
        let of = self.reader.weak_head(of).await?;
        let reader = self.reader;
        let sort = match self.store().node(of) {
            Node::Rigid { global, .. } => match reader.known(global) {
                Some(Known::Natural) => Sort::Natural,
                Some(Known::Integer { .. }) => Sort::Integer,
                // A fraction type: two values of one ratio are one only by
                // their one spelling.
                _ => match state
                    .fraction_sort(reader, global)
                    .filter(|sort| !state.goal || state.fraction(*sort).one_spelling)
                {
                    Some(sort) => Sort::Fraction(sort),
                    None => return Ok((state, Said::Nothing)),
                },
            },
            _ => return Ok((state, Said::Nothing)),
        };
        let (state, left) = self.read_number(state, left, sort).await?;
        let left = self.reader.own(left);
        let (mut state, right) = self.read_number(state, right, sort).await?;
        let mut left = left.clone();
        add(&mut left, right, &Integer::from(-1));
        let form = state.form(left);
        Ok((state, Said::Facts(vec![form.negated(), form])))
    }

    /// What a function type says: where its binders are facts, a guarded
    /// fact whose terms are what its result says; to `Empty` from one
    /// fact, that fact's negation, and from one `Equal`, a difference.
    #[waits]
    fn guarded_fact(self, state: State<'w>, closure: Closure) -> Result<(State<'w>, Said), Wrong> {
        let mut state = state;
        let store = self.store();
        let (mut guards, mut strict, mut differences) =
            (FrozenArray::new(), FrozenArray::new(), FrozenArray::new());
        let mut values = FrozenArray::new();
        for _ in 0..self.reader.binders(closure) {
            let binder = self.reader.binder_type(closure, values.read()).await?;
            let (read, said) = self.proposition(state, binder).await?;
            state = read;
            let region = self.reader.region;
            match crossed(facts_of(said)) {
                Said::Facts(forms) => {
                    for form in forms {
                        guards = guards.push(region, region.own(form));
                    }
                }
                Said::Strict(forms) => {
                    for form in forms {
                        strict = strict.push(region, region.own(form));
                    }
                }
                Said::Difference(form) => differences = differences.push(region, region.own(form)),
                _ => return Ok((state, Said::Nothing)),
            }
            values = values.push(region, state.variable(store, binder));
        }
        let result = self.reader.result(closure, values.read()).await?;
        let (mut state, said) = self.proposition(state, result).await?;
        let owned = |forms: FrozenArray<'w, &'w Form>| -> Vec<Form> {
            forms.iter().map(|form| (*form).clone()).collect()
        };
        let parts = (owned(guards), owned(strict), owned(differences));
        let said = state.guarded(parts, said);
        Ok((state, said))
    }

    /// A number read at a sort, or what it was read as where it was met
    /// before.
    #[waits]
    fn read_number(
        self,
        state: State<'w>,
        value: Value,
        sort: Sort,
    ) -> Result<(State<'w>, Polynomial), Wrong> {
        if let Some(read) = state.read.get(&(Identified(value), sort)) {
            return Ok((state, read.clone()));
        }
        let (mut state, read) = self.read_number_once(state, value, sort).await?;
        state.read = state.read.insert(
            state.region,
            (Identified(value), sort),
            state.region.own(read.clone()),
        );
        Ok((state, read))
    }

    #[waits]
    fn read_number_once(
        self,
        state: State<'w>,
        met: Value,
        sort: Sort,
    ) -> Result<(State<'w>, Polynomial), Wrong> {
        if let Sort::Fraction(fraction) = sort {
            return self.read_fraction(state, met, fraction).await;
        }
        let mut state = state;
        let mut value = met;
        loop {
            let store = self.store();
            let read = self.reader.holes_read(value).await?;
            match store.node(read) {
                Node::Natural { magnitude, .. } => {
                    let read = constant(Integer::from_natural(store.words(magnitude)));
                    return Ok((state, read));
                }
                Node::Offset { by, rest, .. } => {
                    let (state, mut read) = self.read_number(state, rest, sort).await?;
                    add(
                        &mut read,
                        constant(Integer::from_natural(store.words(by))),
                        &Integer::ONE,
                    );
                    return Ok((state, read));
                }
                Node::Rigid { .. } => {
                    if let Some((number, field)) = self.reader.integer_constructor(read).await? {
                        let (state, field) = self.read_number(state, field, Sort::Natural).await?;
                        if number == 0 {
                            return Ok((state, field));
                        }
                        let mut negative = constant(Integer::from(-1));
                        add(&mut negative, field, &Integer::from(-1));
                        return Ok((state, negative));
                    }
                }
                _ => {}
            }
            let counted =
                self.reader
                    .applied(read)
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
                Some(Counted::Depth(depth, of)) => {
                    let (read, number) = self.read_depth(state, depth, of).await?;
                    state = read;
                    match number {
                        Some(number) => return Ok((state, number)),
                        None => break,
                    }
                }
                Some(Counted::Nodes(nodes, of, counted)) => {
                    let (read, number) = self.read_nodes(state, nodes, of, counted).await?;
                    state = read;
                    match number {
                        Some(number) => return Ok((state, number)),
                        None => break,
                    }
                }
                None => {}
            }
            let operation =
                self.reader
                    .operation(read.value())
                    .await?
                    .map(|(operation, system, operands)| {
                        (operation, system, self.reader.freeze(&operands))
                    });
            if let Some((operation, system, operands)) = operation {
                let (read, number) = self.operation(state, operation, system, operands).await?;
                state = read;
                if let Some(number) = number {
                    return Ok((state, number));
                }
            }
            match self.reader.open(read.value()).await? {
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
        state: State<'w>,
        depth: (crate::values::Global, crate::values::Instance),
        of: Value,
    ) -> Result<(State<'w>, Option<Polynomial>), Wrong> {
        let mut state = state;
        let bounds = match state.depths.get(&Identified(of)) {
            Some(Reach::Bounds(bounds)) => bounds.as_slice(),
            Some(_) => return Ok((state, None)),
            None => {
                state.wanted = state.wanted.push(state.region, (of, state.bound));
                return Ok((state, Some(Polynomial::default())));
            }
        };
        let whole = self.reader.weak_head(of).await?;
        let mut largest: Option<&'w Form> = None;
        for bound in bounds {
            let (read, number) = match *bound {
                Bound::Number(number) => self.read_number(state, number, Sort::Natural).await?,
                Bound::Part(part) => {
                    if self
                        .reader
                        .compare(state.depth, whole.value(), part, Comparison::Same)
                        .await?
                    {
                        return Ok((state, None));
                    }
                    // A part nothing computes reaches itself: its `depth`
                    // is an atom.
                    state.depths = state.depths.insert(
                        state.region,
                        Identified(part),
                        state.region.own(Reach::Atom),
                    );
                    let store = self.store();
                    let applied = Elimination::Apply(store.values(&[part]));
                    let part_depth = store.value(Node::Waits {
                        head: Head::Global(depth.0, depth.1).into(),
                        spine: store.extend(Spine::NONE, applied),
                    });
                    self.read_number(state, part_depth, Sort::Natural).await?
                }
            };
            state = read;
            let number = state.form(number);
            let extreme = match largest {
                None => number,
                Some(before) => state.natural_extreme(false, before.clone(), number),
            };
            largest = Some(state.region.own(extreme));
        }
        let read = match largest {
            None => Polynomial::default(),
            Some(largest) => state.polynomial_of(largest),
        };
        Ok((state, Some(read)))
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
        state: State<'w>,
        nodes: (crate::values::Global, crate::values::Instance),
        of: Value,
        counted: Value,
    ) -> Result<(State<'w>, Option<Polynomial>), Wrong> {
        let mut state = state;
        let store = self.store();
        let reader = self.reader;
        let of = reader.weak_head(of).await?;
        let Node::Rigid { global: former, .. } = store.node(of) else {
            return Ok((state, None));
        };
        if !matches!(
            reader.declaration(former).await?,
            Some((Declaration::Former { .. }, _))
        ) || matches!(reader.known(former), Some(Known::Quotient { .. }))
            || reader.is_proposition(of.value()).await?
        {
            return Ok((state, None));
        }
        let nodes_of = move |type_: Value, value: Value| {
            let applied = Elimination::Apply(store.values(&[type_, value]));
            store.value(Node::Waits {
                head: Head::Global(nodes.0, nodes.1).into(),
                spine: store.extend(Spine::NONE, applied),
            })
        };
        let counted = reader.weak_head(counted).await?;
        match store.node(counted) {
            Node::Natural { magnitude, .. } => {
                let mut read = constant(Integer::from_natural(store.words(magnitude)));
                add(&mut read, constant(Integer::ONE), &Integer::ONE);
                return Ok((state, Some(read)));
            }
            Node::Offset { by, rest, .. } => {
                let (state, mut read) = self
                    .read_number(state, nodes_of(of.value(), rest), Sort::Natural)
                    .await?;
                add(
                    &mut read,
                    constant(Integer::from_natural(store.words(by))),
                    &Integer::ONE,
                );
                return Ok((state, Some(read)));
            }
            _ => {}
        }
        let Some((constructor, instance, arguments)) =
            reader
                .rigid_parts(counted)
                .map(|(constructor, instance, arguments)| {
                    (constructor, instance, reader.freeze(&arguments))
                })
        else {
            return Ok((state, None));
        };
        let Some((
            Declaration::Constructor {
                former: of_former, ..
            },
            _,
        )) = reader.declaration(constructor).await?
        else {
            return Ok((state, None));
        };
        if of_former != former.member || constructor.source != former.source {
            return Err(Wrong::Malformed);
        }
        let parameters = reader.parameters_of_constructor(constructor).await? as usize;
        // The `nodes` of each field, added in order once all are read.
        let mut parts = FrozenArray::new();
        let declared = reader.declared_type(constructor, instance).await?;
        let declared = reader.weak_head(declared).await?;
        if let Node::FunctionType { closure, .. } = store.node(declared) {
            for position in parameters..arguments.len() {
                let field_type = reader.binder_type(closure, &arguments[..position]).await?;
                let (read, part) = self
                    .read_number(
                        state,
                        nodes_of(field_type, arguments[position]),
                        Sort::Natural,
                    )
                    .await?;
                state = read;
                parts = parts.push(reader, reader.own(part));
            }
        }
        let mut read = constant(Integer::ONE);
        for part in parts.iter() {
            add(&mut read, (*part).clone(), &Integer::ONE);
        }
        Ok((state, Some(read)))
    }

    /// A call of an operation of the `Natural` or the `Integer` read by
    /// its rule: none for one that is not, which is opened.
    #[waits]
    fn operation(
        self,
        state: State<'w>,
        operation: Operation,
        system: System,
        operands: &'w [Value],
    ) -> Result<(State<'w>, Option<Polynomial>), Wrong> {
        let system = match system {
            System::Natural => Sort::Natural,
            System::Integer => Sort::Integer,
            System::Fraction => return Ok((state, None)),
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
                if operands.len() != arity {
                    return Ok((state, None));
                }
                let naturals = &[Sort::Natural; 4][..arity];
                let (mut state, read) = self.read_numbers(state, operands, naturals).await?;
                let number = state.computed(operation, read);
                return Ok((state, number));
            }
        }
        if matches!(operation, Operation::LessOrEqual { .. }) {
            return Ok((state, None));
        }
        let Some(sorts) = sorts(operation, system).filter(|sorts| sorts.len() == operands.len())
        else {
            return Ok((state, None));
        };
        let (mut state, read) = self.read_numbers(state, operands, sorts).await?;
        let number = state.interpret(operation, system, read);
        Ok((state, Some(number)))
    }

    /// The numbers `operands` are, each read at its sort in `sorts`, in
    /// order.
    #[waits]
    fn read_numbers<'a>(
        self,
        state: State<'w>,
        operands: &'w [Value],
        sorts: &'a [Sort],
    ) -> Result<(State<'w>, Vec<Polynomial>), Wrong> {
        let mut state = state;
        let mut read = FrozenArray::new();
        for index in 0..sorts.len() {
            let (next, number) = self
                .read_number(state, operands[index], sorts[index])
                .await?;
            state = next;
            read = read.push(self.reader, self.reader.own(number));
        }
        let read = read.iter().map(|number| (*number).clone()).collect();
        Ok((state, read))
    }

    /// An atom: the value as it was met, one unknown with each atom of
    /// its sort it converts with.
    #[waits]
    fn atom(
        self,
        state: State<'w>,
        met: Value,
        sort: Sort,
    ) -> Result<(State<'w>, Polynomial), Wrong> {
        let mut state = state;
        let mut found = None;
        for &(atom, of, unknown) in state.atoms.read() {
            if of == sort
                && self
                    .reader
                    .compare(state.depth, atom, met, Comparison::Same)
                    .await?
            {
                found = Some(unknown);
                break;
            }
        }
        let first = match found {
            Some(first) => first,
            None => {
                let first = state.new_unknown(None, false);
                if sort == Sort::Integer {
                    state.new_unknown(None, false);
                }
                state.atoms = state.atoms.push(state.region, (met, sort, first));
                first
            }
        };
        Ok((state, atom_polynomial(first, sort)))
    }
}

impl<'w> State<'w> {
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

    /// A new unknown, the product of `factors` where they are given, of
    /// the rational sort where `rational`.
    fn new_unknown(&mut self, factors: Option<&'w [u32]>, rational: bool) -> u32 {
        let unknown = self.unknown_count();
        self.unknowns = self
            .unknowns
            .push(self.region, Unknown { factors, rational });
        unknown
    }

    /// A new unknown of the rational sort.
    fn new_rational(&mut self) -> u32 {
        self.new_unknown(None, true)
    }

    fn fact(&mut self, form: Form) {
        let form = self.region.own(form);
        self.facts = self.facts.push(self.region, (form, false, self.source));
    }

    /// A fact of the rational sort above zero.
    fn strict_fact(&mut self, form: Form) {
        let form = self.region.own(form);
        self.facts = self.facts.push(self.region, (form, true, self.source));
    }

    /// Whether an unknown of the rational sort is known above zero.
    fn is_positive(&self, unknown: u32) -> bool {
        self.positive.get(&unknown).is_some()
    }

    /// That an unknown of the rational sort is above zero, which the
    /// reading made.
    fn positive_made(&mut self, unknown: u32) {
        self.positive = self.positive.insert(self.region, unknown, ());
        let source = std::mem::replace(&mut self.source, Source::Made);
        self.strict_fact(Form::of(Integer::ZERO, vec![(unknown, Integer::ONE)]));
        self.source = source;
    }

    /// Where a fact does not hold: of the rational sort the opposite,
    /// above zero where it was at least zero and at least zero where it
    /// was above; of the integer sort, `-f - 1 >= 0`.
    fn negated(&self, form: &Form, strict: bool) -> Said {
        if self.of_rationals(form) {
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
                    let form = self.region.own(form);
                    self.differences = self.differences.push(self.region, (form, self.source));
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
        let guarded = self.region.own(Guarded {
            guards,
            terms: guarded.terms,
        });
        self.guarded = self.guarded.push(self.region, (guarded, self.source));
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
                    let unknown = match self.product_unknowns.get(&product.as_slice()) {
                        Some(unknown) => unknown,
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
        let rational = product.iter().all(|factor| self.is_rational(*factor));
        let factors = self.region.freeze(&product);
        let unknown = self.new_unknown(Some(factors), rational);
        self.products = self.products.push(self.region, (unknown, factors));
        if rational && factors.iter().all(|factor| self.is_positive(*factor)) {
            self.positive_made(unknown);
        }
        self.product_unknowns = self.product_unknowns.insert(self.region, factors, unknown);
        unknown
    }

    /// The unknown made for a call of `tag` on `operands`, where one is.
    fn made_unknown(&self, tag: u8, operands: &[&Form]) -> Option<u32> {
        self.made.get(&(tag, operands))
    }

    /// That `unknown` is made for a call of `tag` on `operands`.
    fn make(&mut self, tag: u8, operands: &[&Form], unknown: u32) {
        let region = self.region;
        let operands: Vec<&'w Form> = operands
            .iter()
            .map(|operand| region.own((*operand).clone()))
            .collect();
        self.made = self
            .made
            .insert(region, (tag, region.freeze(&operands)), unknown);
    }

    /// The polynomial of a form, each unknown that stands for a product
    /// written as its factors, so a product is never the factor of
    /// another.
    fn polynomial_of(&self, form: &Form) -> Polynomial {
        let mut polynomial = constant(form.constant.clone());
        for (unknown, coefficient) in &form.terms {
            let monomial = match self.unknowns[*unknown as usize].factors {
                Some(factors) => factors.to_vec(),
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
        if let Some(unknown) = self.made_unknown(QUOTIENT, &[&a, &n]) {
            return unknown;
        }
        let q = self.new_unknown(None, false);
        self.make(QUOTIENT, &[&a, &n], q);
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
        if let Some(unknown) = self.made_unknown(REMAINDER, &[&a, &n]) {
            return single(unknown);
        }
        let r = self.new_unknown(None, false);
        self.make(REMAINDER, &[&a, &n], r);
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
        let stated = self.facts.iter().any(|(fact, _, source)| {
            *source == Source::Made
                && fact.terms == difference.terms
                && fact.constant <= difference.constant
        });
        if stated || never_negative(&difference) {
            return difference;
        }
        if let Some(unknown) = self.made_unknown(TRUNCATED, &[&a, &b]) {
            return Form::unknown(unknown);
        }
        let unknown = self.new_unknown(None, false);
        self.make(TRUNCATED, &[&a, &b], unknown);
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
        if let Some(unknown) = self.made_unknown(HALF, &[&whole]) {
            return unknown;
        }
        let unknown = self.new_unknown(None, false);
        self.make(HALF, &[&whole], unknown);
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
        let tag = cases_tag(function);
        let above = match self.made_unknown(tag, &[&x, &y]) {
            Some(above) => above,
            None => {
                let above = self.new_unknown(None, false);
                self.new_unknown(None, false);
                self.make(tag, &[&x, &y], above);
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
