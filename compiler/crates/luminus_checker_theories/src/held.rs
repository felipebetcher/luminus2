//! The problem of decided arithmetic one question holds
//! (`language/proofs.md`, Decided arithmetic, and Decided equality, Two
//! procedures): its hypotheses read into one problem as each comes, each
//! once, what the checker makes of the atoms read beside them, and each
//! goal stated over them and taken back.
//!
//! **What the sources do.** An SMT solver keeps one problem across the
//! questions asked of a context: what a context asserts is added once,
//! a question is pushed and popped, and the terms a theory does not read
//! are atoms it is given once, by the congruence closure that names them
//! (Nelson and Oppen, "Simplification by cooperating decision
//! procedures", 1979; de Moura and Bjørner, "Z3: An Efficient SMT
//! Solver", 2008, its push and pop over one e-graph and one simplex).
//! Whether two terms the theories share are one is not asked pair by
//! pair: a model of the arithmetic tells which pairs may be one at all,
//! two terms of different values in it are not, and only a pair of equal
//! values is asked (de Moura and Bjørner, "Model-based Theory
//! Combination", SMT 2007; cvc5's care graph narrows the pairs the same
//! way). Lean's `omega` and `linarith` read their atoms into a table that
//! compares a new atom with each one before it up to definitional
//! equality, once per call of the tactic, and read every hypothesis again
//! at each call; `grind` keeps one e-graph for a goal, puts each term in a
//! canonical form first and finds it by its shape, so that two terms
//! equal only after computing are one where their canonical forms are.
//! Rocq's `lia` reads its atoms into a table the same way as `omega`.
//! Here an atom is found by its shape (`luminus_rules_conversion`,
//! `reader.rs`, An atom found; `luminus_values`, `shape.rs`), as
//! `grind` finds a term, and a value whose shape is new by its key
//! (`luminus_rules_conversion`, `atom_keys.rs`), which two atoms that convert
//! share, and is compared by conversion with the atoms of its key alone,
//! once in a problem, which `language/proofs.md` asks ("Two atoms of one
//! type are one unknown when they convert") and no shape says. The
//! problem is held, so that comparison is made once for the question
//! and not again for each goal and pair it asks.
//!
//! **The algorithm.** A problem is a reading kept open (`HeldReading`)
//! and the hypotheses it read, by their place. Each hypothesis given is
//! read once, and once for the question where the goal before it in
//! the question was given it too: a goal one level down the search reads
//! only the hypothesis its level adds (`luminus_checker_goals`,
//! `hypotheses_read.rs`). Each atom new to it is then given, once, what the checker
//! states of it (`decided.rs`): its range where it is the number of a
//! view, the bound of an address in hand, the facts of the tokens at it,
//! the bounds of a `depth`, the step of a `length` of an array, and what
//! the rules with a condition prove of it (`conditional.rs`); each is a
//! hypothesis read in turn, until none is new. A goal is read into it
//! twice: its numbers first, which stay, so their atoms are given what
//! the checker states of them; then its statement, inside
//! `HeldReading::aside`, which is searched and taken back (`ask`). A pair of numbers the closure
//! asks of (`equality/exchange.rs`, `exchanged`) is read the same way, each
//! number once, and first looked at in a solution of the problem with no
//! goal (`pair`), kept while the problem does not change: two numbers of
//! different values in it are not proved one, two of one value are not
//! proved apart, and only the pair it leaves open is searched. Where the
//! question has no operation left a search would stop where it begins,
//! and none is made.
//!
//! Nothing here is evidence: a goal refuted names the hypotheses its
//! certificate reads, which are read alone again and searched again into
//! the certificate the rules check (`decided.rs`).
//!
//! Time: each hypothesis read once, the reading of a value O(its heads),
//! each new atom keyed and compared by conversion with the atoms of its
//! key, once in the problem; each goal and each pair asked its own
//! statement and one search; a pair whose numbers the kept solution
//! tells apart or one, two lookups and no search; a search of the
//! problem with no goal each time the problem grew and a pair is asked.
//! Space: the problem, its hypotheses, the numbers read, and one
//! solution.

use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_goals::hypotheses_read::HypothesesRead;
use luminus_decision_procedures::{Answer as Searched, decide};
use luminus_rules::HoldsConverting;
use luminus_rules::terms::arithmetic::Form;
use luminus_rules::{Budget, HeldGoal, Local, ProofStep, Reading, StandsFor, Value};
use luminus_structures::{Integer, Map, Rational};

use luminus_checker_goals::goal::Goal;
use luminus_checker_goals::view::Searching;
use luminus_checker_state::checker::{Answered as _, Stopping};

/// The problem one question holds.
pub(crate) struct Held {
    /// The reading, and each hypothesis read, by its place: those given,
    /// then what the checker made of them, in the order read; those
    /// given kept for the next goal of the question
    /// (`luminus_checker_goals`, `hypotheses_read.rs`).
    read: HypothesesRead,
    /// How many unknowns were given what the checker states of their
    /// atoms: those before this.
    stated: usize,
    /// The addresses whose bound was stated.
    bounded: Vec<Local>,
    /// What the facts of tokens tried (`token_facts.rs`).
    facts: Option<crate::token_facts::Facts>,
    /// The proofs of the conditions the rules' instances rest on, each a
    /// step before the proof that reads them.
    pub(crate) conditions: Vec<ProofStep>,
    /// The conditions neither proved nor refuted.
    pub(crate) undecided: Vec<Value>,
    /// The budget the rules' instances spent, where they did.
    pub(crate) stopped: Option<Budget>,
    /// The hypotheses given by whoever asks pairs: none until a pair is
    /// asked (`given`).
    given: bool,
    /// How many of the equations the closure shared were read (`told`).
    told: usize,
    /// A solution of the problem with no goal, and the size of the
    /// problem it is of; none where it has none the pairs may read.
    solution: Option<(Size, Option<Vec<Rational>>)>,
    /// Each number a pair was asked of, by its type and value, as a form
    /// of the problem.
    // tidy(table): an answer read again: the form of a number asked of, by its type and value, read
    // once into the problem of one question; no unknown is solved while the question is asked, so
    // the form found stays the one the number reads as
    numbers: Map<(Value, Value), Option<Form>>,
}

/// How large a problem is: what a solution of it was found for.
type Size = (u32, usize, usize, usize);

/// What a goal asked of a problem gave.
pub(crate) enum Asked {
    /// Refuted: the places of the hypotheses its certificate read.
    Refuted(Vec<usize>),
    /// A solution: what each unknown stands for and its value, whether a
    /// product of the problem has another value than its factors give,
    /// whether the goal read a `depth`, and the places of the
    /// hypotheses the problem read.
    Holds(Box<Solved>),
    /// The search spent its budget.
    Stopped,
}

/// A solution of a problem and what its message reads.
pub(crate) struct Solved {
    pub(crate) unknowns: Vec<StandsFor>,
    pub(crate) values: Vec<Rational>,
    pub(crate) broken: bool,
    pub(crate) depth: bool,
    pub(crate) places: Vec<usize>,
}

impl Held {
    /// A problem of no hypothesis, which no goal after it shares.
    pub(crate) fn new() -> Self {
        Self::over(HypothesesRead::new(None))
    }

    /// A problem over the hypotheses the goals of the question in work
    /// were given (`given`).
    pub(crate) fn over(read: HypothesesRead) -> Self {
        Self {
            read,
            stated: 0,
            bounded: Vec::new(),
            facts: None,
            conditions: Vec::new(),
            undecided: Vec::new(),
            stopped: None,
            given: false,
            told: 0,
            solution: None,
            numbers: Map::default(),
        }
    }

    /// What it read, for the next goal of the question.
    pub(crate) fn into_read(self) -> HypothesesRead {
        self.read
    }

    /// Each hypothesis read, by its place.
    pub(crate) fn hypotheses(&self) -> &[(Value, Value)] {
        self.read.hypotheses()
    }

    /// What was read.
    pub(crate) fn reading(&self) -> &Reading {
        self.read.reading().reading()
    }

    /// Reads hypotheses not read yet, then states what the checker makes
    /// of the atoms they bring (`stated`). `rules` is the stepping of the
    /// rules with a condition, where they are matched here and not in a
    /// closure that tells the problem what they prove.
    pub(crate) fn extend(
        &mut self,
        check: &mut Searching<'_, '_>,
        goal: &Goal<'_>,
        hypotheses: impl IntoIterator<Item = (Value, Value)>,
        rules: Option<&mut crate::conditional::Stepping>,
    ) -> Stopping<()> {
        self.read_each(check, hypotheses)?;
        self.state(check, goal, rules)
    }

    /// Reads the hypotheses a goal is given, then states what the
    /// checker makes of the atoms they bring, as `extend` does: those
    /// the goals before it in the question were given and it begins
    /// with are read already (`HypothesesRead::begin`).
    pub(crate) fn extend_given(
        &mut self,
        check: &mut Searching<'_, '_>,
        goal: &Goal<'_>,
        given: &[(Value, Value)],
        rules: Option<&mut crate::conditional::Stepping>,
    ) -> Stopping<()> {
        let read = match check.checker.rules.limits().tuning.shortcuts.hypotheses {
            true => self.read.begin(given),
            false => self.read.begin(&[]),
        };
        for &hypothesis in &given[read..] {
            self.read_one(check, hypothesis)?;
            let settled = check
                .checker
                .rules
                .converting()
                .unknown_left(hypothesis.1)?
                .is_none();
            self.read.given_read(hypothesis, settled);
        }
        self.state(check, goal, rules)
    }

    fn read_each(
        &mut self,
        check: &mut Searching<'_, '_>,
        hypotheses: impl IntoIterator<Item = (Value, Value)>,
    ) -> Stopping<()> {
        for hypothesis in hypotheses {
            self.read_one(check, hypothesis)?;
        }
        Ok(())
    }

    /// Reads a hypothesis, where it was not read.
    fn read_one(
        &mut self,
        check: &mut Searching<'_, '_>,
        hypothesis: (Value, Value),
    ) -> Stopping<()> {
        if self.read.is_new(hypothesis) {
            check
                .checker
                .rules
                .converting()
                .read_held_hypothesis(self.read.reading_mut(), hypothesis.1)?;
        }
        Ok(())
    }

    /// What the checker states of each atom read since it last did, read
    /// in turn, until it states nothing new (`decided.rs`, What the
    /// checker adds to the scope). A step of a length brings atoms of its
    /// own, which are stepped in turn: each is a part of the list before
    /// it, so the steps end.
    fn state(
        &mut self,
        check: &mut Searching<'_, '_>,
        goal: &Goal<'_>,
        mut rules: Option<&mut crate::conditional::Stepping>,
    ) -> Stopping<()> {
        loop {
            if self.stopped.is_some() {
                return Ok(());
            }
            let unknowns = self.read.reading().reading().unknowns.len();
            if self.stated == unknowns {
                return Ok(());
            }
            let new: Vec<StandsFor> =
                self.read.reading().reading().unknowns[self.stated..].to_vec();
            self.stated = unknowns;
            let mut made = crate::decided::ranges(&mut check.asking(), &new)?;
            made.extend(crate::decided::in_hand_bounds(
                &mut check.asking(),
                &new,
                &mut self.bounded,
            )?);
            let facts = self.facts.get_or_insert_default();
            made.extend(crate::token_facts::of_atoms(check, &new, facts)?);
            made.extend(luminus_checker_goals::lemmas::length_steps(
                &mut check.asking(),
                &new,
            )?);
            if let Some(stepping) = rules.as_deref_mut() {
                let roots = crate::decided::typed_atoms(&mut check.asking(), &new)?;
                if !roots.is_empty() {
                    let mut steps = crate::conditional::steps(check, goal, &roots, stepping)?;
                    if let Some(budget) = steps.stopped {
                        self.stopped = Some(budget);
                        return Ok(());
                    }
                    made.append(&mut steps.shared);
                    self.undecided.append(&mut steps.undecided);
                    steps.proof_placed(&mut self.conditions);
                }
            }
            self.read_each(check, made)?;
        }
    }

    /// The numbers of a goal read, and what the checker states of their
    /// atoms: the goal opened once, which `ask` states. None where it
    /// meets an unknown.
    pub(crate) fn terms(
        &mut self,
        check: &mut Searching<'_, '_>,
        goal: &Goal<'_>,
        type_: Value,
        rules: Option<&mut crate::conditional::Stepping>,
    ) -> Stopping<Option<HeldGoal>> {
        let opened = check.checker.rules.converting().held_goal(type_)?;
        if !check
            .checker
            .rules
            .converting()
            .read_held_terms(self.read.reading_mut(), &opened)?
        {
            return Ok(None);
        }
        self.state(check, goal, rules)?;
        Ok(Some(opened))
    }

    /// A goal stated over the problem, searched within the operations the
    /// question has left, and taken back. None where it is no goal form.
    pub(crate) fn ask(
        &mut self,
        check: &mut Searching<'_, '_>,
        goal: &Goal<'_>,
        opened: &HeldGoal,
    ) -> Stopping<Option<Asked>> {
        self.read.reading_mut().aside(|held| {
            if !check
                .checker
                .rules
                .converting()
                .read_held_goal(held, opened)?
            {
                return Ok(None);
            }
            let reading = held.reading();
            let searched = decide(
                &reading.problem,
                luminus_checker_goals::goal::budget(check, goal)?.operations(),
            );
            let asked = match searched {
                Searched::Refuted(certificate) => {
                    luminus_rules::refutes(&reading.problem, &certificate)
                        .answer()
                        .map(|read| Asked::Refuted(reading.named(&read)))
                }
                Searched::Holds(values) => Some(Asked::Holds(Box::new(Solved {
                    broken: products_broken(reading, &values),
                    depth: reading.depth,
                    unknowns: reading.unknowns.clone(),
                    places: places_read(reading),
                    values,
                }))),
                Searched::Stopped => Some(Asked::Stopped),
            };
            match asked {
                Some(asked) => Ok(Some(asked)),
                None => Err(crate::decided::fault(check.checker, goal.at())),
            }
        })
    }

    /// The hypotheses the pairs are asked under, read where none were:
    /// those of the question with what the checker makes of them through
    /// views, as the arithmetic reads them (`decided.rs`,
    /// `through_views`), and then each equation the closure shared with
    /// the arithmetic not read yet. What the rules with a condition prove
    /// comes through the equations shared, so none is matched here.
    pub(crate) fn given(
        &mut self,
        check: &mut Searching<'_, '_>,
        goal: &Goal<'_>,
        hypotheses: &[(Value, Value)],
        shared: &[(Value, Value)],
    ) -> Stopping<()> {
        if !self.given {
            self.given = true;
            let through_views = crate::decided::through_views(&mut check.asking(), hypotheses)?;
            self.read_each(check, hypotheses.iter().copied().chain(through_views))?;
        }
        let told = self.told.min(shared.len());
        self.told = shared.len();
        self.read_each(check, shared[told..].iter().copied())?;
        self.state(check, goal, None)
    }

    /// A number as a form of the problem, read once: its atoms stay
    /// read, with what the checker states of them. None where it is of
    /// no number type the reading reads, or meets an unknown.
    fn number(
        &mut self,
        check: &mut Searching<'_, '_>,
        goal: &Goal<'_>,
        of: Value,
        value: Value,
    ) -> Stopping<Option<Form>> {
        if let Some(form) = self.numbers.get(&(of, value)) {
            return Ok(form.clone());
        }
        let form = check.checker.rules.converting().read_held_number(
            self.read.reading_mut(),
            of,
            value,
        )?;
        self.numbers.insert((of, value), form.clone());
        self.state(check, goal, None)?;
        Ok(form)
    }

    /// How two numbers of a type stand in a solution of the problem with
    /// no goal: one value (true) or two (false). None where the problem
    /// has no solution that respects its products, or a number is not
    /// read.
    pub(crate) fn pair(
        &mut self,
        check: &mut Searching<'_, '_>,
        goal: &Goal<'_>,
        of: Value,
        (left, right): (Value, Value),
    ) -> Stopping<Option<bool>> {
        // With no operation left no solution is found: nothing is read.
        if *luminus_checker_goals::goal::budget(check, goal)?.operations() == 0 {
            return Ok(None);
        }
        let (Some(one), Some(other)) = (
            self.number(check, goal, of, left)?,
            self.number(check, goal, of, right)?,
        ) else {
            return Ok(None);
        };
        let Some(values) = self.solution(check, goal)? else {
            return Ok(None);
        };
        Ok(match (value_of(&one, values), value_of(&other, values)) {
            (Some(one), Some(other)) => Some(one == other),
            _ => None,
        })
    }

    /// Whether the problem refutes a goal, which is read as `ask` reads
    /// it. A search that spends the operations of the question, or one
    /// asked with none left, is the bound passed and no answer
    /// (`language/errors.md`, Limits).
    pub(crate) fn refutes(
        &mut self,
        check: &mut Searching<'_, '_>,
        goal: &Goal<'_>,
        type_: Value,
    ) -> Stopping<bool> {
        let passed = || luminus_rules::Wrong::Bound(Budget::Operations).into();
        if *luminus_checker_goals::goal::budget(check, goal)?.operations() == 0 {
            return Err(passed());
        }
        let Some(opened) = self.terms(check, goal, type_, None)? else {
            return Ok(false);
        };
        match self.ask(check, goal, &opened)? {
            Some(Asked::Refuted(_)) => Ok(true),
            Some(Asked::Stopped) => Err(passed()),
            Some(Asked::Holds(_)) | None => Ok(false),
        }
    }

    /// A solution of the problem with no goal, found again only where the
    /// problem grew: none where it is refuted, the search stopped, or its
    /// values give a product another value than its factors, so that it
    /// is no solution of what the problem stands for.
    fn solution(
        &mut self,
        check: &mut Searching<'_, '_>,
        goal: &Goal<'_>,
    ) -> Stopping<Option<&[Rational]>> {
        let problem = &self.read.reading().reading().problem;
        let size = (
            problem.unknowns,
            problem.facts.len(),
            problem.differences.len(),
            problem.guarded.len(),
        );
        if self.solution.as_ref().is_none_or(|(at, _)| *at != size) {
            if *luminus_checker_goals::goal::budget(check, goal)?.operations() == 0 {
                return Ok(None);
            }
            let reading = self.read.reading().reading();
            let found = match decide(
                &reading.problem,
                luminus_checker_goals::goal::budget(check, goal)?.operations(),
            ) {
                Searched::Holds(values) if !products_broken(reading, &values) => Some(values),
                Searched::Refuted(_) | Searched::Holds(_) | Searched::Stopped => None,
            };
            self.solution = Some((size, found));
        }
        Ok(self
            .solution
            .as_ref()
            .and_then(|(_, values)| values.as_deref()))
    }
}

/// The value of a form at values of its unknowns; none where it names an
/// unknown they have no value for.
fn value_of(form: &Form, values: &[Rational]) -> Option<Rational> {
    let mut sum = Rational::whole(form.constant.clone());
    for (unknown, coefficient) in &form.terms {
        let value = values.get(*unknown as usize)?;
        sum = sum.plus(&value.times(&Rational::whole(coefficient.clone())));
    }
    Some(sum)
}

/// Whether values give a product of unknowns another value than the
/// product of its factors.
fn products_broken(reading: &Reading, values: &[Rational]) -> bool {
    reading
        .unknowns
        .iter()
        .enumerate()
        .any(|(unknown, stands)| match stands {
            StandsFor::Product(factors) => {
                let mut product = Rational::whole(Integer::ONE);
                for factor in factors {
                    product = product.times(&values[*factor as usize]);
                }
                product != values[unknown]
            }
            StandsFor::Natural(_)
            | StandsFor::Above(_)
            | StandsFor::Below(_)
            | StandsFor::Made
            | StandsFor::Fraction(_) => false,
        })
}

/// The places of the hypotheses a problem read, each once, in the order
/// of its statements.
fn places_read(reading: &Reading) -> Vec<usize> {
    let mut places = Vec::new();
    for source in reading
        .facts
        .iter()
        .chain(&reading.differences)
        .chain(&reading.guarded)
    {
        if let luminus_rules::Source::Hypothesis(place) = source
            && !places.contains(place)
        {
            places.push(*place);
        }
    }
    places
}
