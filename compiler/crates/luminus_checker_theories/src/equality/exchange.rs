//! The search of decided equality: the closure of the hypotheses and the
//! goal (`search`), and what it and the arithmetic tell each other
//! (`Exchange`), with the two numbers the closure asks of the arithmetic
//! (`numbers_equal`, `numbers_apart`).
//!
//! **Numbers** (`language/proofs.md`, Two procedures). The closure and
//! the arithmetic tell each other what they find until neither finds
//! more (`exchanged`), as Nelson and Oppen combine two procedures. A
//! node of a number type the arithmetic reads is a term both see. A call
//! of an operation of a number is read as that call and not as what it
//! opens to, so `p + q` of a fraction type is one number of the
//! arithmetic and not the parts of the fraction (the purification of
//! Nelson and Oppen, with the node as the new name). Of each class, each
//! node the two share is stated to the arithmetic equal to the first of
//! its class, a proof the closure writes, so `Equal(.Some(a), .Some(b +
//! 1))` gives it `a == b + 1` (`shared`). Where the arithmetic read a
//! problem, the nodes it shares are its atoms, the numbers it is asked
//! of, the nodes it reads as more than an atom
//! (`Check::read_as_more_than_an_atom`) and their numbers; a call of no
//! number of its own, as a call the rules with a condition make, is the
//! closure's alone, so it is told one equation where the closure merged
//! many (`Exchange::read_by_the_arithmetic`). With no reading, every
//! number node is shared. The proof of an equation stated is a hole the
//! closure solves, or, where its explanation reads an instance of a rule
//! with a condition, a step after the conditions (`stated_equal`). Where two calls would be one but for two
//! numbers (`Closure::numbers_asked`, the care graph of cvc5), the
//! arithmetic is asked of the two, of the one problem the question holds
//! with the hypotheses in scope and what was stated (`held.rs`): a
//! solution of it that gives the two other values says they are not
//! one, one that gives them one value that they are not apart, and only
//! what it leaves open is searched. An equation it decides is proved,
//! quietly, as a goal of its own (`decided.rs`), and given back to the
//! closure. Two values of a type with a view are asked by their numbers
//! through it (`numbers_of_pair`), and an equation of the numbers the
//! arithmetic proves makes them one by the injectivity of the view
//! (`Role::ViewInjective`); two values the closure makes one are stated
//! to it as the equation of their numbers (`Role::ViewEqual`, `shared`):
//! an equation of such a type is read through the view, as Lean's
//! `grind` reads a type with `ToInt`. A member with no body, as `natural`
//! of a fixed integer, is a head as a call that does not unfold is.
//!
//! **What it names for cases.** Where the goal is not proved, the closure
//! names the variable each inverted call in a class with a constructor
//! waits on, and the pairs of numbers the arithmetic did not decide
//! (`splits_named`), and the values it read, where cases look
//! (`calls_read`).
//!
//! Time: the rounds of the exchange, each the closure over the nodes and
//! what the arithmetic is asked of the pairs it names; a pair asked once a
//! round. Space: the equations stated and their steps.

use super::*;
use luminus_checker_goals::said::Place;

/// The closure of the hypotheses and the goal, and the proof it finds.
// tidy(decides converts_with_parts_open): decided equality reads a goal: two sides that convert
pub(super) fn search(
    check: &mut Searching<'_, '_>,
    lemmas: &Lemmas,
    opened: &Opened,
    hypotheses: &[(Value, Value)],
    rules: (&goal::Goal<'_>, &mut crate::conditional::Matching),
) -> Stopping<Searched> {
    // Two sides that convert are one: `.Reflexivity`, as a proof written
    // by hand is, whatever the closure reads of them. So are two proofs of
    // one proposition, whatever builds them: there `Equal` is `Unit`
    // (`Check::values_at`), which the rules read `.Reflexivity` at.
    if let Goal::Equal { of, left, right } = opened.goal
        && (matches!(
            check.checker.rules.converting().values_at(of)?,
            Some(luminus_rules::ValuesAt::One)
        ) || check.asking().converts_with_parts_open(left, right)?)
    {
        return Ok(Searched::Found(
            Vec::new(),
            Part::Value(reflexivity(&mut check.asking(), lemmas, opened)?),
        ));
    }
    let mut reader = new_reader();
    let (goal, sides) = match opened.goal {
        Goal::Equal { of, left, right } => {
            let left_node = intern(check, &mut reader, left, of)?;
            let right_node = intern(check, &mut reader, right, of)?;
            (Some((left_node, right_node)), vec![left, right])
        }
        Goal::Empty => (None, Vec::new()),
    };
    let (asked, matching) = rules;
    let Scope {
        closed,
        mut exchange,
        mut held,
    } = read_scope(
        check,
        &mut reader,
        lemmas,
        hypotheses,
        (&sides, goal),
        (asked, &mut *matching),
    )?;
    if let Some(budget) = matching.steps.stopped {
        return Ok(Searched::Stopped(budget));
    }
    // What was stated to the arithmetic stands after the conditions its
    // explanations read, and before the proof that reads it.
    matching.steps.place(exchange.take_steps());
    let conflict = match closed {
        Closed::Contradiction(conflict) => Some(conflict),
        Closed::Stopped => return Ok(Searched::Stopped(Budget::Merges)),
        Closed::Consistent => None,
    };
    let mut writing = Writing {
        steps: Vec::new(),
        placed: Map::default(),
    };
    let result = match (conflict, goal) {
        (Some(conflict), _) => {
            let empty = refuted(check, &mut reader, lemmas, &mut writing, &conflict)?;
            match opened.goal {
                Goal::Empty => empty,
                Goal::Equal { of, left, right } => {
                    let motive = luminus_checker_unification::unify::applied(
                        &mut check.asking(),
                        luminus_rules::Callee::Member(lemmas.equal),
                        &[of, left, right],
                    )?
                    .0;
                    Part::NoBranch {
                        scrutinee: Box::new(empty),
                        motive: Box::new(Part::Value(motive)),
                    }
                }
            }
        }
        (None, Some((left, right))) if left == right => {
            Part::Value(reflexivity(&mut check.asking(), lemmas, opened)?)
        }
        (None, Some((left, right))) if reader.closure.equal(left, right) => {
            let (steps, last) = reader.closure.explain(left, right).expect("one class");
            let place = written(check, &reader, lemmas, &mut writing, &steps, last)?;
            Part::Step(place)
        }
        (None, Some((left, right))) => {
            let splits = splits_named(
                check,
                &reader,
                lemmas,
                (hypotheses, &mut held, asked),
                &exchange,
                &[left, right],
            )?;
            let read = calls_read(&reader);
            return Ok(Searched::Unproved(
                differ_at(&reader, left, right),
                read,
                splits,
            ));
        }
        (None, None) => {
            // A contradiction is asked of the differences and exclusions.
            let mut roots = Vec::new();
            for place in 0..reader.differences.len() as u32 {
                let (left, right) = reader.closure.difference_given(place);
                roots.extend([left, right]);
            }
            for place in 0..reader.exclusions.len() as u32 {
                roots.push(reader.closure.exclusion_given(place));
            }
            let splits = splits_named(
                check,
                &reader,
                lemmas,
                (hypotheses, &mut held, asked),
                &exchange,
                &roots,
            )?;
            let read = calls_read(&reader);
            return Ok(Searched::Unproved(Place::unsaid(), read, splits));
        }
    };
    Ok(Searched::Found(writing.steps, result))
}

/// What the closure and the arithmetic told each other in one search
/// (`language/proofs.md`, Decided equality, Two procedures).
#[derive(Default)]
pub(crate) struct Exchange {
    /// The equations of numbers stated to the arithmetic, each a local
    /// a step of `steps` names and its type.
    pub(super) shared: Vec<(Value, Value)>,
    /// The steps that prove what was stated, not yet taken into the proof
    /// of the goal, which they stand before (`take_steps`).
    steps: Vec<ProofStep>,
    /// Of each node, an earlier node the arithmetic knows it equal to:
    /// a forest whose trees are what it knows, by a hypothesis it reads,
    /// an equation stated or one it proved.
    known: Vec<u32>,
    /// The nodes that are atoms the arithmetic read, or a number asked
    /// of it: with what it interprets, the terms the two share
    /// (`read_by_the_arithmetic`). None where nothing read the atoms,
    /// and every number is one.
    // tidy(table): no answer: the nodes the arithmetic read as atoms, or a number asked of it, in
    // one search
    atoms: Option<Set<Node>>,
    /// Whether the arithmetic reads each node as more than an atom
    /// (`Check::read_as_more_than_an_atom`).
    // tidy(table): an answer read again: whether the arithmetic reads a node as more than an atom,
    // by the node of the one reader of the search, whose value and type the search does not change
    interpreted: Map<Node, bool>,
    /// Each pair of numbers asked of the arithmetic, with how many
    /// equations had been stated when it was asked: asked again only once
    /// more are.
    // tidy(table): an answer read again: a pair asked of the arithmetic, with how many equations
    // were stated when it was asked: asked again once more are, so the answer stands only over what
    // it read
    asked: Map<(Node, Node), usize>,
    /// The pairs of calls asked cast.
    cast: Vec<(Node, Node)>,
    /// The pairs asked of the arithmetic that it did not prove equal.
    undecided: Vec<(Node, Node)>,
    /// Each call made equal to what it computes to, with the nodes put
    /// in place of its arguments (`reduced`).
    // tidy(table): no answer: the calls made equal to what they compute to, so each is made once
    pub(super) reduced: Set<Vec<u32>>,
    /// Whether each node is of a number type the arithmetic reads.
    // tidy(table): an answer read again: whether a node is of a number type the arithmetic reads,
    // by the node of the one reader of the search, whose type the search does not change
    numbers: Map<Node, bool>,
    /// The view of the type of each node that is no number, where it has
    /// one: the arithmetic reads a value of it by its number.
    // tidy(table): an answer read again: the view of the type of a node, by the node of the one
    // reader of the search, whose type the search does not change
    views: Map<Node, Option<luminus_checker_unification::views::ViewOf>>,
}

impl Exchange {
    /// An exchange whose arithmetic reads a problem: the nodes it shares
    /// are the atoms of that problem (`atom_read`) and what it
    /// interprets.
    pub(crate) fn of_a_reading() -> Self {
        Self {
            atoms: Some(Set::default()),
            ..Self::default()
        }
    }

    /// A node the arithmetic read as an atom of its problem.
    pub(crate) fn atom_read(&mut self, node: Node) {
        if let Some(atoms) = self.atoms.as_mut() {
            atoms.insert(node);
        }
    }

    /// The equations stated to the arithmetic, from the place given on.
    pub(super) fn shared_from(&self, place: usize) -> &[(Value, Value)] {
        &self.shared[place..]
    }

    /// The steps that prove the equations stated since they were last
    /// taken: they stand in the proof of the goal before what reads them.
    pub(super) fn take_steps(&mut self) -> Vec<ProofStep> {
        std::mem::take(&mut self.steps)
    }

    /// How many equations were stated to the arithmetic.
    pub(super) fn shared_count(&self) -> usize {
        self.shared.len()
    }

    fn root(&mut self, node: Node) -> u32 {
        while self.known.len() <= node.0 as usize {
            self.known.push(self.known.len() as u32);
        }
        let mut at = node.0;
        while self.known[at as usize] != at {
            let up = self.known[at as usize];
            self.known[at as usize] = self.known[up as usize];
            at = up;
        }
        at
    }

    /// Records that the arithmetic knows two nodes equal: whether it did
    /// not before.
    fn know(&mut self, left: Node, right: Node) -> bool {
        let (left, right) = (self.root(left), self.root(right));
        if left == right {
            return false;
        }
        let (low, high) = if left < right {
            (left, right)
        } else {
            (right, left)
        };
        self.known[high as usize] = low;
        true
    }

    /// Records that the arithmetic reads the equations given to the
    /// closure from the place given on, which are hypotheses: it knows
    /// their sides equal, those of a type with a view by their numbers
    /// (`decided.rs`, `through_views`), and is not told them again.
    pub(super) fn hypotheses_given(
        &mut self,
        check: &mut Searching<'_, '_>,
        reader: &Reader,
        from: u32,
    ) -> Stopping<()> {
        for place in from..reader.closure.given_count() {
            let (left, right) = reader.closure.given(place);
            if self.is_number(check, reader, left)? || self.view(check, reader, left)?.is_some() {
                self.know(left, right);
            }
        }
        Ok(())
    }

    /// The view of the type of a node that is no number, where it has
    /// one. Asked of the table once for each node.
    fn view(
        &mut self,
        check: &mut Searching<'_, '_>,
        reader: &Reader,
        node: Node,
    ) -> Stopping<Option<luminus_checker_unification::views::ViewOf>> {
        if let Some(&view) = self.views.get(&node) {
            return Ok(view);
        }
        let view = match self.is_number(check, reader, node)? {
            true => None,
            false => luminus_checker_unification::views::view_of(
                &mut check.asking(),
                reader.nodes[node.0 as usize].type_,
            )?,
        };
        self.views.insert(node, view);
        Ok(view)
    }

    fn is_number(
        &mut self,
        check: &mut Searching<'_, '_>,
        reader: &Reader,
        node: Node,
    ) -> Stopping<bool> {
        if let Some(&number) = self.numbers.get(&node) {
            return Ok(number);
        }
        let number = is_number_type(check.checker(), reader.nodes[node.0 as usize].type_)?;
        self.numbers.insert(node, number);
        Ok(number)
    }

    /// Whether the arithmetic reads a node as more than an atom: a
    /// number, an operation, a quotient. Asked of the reading once.
    fn is_interpreted(
        &mut self,
        check: &mut Searching<'_, '_>,
        reader: &Reader,
        node: Node,
    ) -> Stopping<bool> {
        if let Some(&interpreted) = self.interpreted.get(&node) {
            return Ok(interpreted);
        }
        let read = &reader.nodes[node.0 as usize];
        let interpreted = check
            .checker
            .rules
            .converting()
            .read_as_more_than_an_atom(read.type_, read.value)?;
        self.interpreted.insert(node, interpreted);
        Ok(interpreted)
    }

    /// The terms the closure and the arithmetic share (Nelson and Oppen's
    /// shared variables, after purification): the atoms the arithmetic
    /// read, the numbers it was asked of, each node of a number it
    /// interprets, and the numbers such a node is made of, which it reads
    /// as atoms of their own. A value of a type with a view is read by its
    /// number: one asked of, and one a node read is made of, as `x` in
    /// `natural(x)`. With no reading, every number and every value of a
    /// type with a view. A node's arguments are read before it, so one
    /// walk from the last node marks them. O(the nodes), each asked of the
    /// reading and of the table of views once.
    fn read_by_the_arithmetic(
        &mut self,
        check: &mut Searching<'_, '_>,
        reader: &Reader,
    ) -> Stopping<Vec<bool>> {
        let count = reader.nodes.len();
        let mut read = vec![false; count];
        for at in (0..count).rev() {
            let node = Node(at as u32);
            let number = self.is_number(check, reader, node)?;
            if !number && self.view(check, reader, node)?.is_none() {
                read[at] = false;
                continue;
            }
            let Some(atoms) = &self.atoms else {
                read[at] = true;
                continue;
            };
            let atom = atoms.contains(&node);
            if !number {
                read[at] = read[at] || atom;
                continue;
            }
            let interpreted = self.is_interpreted(check, reader, node)?;
            read[at] = read[at] || atom || interpreted;
            let Some((_, arguments)) = reader.closure.applied(node) else {
                continue;
            };
            if read[at] {
                for &argument in arguments {
                    if interpreted || self.view(check, reader, argument)?.is_some() {
                        read[argument.0 as usize] = true;
                    }
                }
            }
        }
        Ok(read)
    }
}

/// Whether a type is a number the arithmetic reads: the `Natural`, the
/// `Integer`, a fraction type.
fn is_number_type(check: &mut Checker<'_>, type_: Value) -> Stopping<bool> {
    Ok(matches!(
        check.rules.converting().numeric(type_).refused_as_none()?,
        Some(Numeric::Natural | Numeric::Integer | Numeric::Part | Numeric::Rational)
    ))
}

/// Whether the arithmetic is asked of two arguments of a type where they
/// alone keep two calls apart (`Position::Compared`, `number`): a number
/// it reads, or a type with a view, whose values it reads by their
/// numbers (`language/proofs.md`, Two procedures).
pub(super) fn is_asked_of_the_arithmetic(
    check: &mut Asking<'_, '_>,
    type_: Value,
) -> Stopping<bool> {
    Ok(is_number_type(check.checker(), type_)?
        || luminus_checker_unification::views::view_of(&mut check.asking(), type_)?.is_some())
}

/// What the arithmetic is asked of for a pair of nodes that would make
/// two calls one (`Closure::numbers_asked`): the type and the two values,
/// the nodes' own where they are numbers, and where their type has a view
/// their numbers through it, with the view (`language/proofs.md`, Two
/// procedures: an equation of a type with a view is read through the
/// view). Three lookups and two applications for a view.
fn numbers_of_pair(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    left: Node,
    right: Node,
) -> Stopping<(
    [Value; 3],
    Option<luminus_checker_unification::views::ViewOf>,
)> {
    let (of, one, other) = (
        reader.nodes[left.0 as usize].type_,
        reader.nodes[left.0 as usize].value,
        reader.nodes[right.0 as usize].value,
    );
    if is_number_type(check.checker(), of)? {
        return Ok(([of, one, other], None));
    }
    let Some(view) = luminus_checker_unification::views::view_of(&mut check.asking(), of)? else {
        return Ok(([of, one, other], None));
    };
    let one = luminus_checker_unification::views::number(&mut check.asking(), view, one)?;
    let other = luminus_checker_unification::views::number(&mut check.asking(), view, other)?;
    Ok(([view.system, one, other], Some(view)))
}

/// The closure and the arithmetic, each told what the other found until
/// neither finds more (Nelson and Oppen, "Simplification by cooperating
/// decision procedures", TOPLAS 1(2), 1979). Where a pair is asked of
/// the arithmetic, of each class the closure makes, each node the two
/// share is stated equal to the first of its class first, a proof the
/// closure writes (`shared`), so `Equal(.Some(a), .Some(b + 1))` gives
/// the arithmetic `a == b + 1`. Each pair of numbers
/// that would make two calls one (`Closure::numbers_asked`, the care
/// graph of cvc5) is asked of the arithmetic with the hypotheses and what
/// was stated, and an equation it proves is given back to the closure
/// with its `decided` term. Arguments of two calls one but at a cast
/// position are cast (`arguments_cast`). Only equalities are shared:
/// a disjunction of them is split by cases (`cases.rs`).
///
/// Each round merges a class or ends, so the rounds are at most the
/// classes of numbers; a round is one close of the closure and one
/// search of the arithmetic for each pair asked anew or since more was
/// stated. It ends where the goal's two sides meet, at a contradiction,
/// or at the budget of merges.
pub(super) fn exchanged(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    (hypotheses, held): (&[(Value, Value)], &mut crate::held::Held),
    exchange: &mut Exchange,
    goal: Option<(Node, Node)>,
    (asked, mut matching): (&goal::Goal<'_>, Option<&mut crate::conditional::Matching>),
) -> Stopping<Closed> {
    loop {
        match reader.closure.close(check.checker.rules.limits().merges) {
            Closed::Consistent => {}
            stopped @ (Closed::Contradiction(_) | Closed::Stopped) => return Ok(stopped),
        }
        if let Some((left, right)) = goal
            && reader.closure.equal(left, right)
        {
            return Ok(Closed::Consistent);
        }
        let mut new = reduced(check, reader, lemmas, exchange)?;
        // What the arithmetic is asked of, it reads: the closure tells it
        // what it proves of the terms they share first, and only where
        // something is asked.
        let numbers_asked = reader.closure.numbers_asked();
        if !numbers_asked.is_empty() {
            for &(left, right) in &numbers_asked {
                exchange.atom_read(left);
                exchange.atom_read(right);
            }
            shared(check, reader, lemmas, exchange)?;
        }
        for (left, right) in numbers_asked {
            if exchange.asked.get(&(left, right)) == Some(&exchange.shared.len()) {
                continue;
            }
            exchange.asked.insert((left, right), exchange.shared.len());
            let pair = Pair {
                held: &mut *held,
                asked,
                hypotheses,
                shared: &exchange.shared,
            };
            if let Some(proof) = numbers_equal(check, reader, lemmas, pair, left, right)? {
                exchange.know(left, right);
                let place = reader.closure.equation(left, right);
                debug_assert_eq!(place as usize, reader.equations.len());
                reader.equations.push(proof);
                new = true;
            } else if !exchange.undecided.contains(&(left, right)) {
                exchange.undecided.push((left, right));
            }
        }
        // Two calls one but at a cast position: the argument of the one
        // cast to the type of the other's, read as a node.
        for (left, right) in reader.closure.casts_asked() {
            if exchange.cast.contains(&(left, right)) {
                continue;
            }
            exchange.cast.push((left, right));
            if let Some(casts) = arguments_cast(check, reader, left, right)? {
                reader.closure.cast_congruence(left, right, casts);
                new = true;
            }
        }
        // The rules with a condition, matched modulo the classes as they
        // stand; each instance an equation given.
        if let Some(matching) = matching.as_deref_mut() {
            if crate::conditional::instances(check, asked, reader, matching)? {
                new = true;
            }
            // What the checker knows of the tokens at the nodes read
            // (`token_facts.rs`): instances of the same rounds.
            if crate::token_facts::instances(check, reader, &mut matching.facts)? {
                new = true;
            }
            if matching.facts.tried() as u64 > check.checker.rules.limits().merges {
                matching.steps.stopped = Some(Budget::Merges);
            }
            if matching.steps.stopped.is_some() {
                return Ok(Closed::Consistent);
            }
        }
        if !new {
            return Ok(Closed::Consistent);
        }
    }
}

/// The values the closure read that are no constructor, each once: what
/// a `match` may wait on, where cases look first (`Failure::Refuted`,
/// `read`), so that they walk no term twice. O(the nodes).
fn calls_read(reader: &Reader) -> Vec<Value> {
    (0..reader.nodes.len())
        .filter(|&at| {
            reader
                .closure
                .applied(Node(at as u32))
                .is_none_or(|(head, _)| reader.closure.head_form(head).constructor.is_none())
        })
        .map(|at| reader.nodes[at].value)
        .collect()
}

/// The nodes under the roots: each node of the class of one, and each
/// argument of such a node, down. Only a pair of numbers among them can
/// make two calls one that bear on what the roots ask. O(the nodes).
// tidy(ends): each node once, by `below`
fn below_roots(reader: &Reader, roots: &[Node]) -> Vec<bool> {
    let mut below = vec![false; reader.nodes.len()];
    let mut work: Vec<Node> = roots.to_vec();
    while let Some(node) = work.pop() {
        if below[node.0 as usize] {
            continue;
        }
        for &member in reader.closure.class_of(node) {
            if below[member.0 as usize] {
                continue;
            }
            below[member.0 as usize] = true;
            if let Some((_, arguments)) = reader.closure.applied(member) {
                work.extend(arguments.iter().copied());
            }
        }
    }
    below
}

/// The splits the closure names for cases where it does not prove its
/// goal (`goal::Split`): first the variable each inverted call waits
/// on, where the call is in a class with a constructor; then each pair
/// of numbers the arithmetic proves neither equal nor apart and the
/// closure did not make one, under the roots (`below_roots`). O(the calls in a class with a constructor, each inverted
/// once by `cases::inverse`, and the pairs).
pub(super) fn splits_named(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    (hypotheses, held, asked): (&[(Value, Value)], &mut crate::held::Held, &goal::Goal<'_>),
    exchange: &Exchange,
    roots: &[Node],
) -> Stopping<Vec<Split>> {
    let mut splits = Vec::new();
    let mut inverted: Vec<Local> = Vec::new();
    for at in 0..reader.nodes.len() {
        let node = Node(at as u32);
        let Some((head, _)) = reader.closure.applied(node) else {
            continue;
        };
        if reader.closure.head_form(head).constructor.is_some()
            || reader.closure.constructor_in(node).is_none()
        {
            continue;
        }
        let call = reader.nodes[at].value;
        if let Some((variable, _)) = luminus_checker_goals::case_readers::inverse(check, call)?
            && !inverted.contains(&variable)
        {
            inverted.push(variable);
            splits.push(Split::Inverted(variable));
        }
    }
    let below = below_roots(reader, roots);
    for &(left, right) in &exchange.undecided {
        if reader.closure.equal(left, right) || !(below[left.0 as usize] || below[right.0 as usize])
        {
            continue;
        }
        // Two numbers the arithmetic proves apart need no split.
        let pair = Pair {
            held: &mut *held,
            asked,
            hypotheses,
            shared: &exchange.shared,
        };
        if numbers_apart(check, reader, lemmas, pair, left, right)? {
            continue;
        }
        // Two values of a type with a view are split on their numbers,
        // whose equation the arithmetic reads in each branch.
        let ([of, left, right], _) = numbers_of_pair(check, reader, left, right)?;
        splits.push(Split::Equality { of, left, right });
    }
    Ok(splits)
}

/// States to the arithmetic, of each class, each term the two share
/// (`Exchange::read_by_the_arithmetic`) it does not know equal to the
/// first of its class; of two values of a type with a view, that their
/// numbers are equal (`Role::ViewEqual`). O(the nodes, and the
/// explanation of each equation stated).
pub(super) fn shared(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    exchange: &mut Exchange,
) -> Stopping<()> {
    let read = exchange.read_by_the_arithmetic(check, reader)?;
    let mut firsts: Map<Node, Node> = Map::default();
    for (at, &read) in read.iter().enumerate() {
        if !read {
            continue;
        }
        let node = Node(at as u32);
        let name = reader.closure.class_name(node);
        let Some(&first) = firsts.get(&name) else {
            firsts.insert(name, node);
            continue;
        };
        if !exchange.know(first, node) {
            continue;
        }
        let Some(proof) = stated_equal(check, reader, lemmas, (first, node), &mut exchange.steps)?
        else {
            continue;
        };
        let stated = match exchange.view(check, reader, node)? {
            None => Some(proof),
            Some(view) => luminus_checker_unification::views::lemma(
                &mut check.asking(),
                Role::ViewEqual,
                view,
                &[reader.value_of(first), reader.value_of(node), proof.0],
            )?,
        };
        exchange.shared.extend(stated);
    }
    Ok(())
}

/// The proof of a goal whose two sides are one node: `.Reflexivity`.
fn reflexivity(check: &mut Asking<'_, '_>, lemmas: &Lemmas, opened: &Opened) -> Stopping<Value> {
    let Goal::Equal { of, left, .. } = opened.goal else {
        unreachable!("an equation");
    };
    let type_ = luminus_checker_unification::unify::applied(
        check,
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, left, left],
    )?
    .0;
    Ok(luminus_checker_unification::unify::constructor_fields(
        check,
        type_,
        ConstructorNumber::ONLY,
        &[],
    )?
    .and_then(|at| at.value)
    .ok_or(luminus_rules::Wrong::malformed())?)
}

/// What a pair of numbers is asked under: the problem the question
/// holds, the goal of the question, its hypotheses and the equations the
/// closure shared with the arithmetic.
struct Pair<'p, 'g> {
    held: &'p mut crate::held::Held,
    asked: &'p goal::Goal<'g>,
    hypotheses: &'p [(Value, Value)],
    shared: &'p [(Value, Value)],
}

/// A proof that two numbers are equal, which the arithmetic decides,
/// quietly, from the hypotheses: none where it does not. The problem the
/// question holds is asked first (`held.rs`): where a solution of it
/// gives the two other values, or it does not refute their difference,
/// they are not proved one, and nothing more is asked; otherwise the
/// goal is asked as one of its own, whose proof is the closure's. Two
/// values of a type with a view are asked by their numbers, and the
/// proof of their equation is the injectivity of the view at it.
fn numbers_equal(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    pair: Pair<'_, '_>,
    left: Node,
    right: Node,
) -> Stopping<Option<Given>> {
    let ([of, one, other], view) = numbers_of_pair(check, reader, left, right)?;
    let goal = luminus_checker_unification::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, one, other],
    )?
    .0;
    // The arithmetic alone: the closure in work asks it.
    let decided = luminus_structures::setting::with(
        check,
        luminus_checker_goals::view::Closing(true),
        |check| {
            let Pair {
                held,
                asked,
                hypotheses,
                shared,
            } = pair;
            held.given(check, asked, hypotheses, shared)?;
            if held.pair(check, asked, of, (one, other))? == Some(false)
                || !held.refutes(check, asked, goal)?
            {
                return Ok(None);
            }
            let known: Vec<(Value, Value)> = hypotheses.iter().chain(shared).copied().collect();
            let driver_above = check.searching.driver_above();
            (driver_above.from_hypotheses)(check, goal, &known).map(Some)
        },
    );
    let Some(answer::Quietly::Proved(proof)) = decided? else {
        return Ok(None);
    };
    let Some(view) = view else {
        return Ok(Some(Given {
            proof,
            type_: goal,
            after_steps: false,
        }));
    };
    let (one, other) = (
        reader.nodes[left.0 as usize].value,
        reader.nodes[right.0 as usize].value,
    );
    Ok(luminus_checker_unification::views::lemma(
        &mut check.asking(),
        Role::ViewInjective,
        view,
        &[one, other, proof],
    )?
    .map(|(proof, type_)| Given {
        proof,
        type_,
        after_steps: false,
    }))
}

/// Whether the arithmetic decides, quietly, from the hypotheses, that two
/// numbers differ: where a solution of the problem the question holds
/// gives them one value they do not, and otherwise where the problem
/// refutes their equation. Two values of a type with a view are apart
/// where their numbers are.
fn numbers_apart(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    pair: Pair<'_, '_>,
    left: Node,
    right: Node,
) -> Stopping<bool> {
    let ([of, one, other], _) = numbers_of_pair(check, reader, left, right)?;
    let equation = luminus_checker_unification::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, one, other],
    )?
    .0;
    let Some(goal) = luminus_checker_unification::library::offered_applied(
        &mut check.asking(),
        Role::Not,
        &[equation],
    )?
    else {
        return Ok(false);
    };
    luminus_structures::setting::with(check, luminus_checker_goals::view::Closing(true), |check| {
        let Pair {
            held,
            asked,
            hypotheses,
            shared,
        } = pair;
        held.given(check, asked, hypotheses, shared)?;
        if held.pair(check, asked, of, (one, other))? == Some(true) {
            return Ok(false);
        }
        held.refutes(check, asked, goal)
    })
}
