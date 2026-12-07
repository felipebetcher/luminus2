//! The rules of computation with a condition, read by the two decided
//! procedures (`language/theory.md`, Rules of computation;
//! `language/proofs.md`, Contents). Conversion never reads them.
//!
//! **The steps.** The values a procedure reads are interned as the
//! nodes of a congruence closure (`equality/`, `Reader`): the sides of
//! the closure's equations, or the atoms of the arithmetic's reading. A
//! node is read as the closure reads it, a call opened and stepped by the
//! rules with no condition (`equality/reading.rs`, `computed`), and two calls that
//! differ only at a proposition are one class. A call the goal or a
//! hypothesis writes whose head has such a rule is a node as it stands
//! too, one class with what it computes to (`equality/reading.rs`,
//! `written_calls`): `fixed_integer_bytes(from_numbers(s, w, values))`
//! opens to its bytes, and the rule on it is met all the same. At each call whose head
//! has rules with a condition, the rules' tree proposes each rule whose
//! left side the call may be modulo the classes (`Check::conditional_matches`
//! with `Classes`): where a left side names a call at a position, each
//! member of the class there is read in its place. So `drop(1, drop(i,
//! update(c, i, v)))`, whose inner call a rule makes one with `update(drop(i,
//! c), 0, v)`, meets the rule on `drop` of an `update` through that class,
//! and nothing is written in place. The lemma's telescope is then walked.
//! Each condition is its goal at the values before it, asked as a part
//! of the goal, under its hypotheses, those a branch of cases learned
//! among them (What a condition is decided over, below):
//! - Proved: its proof is the argument.
//! - Its negation proved: the rule does not hold here.
//! - Neither: the condition is undecided, and the failure names it, so
//!   that cases splits on its decision (`cases.rs`).
//!
//! **What a condition is decided over.** The hypotheses, one whose type
//! is the condition where no procedure takes it, as a hole of the
//! statement takes it (`driver.rs`, `asked`), and by the
//! procedures and the rules with no condition, and no instance: while a
//! condition is asked, no question under it makes instances of its own
//! (`instances`). The instances of a goal are made once, in its rounds;
//! a question for a condition that made them again would match every
//! call in scope again, each match asking its conditions under it, the
//! calls taken in every order. A condition is asked of the procedures
//! alone, the decider of its head and the rules of a goal, with no
//! contradiction and no cases (`Goal::part_of_procedures`), and so is its
//! negation. Where neither is proved, the goal is split, as DPLL(T)
//! splits on a literal the theory leaves open rather than inside the
//! theory (`cases.rs`): on the condition's decision where it has one, the
//! condition or its negation a hypothesis of each branch, and otherwise,
//! as `FilledCells(cells)`, on what the condition waits on. In each
//! branch the goal is asked again, its rounds, its rules and its cases
//! with it. What the condition would have read off an instance or by
//! cases is read there, so the answer is the one a condition decided by
//! the whole driver gives; and a condition split inside its own question
//! would be split again by each rule of a chain under it, one level of
//! cases for each rule.
//!
//! The instance is the lemma applied, of the type `Computes(lhs, rhs)`,
//! given to the closure as an equation, whose left side meets the call by
//! congruence. Its right side is interned in turn, and its calls matched
//! in the next round. Each match is tried once, for its rule and the
//! classes of the values it binds: rounds go on until a round gives none
//! (a fixed point), or the goal is proved. A match whose right side the
//! closure holds equal to the call already, read from the lemma's type
//! with each condition a variable (`right_side`), asks no condition and
//! makes no instance: cvc5 makes no instance the e-graph entails
//! (`--inst-no-entail`, Reynolds et al.). The closure is closed after
//! each instance, so a match later in the round reads it. So the
//! instances follow the calls the rules make, not the matches.
//!
//! **What the arithmetic is told.** No instance: the closure the rules
//! are matched in for a goal of arithmetic (`steps`) states to it only
//! what it proves of the terms the two share, the atoms the arithmetic
//! read and what it interprets, each equal to the first of its class
//! (`equality/exchange.rs`, `Exchange`), as Nelson and Oppen share the equalities
//! of shared variables. An equation whose explanation reads an instance
//! is a step after the conditions, as they are.
//!
//! This is E-matching (de Moura and Bjørner, "Efficient E-matching for
//! SMT Solvers", CADE 2007), the discrimination tree of the rules being
//! the index of the patterns, and the rounds those of equality
//! saturation over an e-graph (Willsey et al., "egg", POPL 2021), here
//! with each rule an equation rather than a rewrite that may be
//! extracted. Lean 4's `simp` rewrites at every position instead, and
//! drops a conditional lemma whose side goal fails; Z3 and cvc5
//! instantiate a quantifier by its trigger modulo the classes, as here.
//!
//! **Why no order is asked.** An instance is an equation added to a
//! congruence closure or to a set of facts, not an orientation of a
//! rewrite. The answer does not depend on the order instances are added
//! in, so a conditional rule needs no critical pair and no proof that it
//! ends. This is how an SMT solver instantiates a quantifier by its
//! trigger (Dafny's `Seq#Index(Seq#Update(s, i, v), n)` in
//! `DafnyPrelude.bpl`), with the condition decided after the match. Lean
//! 4's `simp` discharges the side goal of a conditional lemma and drops
//! the lemma where that fails (`Simp/Rewrite.lean`, `synthesizeArgs`).
//! Here a condition neither proved nor refuted is split on instead.
//!
//! **What the rules are shown.** The instance is a call of the lemma at
//! the values found and at the proofs of its conditions, a hypothesis of
//! the `decided` term or a step of the closure's proof; the proof of each
//! condition is a step before it that names it. The rules type
//! it as any call: it reads no conditional rule and calls no decider.
//!
//! **Rules of a goal.** A lemma to `Gives(G)` is a rule of the goal `G`
//! (`language/theory.md`, Rules of a goal), in the same tree of its head.
//! The driver of goals asks it of a goal its head's decider did not prove
//! (`by_rules`): the goal is matched by the tree, the lemma's telescope
//! walked as above (`applied`), and the goal compared with what the lemma
//! states at those values; the proof is the lemma applied, after the
//! steps that prove its conditions. A goal asked again while the
//! conditions of a rule on it are asked is not read again by its rules.
//! Asked in the same scope, the same hypotheses under the same
//! refinement, it is not asked at all (`asked_further_out`): the goal
//! further out is that question, and once its rules are asked its own
//! deciders, contradiction and cases answer it as they would answer the
//! one under it. Asked again, it would be split by cases inside a rule,
//! and again under each reading of the goal the rules match, `drop(4,
//! xs)` then `drop(3, ..)`, each spending the budget of the question.
//! This is the check of a goal against its ancestors on the path of a
//! search: the loop check of SLD resolution, and a call of a goal in
//! progress in tabled resolution (SLG), which has no answer yet. The
//! steps of the two procedures skip such a rule: it reads no value. A
//! goal of one constructor whose fields are being asked is in work the
//! same way (`one_constructor.rs`, `one_constructor`): a field that asks it
//! again in its scope is that question, which no constructor builds.
//!
//! **The bound.** Each match whose conditions are asked counts as a
//! merge of the closure it is given to, within the budget `merges` of its
//! search; the conditions it asks spend the operations of the question in
//! work, as any goal asked under it does. A set of rules whose instances do not
//! end reaches it, and the goal is LUS9002: nothing is accepted because
//! the budget ran out. A rule of a goal spends one question of the
//! budget of cases (`view.rs`, `QuestionBudget`), as a split does.
//!
//! Time: a round is one walk of the head's tree for each call read whose
//! head has a rule with a condition (O(1) for any other), each position a
//! pattern names read once for each member of its class; for each match
//! new, its right side read from the lemma's type and looked up in the
//! table of signatures, O(the binders of the lemma), and one quiet
//! question for each condition of a match the closure does not hold, and
//! one for its negation where it is not proved, neither of which makes
//! an instance; the classes it reads are rebuilt once a round, O(the
//! nodes). The matches
//! are one for each rule and classes of what it binds, so they follow the
//! classes and not the ways a term can be rewritten, and the instances
//! the calls the rules make: a chain of `n` calls of `retype` over a few
//! types is `n - 1` instances, and a chain of `n` distinct calls with a
//! rule at every pair, `f(j, f(k, x))` to `f(j, x)`, is the
//! `n (n - 1) / 2` calls `f(j, ...)` of the saturated classes, one
//! instance each, among C(n + 1, 3) matches; the arithmetic is told that
//! its two atoms are one. Space: the nodes, and the matches tried.

use luminus_checker_asking::view::HoldsAsking;
use luminus_decide::closure::{Closed, Node};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsWriting;
use luminus_rules::{Budget, ProofPart, ProofStep, Value};

use crate::answer::{Answer, Proof};
use crate::goal::Goal;
use crate::view::Searching;
use luminus_checker_state::checker::Stopping;
use luminus_names::role_table::Role;
use luminus_structures::Set;
use std::rc::Rc;

/// What the rules with a condition gave of some values.
#[derive(Default)]
pub(crate) struct Steps {
    /// The equations of the terms the closure shares with the arithmetic
    /// that it proves with the instances, each a proof and its type: the
    /// hypotheses the arithmetic reads, in place of the instances.
    pub(crate) shared: Vec<(Value, Value)>,
    /// The conditions neither proved nor refuted, each a goal.
    pub(crate) undecided: Vec<Value>,
    /// The proofs of the conditions, each a step that names it, which
    /// the proofs among `shared` mention: they stand before the proof of
    /// the goal. Each step names the others by its place here, so they
    /// leave only placed (`proof_placed`).
    proof: Vec<ProofStep>,
    /// The budget the instances spent, where they did.
    pub(crate) stopped: Option<Budget>,
}

impl Steps {
    /// The proofs of the conditions and of what was stated, placed after
    /// the steps of a proof: each mention of one moved by where they now
    /// begin (`answer::steps_placed`).
    pub(crate) fn proof_placed(&mut self, steps: &mut Vec<ProofStep>) {
        crate::answer::steps_placed(std::mem::take(&mut self.proof), steps);
    }

    /// Steps written apart, placed after those of the proof.
    pub(crate) fn place(&mut self, written: Vec<ProofStep>) {
        crate::answer::steps_placed(written, &mut self.proof);
    }
}

/// What the instances of one search tried and gave, kept across its
/// rounds: each instance is tried once.
#[derive(Default)]
pub(crate) struct Matching {
    /// Each instance tried: its rule, and of each value it binds the node
    /// read as its class, or the value where no node reads it; none for a
    /// condition.
    tried: Vec<(usize, Vec<Option<Bound>>)>,
    /// How many instances were given to the closure.
    given: u64,
    /// How many had their conditions asked, given or not.
    asked: u64,
    /// What the instances gave.
    pub(crate) steps: Steps,
    /// What the facts of tokens found and tried at the nodes of the
    /// closure (`token_facts.rs`).
    pub(crate) facts: crate::token_facts::Facts,
}

/// A value an instance binds, as its key reads it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Bound {
    Node(Node),
    Value(Value),
}

/// The rules with a condition matched at the atoms of a reading of the
/// arithmetic, over a reader of their own: the atoms, each with its type,
/// interned, and the rounds made until none gives an instance. What is
/// handed back is no instance but what the closure proves of the terms
/// it shares with the arithmetic (`equality/exchange.rs`, `Exchange`): the atoms
/// read and what the arithmetic interprets, each stated equal to the
/// first of its class, as Nelson and Oppen share the equalities of
/// their shared variables and nothing else. What was made since the last
/// call. The reader is kept across the readings of one goal, so that each
/// instance is made once, and the closure of the equations in scope is
/// asked over it (`equality/`, `of_atoms`).
pub(crate) fn steps(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    roots: &[(Value, Value)],
    stepping: &mut Stepping,
) -> Stopping<Steps> {
    let (reader, matching, exchange) = stepping.parts();
    for &(value, type_) in roots {
        let node = crate::equality::intern(check, reader, value, type_)?;
        exchange.atom_read(node);
    }
    let mut consistent = true;
    loop {
        match reader.closure.close(check.checker.rules.limits().merges) {
            Closed::Consistent => {}
            Closed::Contradiction(_) => {
                consistent = false;
                break;
            }
            Closed::Stopped => {
                matching.steps.stopped = Some(Budget::Merges);
                break;
            }
        }
        if !instances(check, goal, reader, matching)? {
            break;
        }
    }
    if consistent && matching.steps.stopped.is_none() {
        let (shared, proof) = crate::equality::shared_of_atoms(check, reader, exchange)?;
        matching.steps.shared = shared;
        matching.steps.place(proof);
    }
    Ok(std::mem::take(&mut matching.steps))
}

/// The reader of the arithmetic's steps, kept across the readings of
/// one goal, what its instances tried, and what it told the arithmetic.
pub(crate) struct Stepping {
    reader: Option<crate::equality::Reader>,
    matching: Matching,
    exchange: crate::equality::Exchange,
}

impl Default for Stepping {
    fn default() -> Self {
        Self {
            reader: None,
            matching: Matching::default(),
            exchange: crate::equality::Exchange::of_a_reading(),
        }
    }
}

impl Stepping {
    /// The reader, made where none is yet, what its instances tried and
    /// what it told the arithmetic.
    pub(crate) fn parts(
        &mut self,
    ) -> (
        &mut crate::equality::Reader,
        &mut Matching,
        &mut crate::equality::Exchange,
    ) {
        let reader = self.reader.get_or_insert_with(crate::equality::new_reader);
        (reader, &mut self.matching, &mut self.exchange)
    }

    /// Whether an instance was given to the closure.
    pub(crate) fn instances_given(&self) -> bool {
        self.matching.given > 0
    }

    /// What the instances gave since it was last taken.
    pub(crate) fn take_steps(&mut self) -> Steps {
        std::mem::take(&mut self.matching.steps)
    }
}

/// One round of the rules with a condition over the calls a reader read,
/// matched modulo its classes (module top): each instance not tried
/// before decided, and given to the closure as an equation. Whether one
/// was given; at the budget, `matching.steps.stopped` says it. None
/// while a condition is being decided further out (module top, What a
/// condition is decided over).
pub(crate) fn instances(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    reader: &mut crate::equality::Reader,
    matching: &mut Matching,
) -> Stopping<bool> {
    if matching.steps.stopped.is_some()
        || check
            .searching
            .in_work
            .iter()
            .any(|(_, in_work)| !matches!(in_work, InWork::Fields(_)))
    {
        return Ok(false);
    }
    let classes = reader.classes();
    let nodes = reader.nodes_of_values();
    // The keys of the instances tried, read with the classes as they
    // stand: two that merged since are one.
    let key_of = |reader: &crate::equality::Reader, rule: usize, bound: &[Option<Bound>]| {
        let bound: Vec<Option<Bound>> = bound
            .iter()
            .map(|bound| match bound {
                Some(Bound::Node(node)) => Some(Bound::Node(reader.closure.class_name(*node))),
                other => *other,
            })
            .collect();
        (rule, bound)
    };
    let mut tried: Set<(usize, Vec<Option<Bound>>)> = matching
        .tried
        .iter()
        .map(|(rule, bound)| key_of(reader, *rule, bound))
        .collect();
    let mut given = false;
    for call in reader.calls() {
        let value = reader.value_of(call);
        let matches = check
            .checker
            .rules
            .converting()
            .conditional_matches(value, Some(&classes))?;
        if matches.is_empty() {
            continue;
        }
        for mut matched in matches {
            // A rule of a goal proves a goal, and reads no value.
            if matched.rule.of_a_goal() {
                continue;
            }
            // A binder takes the value of its node, as the closure reads
            // it: `shift(n)` stepped to `n + 1` is `n + 1` in the
            // conditions too, which the arithmetic reads.
            for value in matched.values.iter_mut().flatten() {
                if let Some(&node) = nodes.get(value) {
                    *value = reader.value_of(node);
                }
            }
            let rule = std::sync::Arc::as_ptr(matched.rule) as usize;
            let bound: Vec<Option<Bound>> = matched
                .values
                .iter()
                .map(|value| {
                    value.map(|value| match nodes.get(&value) {
                        Some(&node) => Bound::Node(node),
                        None => Bound::Value(value),
                    })
                })
                .collect();
            if !tried.insert(key_of(reader, rule, &bound)) {
                continue;
            }
            // An instance the closure holds already, its right side equal
            // to the call, adds nothing: no condition is asked of it.
            if let Some(right) = right_side(&mut check.asking(), &matched)?
                && crate::equality::holds_equal(
                    &mut check.checker.rules,
                    reader,
                    call,
                    right,
                    &nodes,
                )?
            {
                matching.tried.push((rule, bound));
                continue;
            }
            matching.tried.push((rule, bound));
            // An instance is a step of the closure: it counts as a merge.
            if matching.asked >= check.checker.rules.limits().merges {
                matching.steps.stopped = Some(Budget::Merges);
                return Ok(given);
            }
            matching.asked += 1;
            check.searching.in_work.push((value, InWork::Read));
            let made = applied(check, goal, &matched, &mut matching.steps.proof);
            check.searching.in_work.pop();
            match made? {
                Applied::Lemma(lemma, stated) => {
                    crate::equality::instance_given(check, reader, lemma, stated)?;
                    matching.given += 1;
                    given = true;
                    // Closed at once, so that a later match of the round
                    // reads it (`holds_equal`); a contradiction or the
                    // budget is the caller's to read.
                    if !matches!(
                        reader.closure.close(check.checker.rules.limits().merges),
                        Closed::Consistent
                    ) {
                        return Ok(given);
                    }
                }
                Applied::Undecided(condition) => matching.steps.undecided.push(condition),
                Applied::None => {}
            }
        }
    }
    Ok(given)
}

/// The lemma of a rule at the values matched and at the proofs of its
/// conditions, each a part of the goal.
enum Applied {
    /// The lemma applied, and the type it states there.
    Lemma(Value, Value),
    /// A condition neither proved nor refuted.
    Undecided(Value),
    /// A condition is refuted: the rule does not hold here.
    None,
}

/// The lemma of a rule applied: its telescope walked, each binder the
/// left side names given its value, each condition asked as a part of
/// the goal, its proof a step of `proof`. One mention of the lemma, so
/// the goals of its conditions are read at its levels.
fn applied<'s>(
    check: &mut Searching<'_, 's>,
    goal: &Goal<'_>,
    matched: &luminus_rules::Matched<'s>,
    proof: &mut Vec<ProofStep>,
) -> Stopping<Applied> {
    let (block, member) = matched.rule.lemma();
    let target = check.checker.rules.import(block, member);
    let (lemma, type_) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(target),
        &[],
    )?;
    let mut telescope = check.checker.rules.converting().telescope(type_)?;
    let mut arguments = Vec::with_capacity(matched.values.len());
    for value in &matched.values {
        let argument = match value {
            Some(value) => *value,
            None => {
                let condition = check.checker.rules.converting().parameter(&telescope)?;
                match decided(check, goal, condition, proof)? {
                    Some(Some(proved)) => proved,
                    Some(None) => return Ok(Applied::Undecided(condition)),
                    None => return Ok(Applied::None),
                }
            }
        };
        // The tree proposes a value for each binder the left side names,
        // one occurrence of it read: where the binder stands twice, as `T`
        // in `Valid(T, to_bytes(item))`, the value read at one may not be
        // of the type the other gives it, and then the rule does not match.
        match luminus_checker_asking::unify::give_fitted(
            &mut check.asking(),
            &mut telescope,
            argument,
        ) {
            Ok(()) => {}
            Err(
                luminus_rules::Refusal::Wrong(luminus_rules::Wrong::Unfitted)
                | luminus_rules::Refusal::Differs(luminus_rules::Wrong::Unfitted, _),
            ) => return Ok(Applied::None),
            Err(refusal) => return Err(refusal.into()),
        }
        arguments.push(argument);
    }
    let stated = check.checker.rules.converting().result(&telescope)?;
    // A lemma of no binders is a function all the same: the rule is its
    // call (`language/theory.md`, Rules of a goal), where a lemma whose
    // type is the rule's own is the lemma itself.
    let lemma = match matched.rule.lemma_is_a_function() {
        true => {
            luminus_checker_asking::unify::called_on(
                &mut check.asking(),
                luminus_rules::Callee::Value(lemma),
                &arguments,
            )?
            .0
        }
        false => lemma,
    };
    Ok(Applied::Lemma(lemma, stated))
}

/// The right side of the lemma of a rule at the values matched, where it
/// reads no condition: what an instance would make the call equal to,
/// known before its conditions are asked, so that the closure is not
/// asked them where it holds that equation already (cvc5 makes no
/// instance the e-graph entails, `--inst-no-entail`). Each condition is
/// a variable of its type there. O(the binders of the lemma, and the
/// walk of the right side for each condition).
fn right_side<'s>(
    check: &mut luminus_checker_asking::view::Asking<'_, 's>,
    matched: &luminus_rules::Matched<'s>,
) -> Stopping<Option<Value>> {
    let (block, member) = matched.rule.lemma();
    let target = check.checker.rules.import(block, member);
    let (_, type_) = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(target),
        &[],
    )?;
    let mut telescope = check.checker.rules.converting().telescope(type_)?;
    let mut conditions = Vec::new();
    for value in &matched.values {
        let argument = match value {
            Some(value) => *value,
            None => {
                let condition = check.checker.rules.converting().parameter(&telescope)?;
                let variable = check.checker.rules.writing().proof_binder(condition);
                conditions.push(variable);
                Value::Local(variable)
            }
        };
        // A value of another type than its binder's: the rule does not
        // match (`applied`), and no right side is known.
        match luminus_checker_asking::unify::give_fitted(
            &mut check.asking(),
            &mut telescope,
            argument,
        ) {
            Ok(()) => {}
            Err(
                luminus_rules::Refusal::Wrong(luminus_rules::Wrong::Unfitted)
                | luminus_rules::Refusal::Differs(luminus_rules::Wrong::Unfitted, _),
            ) => return Ok(None),
            Err(refusal) => return Err(refusal.into()),
        }
    }
    let stated = check.checker.rules.converting().result(&telescope)?;
    let Some([_, _, right]) = check.checker.rules.converting().equal_sides(stated)? else {
        return Ok(None);
    };
    for condition in conditions {
        if check
            .checker
            .rules
            .converting()
            .names_local(right, condition)?
        {
            return Ok(None);
        }
    }
    Ok(Some(right))
}

/// A goal proved by a rule the library states of its head
/// (`language/theory.md`, Rules of a goal): each rule whose goal the
/// goal may be, its conditions parts of the goal, the goal compared with
/// what the lemma states at those values. The proof, or the conditions
/// neither proved nor refuted, which cases splits on. A goal asked again
/// while the conditions of a rule on it are asked is not read again.
pub(crate) fn by_rules(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
) -> Stopping<Result<Proof, Vec<Value>>> {
    let value = goal.type_();
    let matches = check
        .checker
        .rules
        .converting()
        .conditional_matches(value, None)?;
    let mut undecided = Vec::new();
    if matches.iter().all(|matched| !matched.rule.of_a_goal()) || asked_under(check, value)? {
        return Ok(Err(undecided));
    }
    let scope = Scope::of(check, goal)?;
    for matched in matches {
        if !matched.rule.of_a_goal() {
            continue;
        }
        if !spent(check, goal)? {
            break;
        }
        let mut steps = Vec::new();
        check
            .searching
            .in_work
            .push((value, InWork::Rules(scope.clone())));
        let made = applied(check, goal, &matched, &mut steps);
        check.searching.in_work.pop();
        match made? {
            Applied::Lemma(lemma, stated) => {
                if check.asking().converts_where_it_stands(stated, value)? {
                    return Ok(Ok(Proof {
                        steps,
                        result: ProofPart::Value(lemma),
                    }));
                }
            }
            Applied::Undecided(condition) => undecided.push(condition),
            Applied::None => {}
        }
    }
    Ok(Err(undecided))
}

/// A condition asked as a part of the goal, under its hypotheses, those a
/// branch of cases learned among them: a local that names its proof,
/// a step of `proof`, where it holds; none inside where neither it nor
/// its negation is proved; none where its negation is. It and its
/// negation are asked of the procedures alone (`Goal::part_of_procedures`):
/// left undecided, the goal is split (`cases.rs`), as DPLL(T) splits on a
/// literal the theory does not decide rather than inside the theory.
// tidy(drops_error): a condition not proved, failing or waiting, is asked by its negation, and is
// undecided where neither is proved: the rule is split on it (`Applied::Undecided`), and each case
// asked again
fn decided(
    check: &mut Searching<'_, '_>,
    goal: &Goal<'_>,
    condition: Value,
    proof: &mut Vec<ProofStep>,
) -> Stopping<Option<Option<Value>>> {
    if let Ok(named) = goal.named_part_of_procedures(check, condition, proof)? {
        return Ok(Some(Some(named)));
    }
    let Some(negation) = luminus_checker_asking::library::offered_applied(
        &mut check.asking(),
        Role::Not,
        &[condition],
    )?
    else {
        return Ok(Some(None));
    };
    let refuted = goal.part_of_procedures(check, negation)?;
    Ok(match refuted {
        Answer::Proved(_) => None,
        Answer::Fails(_) | Answer::NotMine | Answer::Waits(_) => Some(None),
    })
}

/// Whether the conditions of the rules at a call are being decided
/// already, further out: the same call read again through a hypothesis.
/// O(the goals and calls in work), each a conversion.
fn asked_under(check: &mut Searching<'_, '_>, call: Value) -> Stopping<bool> {
    let asked = check.searching.in_work.clone();
    for (before, in_work) in asked {
        if matches!(in_work, InWork::Fields(_)) {
            continue;
        }
        if before == call || check.asking().converts_where_it_stands(before, call)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// What is being decided of a goal or a call in work on the path of the
/// search (`Searching::in_work`).
#[derive(Clone)]
pub(crate) enum InWork {
    /// The conditions of the rules at a call the closure read.
    Read,
    /// The conditions of the rules of a goal, in its scope.
    Rules(Rc<Scope>),
    /// The fields of a goal of one constructor, each a part, in its
    /// scope (`one_constructor.rs`, `one_constructor`).
    Fields(Rc<Scope>),
}

/// The scope a goal is asked in: its hypotheses, and the refinement in
/// force. Two questions of one goal in one scope are one question.
pub(crate) struct Scope {
    hypotheses: Vec<(Value, Value)>,
    refinement: Option<luminus_rules::Refinement>,
}

impl Scope {
    /// The scope of a goal. O(its hypotheses).
    pub(crate) fn of(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<Rc<Scope>> {
        Ok(Rc::new(Scope {
            hypotheses: goal.hypotheses(check)?,
            refinement: check.checker.rules.converting().refinement(),
        }))
    }
}

/// Whether a part is a goal in work further out, in the same scope: its
/// rules' conditions being decided (module top, Rules of a goal), or its
/// fields, each a part (`one_constructor.rs`, `one_constructor`). The question
/// in work there answers it as this one would, by the same deciders over
/// the same hypotheses: asked again under itself, it is the call of a
/// goal in progress in tabled resolution, which has no answer yet, and
/// a `type` met again inside its own fields, which no constructor
/// builds (`language/theory.md`, Rules, rule 5). O(the goals in work),
/// each a comparison of the scopes and, where they are one, a
/// conversion.
pub(crate) fn asked_further_out(
    check: &mut Searching<'_, '_>,
    part: Value,
    hypotheses: &[(Value, Value)],
) -> Stopping<bool> {
    let refinement = check.checker.rules.converting().refinement();
    let asked = check.searching.in_work.clone();
    for (before, in_work) in asked {
        let (InWork::Rules(scope) | InWork::Fields(scope)) = in_work else {
            continue;
        };
        if scope.refinement != refinement || scope.hypotheses != hypotheses {
            continue;
        }
        if before == part || check.asking().converts_where_it_stands(before, part)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// One question of the budget of cases of the question in work spent:
/// whether one was left (`goal::budget`).
fn spent(check: &mut Searching<'_, '_>, goal: &Goal<'_>) -> Stopping<bool> {
    Ok(crate::goal::budget(check, goal)?.split())
}
