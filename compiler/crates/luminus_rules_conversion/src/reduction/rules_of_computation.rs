//! Reading a stuck call by a rule of computation
//! (`language/theory.md`, Rules of computation).
//!
//! A value whose head, opened by the definitions to the end, still waits
//! is read by a rule: the first call opened on the way whose head has a
//! rule that matches. The call a wait stands on is one of them, so a
//! `match` on `f(x)` where a rule reads `f(x)` is taken up from what the
//! rule gives. The calls opened on the way are found through the cell of
//! each neutral, which evaluation fills: nothing is kept for them. The
//! rules compare, so they stand with `Check::weak_head` and conversion,
//! as a `cast` does, and evaluation fires none (Agda fires a rewrite
//! rule only on a term that is otherwise neutral, manual, "Rewriting").
//!
//! **What makes a reading sound.** The lemma of the rule is a member of
//! an admitted block, mentioned by the block in work as any member: the
//! block states the mention, and the two sides are read under it, so
//! their levels are those of that one mention. The tree of the rules
//! only proposes a rule and the values of its parameters. The call is
//! then compared with the left side at those values, argument by
//! argument, by conversion: a parameter met twice, a pattern met through
//! a reading and the levels of each member named are all checked there.
//! What the call is read as is the right side at the same values, which
//! the lemma proves equal. Nothing here rests on a rule ending or on two
//! rules agreeing: those keep conversion a decision, and whoever
//! proposes a block answers for them (`rule_stands.rs`).
//!
//! **Matching.** One walk of the tree of the head against the arguments
//! of the call, in preorder. Where the node names members, the argument
//! is read step by step, and the first reading that is a member the node
//! names goes down its edge; a definition applied is such a reading
//! while it is a call nothing eliminates. The edge of a parameter is
//! tried after. An argument is forced only where some left side names a
//! member there. An argument whose head is an unsolved unknown, where a
//! member is named, makes the match wait: the comparison that asked is
//! then stuck on the unknown and never different.
//!
//! **Matching modulo classes.** The decided procedures match the rules
//! with a condition up to the equalities they found (`Classes`): where a
//! node names members, each value of the argument's class is read there
//! as the argument is, and each that reaches a leaf is kept. This is
//! E-matching (de Moura and Bjørner, "Efficient E-matching for SMT
//! solvers", CADE 2007), with the discrimination tree as the index of the
//! patterns. The classes are data the searcher gives; the tree only
//! proposes, and whoever reads a rule writes the instance's proof, which
//! the rules type as any term.
//!
//! `symbol_of` is the one place that says which member a value is
//! written with: a closed `Natural` is `.Zero` or `.Successor` there,
//! and a list `.Nil` or `.Prepend`. Where a left side writes a number,
//! the argument is read as a closed number, through every layer, and
//! goes down the edge of the number equal to it (`closed_number`).
//!
//! Time: O(1) for a head with no rule. Otherwise one read of each
//! position the left sides on the head name, each tried as its member
//! and as a parameter, then one comparison of the call with the left
//! side and one evaluation of the right side. On the way from a value
//! the rules are asked once for each spine the way passes, not once a
//! level (`read_until`). Modulo classes, a position a left side names a
//! member at is read once for each value of its class: a match costs the
//! product of the classes at the positions its patterns name, which is
//! the depth of the patterns, not of the value. Space: the values those
//! make.
//!
//! tidy(as_it_stands): a step of a comparison or of a decider's reading: an unknown it meets is
//! noted (`Readings::met`), and the one maker of "apart" or of a refutation answers blocked where its
//! reading met one (`different_after`, `Failure::refuted`)

use crate::rules_only::KnownForRules;
use crate::rules_only::NumberLayersForRules;
use luminus_terms::Read as _;
use luminus_terms::Unknown;
use luminus_values::value::ValueForm;
use std::sync::Arc;

use luminus_terms::Stating;

use crate::layer::Converting;

use crate::comparison::undecided::Conversion;
use crate::value::{
    Arguments, Elimination, Environment, Global, Head, Instance, Mention, Neutral, Value,
};
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::rules_in_force::{Node, Rule, Symbol};
use luminus_rules_block_in_work::run::Wrong;

/// A leaf of a tree a walk reached: its rules, and the value each
/// parameter position met on the way.
type Leaf<'s> = (&'s [Arc<Rule>], Vec<Value>);

/// The classes of values a matcher reads a value through: of a value, the
/// values found equal to it, each read in its place where a left side
/// names a member (`Check::conditional_matches`). A value no class holds
/// is read as it stands.
#[derive(Default)]
pub struct Classes {
    // tidy(table): no answer: the class of each value a matcher reads through, as whoever matches
    // gives it
    class: luminus_structures::Map<Value, u32>,
    members: Vec<Vec<Value>>,
}

impl Classes {
    /// A value of a class: read there as each member of the class, and,
    /// where `member`, one of them. O(1).
    pub fn insert(&mut self, value: Value, class: u32, member: bool) {
        self.class.insert(value, class);
        let at = class as usize;
        if self.members.len() <= at {
            self.members.resize_with(at + 1, Vec::new);
        }
        if member && !self.members[at].contains(&value) {
            self.members[at].push(value);
        }
    }

    /// The members of the class of a value, none where no class holds it.
    fn members_of(&self, value: Value) -> &[Value] {
        self.class
            .get(&value)
            .map_or(&[], |&class| &self.members[class as usize][..])
    }
}

/// A rule with a condition whose left side a value may be: the rule, and
/// the value of each binder the left side names, none for a condition
/// (`Check::conditional_matches`).
pub struct Matched<'s> {
    pub rule: &'s Arc<Rule>,
    pub values: Vec<Option<Value>>,
}

/// What a rule makes of a value.
pub(crate) enum Reading {
    /// No rule reads it.
    None,
    Read(Value),
    /// A rule may read it once this unknown is solved.
    Waits(Unknown),
}

/// What the rules read on the way from a value to where it waits
/// (`Check::read_on_the_way`).
pub(super) enum OnTheWay {
    /// A rule read a call on the way, as this value.
    Read(Value),
    /// No rule read a call on the way, the value it waits as the last.
    Reached,
    /// No rule read a call on the way, which ended at a value that does
    /// not open other than the value it waits as: a step taken again
    /// makes values of its own. The neutral it ended at, where it is one.
    Ended(Option<Neutral>),
}

/// The call at the head of a value, and what eliminates it, innermost
/// first.
struct Call {
    arguments: Arguments,
    call: Value,
    eliminations: Vec<Elimination>,
}

/// How a value is written, for a pattern.
enum Written {
    Applied(Symbol, Arguments),
    /// A closed number: whether it is below zero, and its magnitude.
    Number(bool, Vec<u32>),
    Unknown(Unknown),
    Other,
}

impl<'s> Converting<'_, 's> {
    fn symbol(&self, global: Global) -> Symbol {
        self.machine.block_of(global).map_or_else(
            || Symbol::in_work(global.member()),
            |block| Symbol::of(block, global.member()),
        )
    }

    /// Whether the rules in force hold a left side on a member that
    /// conversion reads. O(1) where no rule is in force.
    fn has_rules(&self, global: Global) -> Option<&'s Node> {
        self.tree_of(global, false)
    }

    /// The tree of the left sides on a member, of the rules with no
    /// condition or of those with one.
    fn tree_of(&self, global: Global, conditional: bool) -> Option<&'s Node> {
        let in_force = self.work.rules_of_computation();
        if !in_force.any() {
            return None;
        }
        let symbol = self.symbol(global);
        let head = in_force.on(symbol)?.head(symbol)?;
        match conditional {
            false => head.tree.as_deref(),
            true => head.conditional.as_deref(),
        }
    }

    /// Whether a value that does not open is a call that waits: a local,
    /// a neutral, or what a member with no body gives.
    pub(super) fn is_stuck(&mut self, value: Value) -> bool {
        match value.as_it_stands() {
            ValueForm::Local(_) | ValueForm::Neutral(_) => true,
            ValueForm::Rigid(rigid) => {
                let global = self.machine.region()[rigid].global();
                self.machine.has_no_body(self.writer, global)
            }
            ValueForm::Sort(..)
            | ValueForm::Constructed(_)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => false,
        }
    }

    /// The call at the head of a value, where the head has a rule.
    // tidy(decides spine_step): the first call on the way whose head has a rule of computation
    fn head_call(&mut self, value: Value, conditional: bool) -> Option<(Call, &'s Node)> {
        // A call of a member that never unfolds, `node`, which `call` is or
        // eliminates.
        let rigid_call =
            |check: &mut Self, call: Value, node: crate::value::RigidNode, eliminations| {
                let tree = check.tree_of(node.global(), conditional)?;
                Some((
                    Call {
                        arguments: node.arguments()?,
                        call,
                        eliminations,
                    },
                    tree,
                ))
            };
        if let Some(node) = value.as_it_stands().application(self.machine.region()) {
            return rigid_call(self, value, node, Vec::new());
        }
        let mut neutral = match value.as_it_stands() {
            ValueForm::Neutral(neutral) => neutral,
            // A member applied is read above.
            ValueForm::Rigid(_)
            | ValueForm::Constructed(_)
            | ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => return None,
        };
        let head = self.machine.region()[neutral].head();
        let called = self.machine.region().member_called(head)?;
        let tree = self.tree_of(called.global(), conditional)?;
        let mut eliminations = Vec::new();
        loop {
            let node = self.machine.region()[neutral];
            match (node.of(), node.elimination(), node.head()) {
                (None, Some(elimination), Head::Member(rigid)) => {
                    // A member alone is called by the elimination nearest
                    // it, as a call of one the machine computes stands.
                    if let (None, Some(arguments)) = (
                        self.machine.region()[rigid].arguments(),
                        elimination.arguments(),
                    ) {
                        eliminations.reverse();
                        return Some((
                            Call {
                                arguments,
                                call: Value::neutral(neutral),
                                eliminations,
                            },
                            tree,
                        ));
                    }
                    eliminations.push(elimination);
                    eliminations.reverse();
                    let member = self.machine.region()[rigid];
                    return rigid_call(self, Value::rigid(rigid), member, eliminations);
                }
                (Some(of), Some(elimination), Head::Definition(_)) => {
                    let below = self.machine.region()[of];
                    if let (None, Some(arguments)) = (below.of(), elimination.arguments())
                        && below.elimination().is_none()
                    {
                        eliminations.reverse();
                        return Some((
                            Call {
                                arguments,
                                call: Value::neutral(neutral),
                                eliminations,
                            },
                            tree,
                        ));
                    }
                    eliminations.push(elimination);
                    neutral = of;
                }
                (Some(of), Some(elimination), _) => {
                    eliminations.push(elimination);
                    neutral = of;
                }
                _ => return None,
            }
        }
    }

    /// The member a value is written with, and its arguments: a
    /// constructor, a former or a declared member at its arguments, and
    /// a definition applied that nothing eliminates.
    fn symbol_of(&mut self, value: Value) -> Written {
        if let Some(unknown) = self.machine.flexible(value) {
            return Written::Unknown(unknown);
        }
        // A number and a list are written with the constructor they
        // stand for.
        let Ok(value) = self.machine.constructor_form(self.writer, value) else {
            return Written::Other;
        };
        if let Some(node) = value.as_it_stands().application(self.machine.region()) {
            return Written::Applied(self.symbol(node.global()), node.given());
        }
        match value.as_it_stands() {
            ValueForm::Neutral(neutral) => {
                let node = self.machine.region()[neutral];
                let (Some(of), Some(arguments), Some(mention)) = (
                    node.of(),
                    node.elimination().and_then(Elimination::arguments),
                    node.head().definition(),
                ) else {
                    return Written::Other;
                };
                let global = mention.global();
                let below = self.machine.region()[of];
                if below.of().is_none() && below.elimination().is_none() {
                    Written::Applied(self.symbol(global), arguments)
                } else {
                    Written::Other
                }
            }
            // A member applied is read above.
            ValueForm::Rigid(_)
            | ValueForm::Constructed(_)
            | ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => Written::Other,
        }
    }

    /// A value as the closed number it is: a number of a fixed type as
    /// it stands, and a `Natural` through every layer of it, however it
    /// is written. O(the layers, each costing its words).
    fn closed_number(&mut self, value: Value) -> Result<Written, Wrong> {
        if let Some(literal) = value.as_it_stands().literal()
            && let Some((_, negative, magnitude)) = self.machine.region()[literal].word()
        {
            let words = self.machine.region().words(magnitude).to_vec();
            return Ok(Written::Number(negative, words));
        }
        if self.machine.layer(self.writer, value).of().is_none() {
            return Ok(Written::Other);
        }
        let form = self.natural_form(value)?;
        Ok(match form.rest() {
            None => Written::Number(false, form.closed().clone()),
            Some(rest) => match self.machine.flexible(rest) {
                Some(unknown) => Written::Unknown(unknown),
                None => Written::Other,
            },
        })
    }

    /// The rules whose left side matches the values still to read, from
    /// a node of the tree, with the value each parameter position met.
    /// `todo` holds the values to read, the next one last.
    /// With `every`, each leaf reached is kept there with what the
    /// parameters met, and the walk goes on to the next.
    // tidy(decides opened_value): a value matched against the left side of a rule of computation
    fn match_node(
        &mut self,
        node: &'s Node,
        todo: &[Value],
        bound: &mut Vec<Value>,
        waits: &mut Option<Unknown>,
        every: &mut Option<Vec<Leaf<'s>>>,
        classes: Option<&Classes>,
    ) -> Result<Option<&'s [Arc<Rule>]>, Wrong> {
        let Some((&value, rest)) = todo.split_last() else {
            if node.rules.is_empty() {
                return Ok(None);
            }
            return Ok(match every {
                Some(leaves) => {
                    leaves.push((&node.rules[..], bound.clone()));
                    None
                }
                None => Some(&node.rules[..]),
            });
        };
        // The value as it stands, then each other member of its class.
        let members = classes.map_or(&[][..], |classes| classes.members_of(value));
        let readings =
            std::iter::once(value).chain(members.iter().copied().filter(|member| *member != value));
        for start in readings {
            if node.applied.is_empty() && node.numbers.is_empty() {
                break;
            }
            let mut at = start;
            loop {
                self.machine.step()?;
                at = self.machine.force(self.writer, at)?;
                if !node.numbers.is_empty() {
                    match self.closed_number(at)? {
                        Written::Unknown(unknown) => {
                            waits.get_or_insert(unknown);
                        }
                        Written::Number(negative, magnitude) => {
                            if let Some(child) = node.number(negative, &magnitude) {
                                let kept = bound.len();
                                let found = self.nested(|check| {
                                    check.match_node(child, rest, bound, waits, every, classes)
                                })?;
                                if found.is_some() {
                                    return Ok(found);
                                }
                                bound.truncate(kept);
                            }
                        }
                        Written::Applied(..) | Written::Other => {}
                    }
                }
                match self.symbol_of(at) {
                    Written::Unknown(unknown) => {
                        waits.get_or_insert(unknown);
                        break;
                    }
                    Written::Applied(symbol, arguments) => {
                        if let Some(child) = node.child(symbol, arguments.count()) {
                            let mut below = rest.to_vec();
                            for position in (0..arguments.count()).rev() {
                                let argument = self
                                    .machine
                                    .region()
                                    .argument(arguments, position)
                                    .ok_or(Wrong::malformed())?;
                                below.push(argument);
                            }
                            let kept = bound.len();
                            let found = self.nested(|check| {
                                check.match_node(child, &below, bound, waits, every, classes)
                            })?;
                            if found.is_some() {
                                return Ok(found);
                            }
                            bound.truncate(kept);
                        }
                    }
                    Written::Other | Written::Number(..) => {}
                }
                match self.opened_value(at)? {
                    Some(next) => at = next,
                    None => break,
                }
            }
        }
        if let Some(child) = &node.parameter {
            let kept = bound.len();
            bound.push(value);
            let found =
                self.nested(|check| check.match_node(child, rest, bound, waits, every, classes))?;
            if found.is_some() {
                return Ok(found);
            }
            bound.truncate(kept);
        }
        Ok(None)
    }

    /// The call at the head of a value read by a rule, where one reads
    /// it.
    pub(crate) fn rule_step(&mut self, value: Value) -> Result<Reading, Wrong> {
        let Some((call, tree)) = self.head_call(value, false) else {
            return Ok(Reading::None);
        };
        let mut todo = Vec::with_capacity(call.arguments.count() as usize);
        for position in (0..call.arguments.count()).rev() {
            let argument = self.machine.region().argument(call.arguments, position);
            todo.push(argument.ok_or(Wrong::malformed())?);
        }
        let (mut bound, mut waits) = (Vec::new(), None);
        let found = self.nested(|check| {
            check.match_node(tree, &todo, &mut bound, &mut waits, &mut None, None)
        })?;
        for rule in found.unwrap_or(&[]) {
            match self.rule_at(rule, &call, &bound)? {
                Reading::None => {}
                Reading::Waits(unknown) => {
                    waits.get_or_insert(unknown);
                }
                read @ Reading::Read(_) => return Ok(read),
            }
        }
        Ok(match waits {
            Some(unknown) => Reading::Waits(unknown),
            None => Reading::None,
        })
    }

    /// Whether the call at the head of a value has a rule with a
    /// condition on its head: where a reader of the decided procedures
    /// keeps the call as it stands (`luminus_checker_theories`, `equality/reading.rs`,
    /// `written_calls`). O(1).
    pub fn has_conditional_rule(&mut self, value: Value) -> bool {
        self.head_call(value, true).is_some()
    }

    /// The rules with a condition whose left side the call at the head of
    /// a value may be, each with the values of the binders its left side
    /// names, for the decided procedures (`language/theory.md`, Rules of
    /// computation). The tree only proposes: whoever reads a rule
    /// compares the call with the left side at those values. None where
    /// a position waits on an unknown. With `classes`, a position a left
    /// side names a member at is read as each value of its class (module
    /// top, Matching modulo classes). O(1) for a head with no such rule;
    /// otherwise one walk of its tree, every leaf kept.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn conditional_matches(
        &mut self,
        value: Value,
        classes: Option<&Classes>,
    ) -> Result<Vec<Matched<'s>>, Wrong> {
        // A value not forced yet, as the type a binding writes, is read
        // as what it is.
        let value = self.force(value)?;
        let Some((call, tree)) = self.head_call(value, true) else {
            return Ok(Vec::new());
        };
        let mut todo = Vec::with_capacity(call.arguments.count() as usize);
        for position in (0..call.arguments.count()).rev() {
            let argument = self.machine.region().argument(call.arguments, position);
            todo.push(argument.ok_or(Wrong::malformed())?);
        }
        let (mut bound, mut waits, mut every) = (Vec::new(), None, Some(Vec::new()));
        self.nested(|check| {
            check.match_node(tree, &todo, &mut bound, &mut waits, &mut every, classes)
        })?;
        let mut matched = Vec::new();
        for (rules, bound) in every.unwrap_or_default() {
            for rule in rules {
                let mut values = vec![None; rule.binders as usize];
                for (parameter, value) in rule.parameter_edges().zip(&bound) {
                    if let Some(parameter) = parameter {
                        values[parameter as usize].get_or_insert(*value);
                    }
                }
                matched.push(Matched { rule, values });
            }
        }
        Ok(matched)
    }

    /// The reading and the environment of the two sides of a rule at the
    /// values its parameter positions met, the first for each parameter.
    fn rule_sides(
        &mut self,
        rule: &'s Arc<Rule>,
        bound: &[Value],
    ) -> Result<Option<(Instance, Environment)>, Wrong> {
        let Some(lemma) = self.rule_lemma(rule)? else {
            return Ok(None);
        };
        let instance = lemma.reading();
        let mut values = vec![None; rule.binders as usize];
        for (parameter, value) in rule.parameter_edges().zip(bound) {
            if let Some(parameter) = parameter {
                values[parameter as usize].get_or_insert(*value);
            }
        }
        let values: Option<Vec<_>> = values.into_iter().collect();
        let values = values.ok_or(Wrong::NoRule)?;
        Ok(Some((instance, self.frame_of(&values))))
    }

    /// A call read by one rule at the values the tree found: the call is
    /// compared with the left side there, and is then the right side
    /// under what eliminated it.
    fn rule_at(
        &mut self,
        rule: &'s Arc<Rule>,
        call: &Call,
        bound: &[Value],
    ) -> Result<Reading, Wrong> {
        let Some((instance, environment)) = self.rule_sides(rule, bound)? else {
            return Ok(Reading::None);
        };
        let left = self
            .machine
            .evaluate(self.writer, instance, rule.lhs, environment)?;
        match self.calls_one(call.call, left)? {
            Conversion::Equal => {}
            Conversion::Apart(_) => return Ok(Reading::None),
            Conversion::Blocked(blocked) => {
                let Some(unknown) = self.kept.first_waits_on(blocked) else {
                    return Err(Wrong::malformed());
                };
                return Ok(Reading::Waits(unknown));
            }
        }
        let right = rule.right()?;
        let mut value = self
            .machine
            .evaluate(self.writer, instance, right, environment)?;
        for elimination in &call.eliminations {
            value = self
                .machine
                .eliminate_value(self.writer, value, *elimination)?;
        }
        Ok(Reading::Read(value))
    }

    /// Whether two calls of one member are one: the two mentions, and
    /// each pair of arguments by conversion. Neither call is opened.
    fn calls_one(&mut self, left: Value, right: Value) -> Result<Conversion, Wrong> {
        let start = self.reading_starts();
        let different = |check: &mut Self| check.different_since(start, left, right);
        let region = self.machine.region();
        if let Some(left) = left.as_it_stands().application(region) {
            let Some(right) = right.as_it_stands().application(region) else {
                return Ok(different(self));
            };
            let (Some(left_given), Some(right_given)) = (left.arguments(), right.arguments())
            else {
                return Ok(different(self));
            };
            if !self.machine.same_global(left.global(), right.global()) {
                return Ok(different(self));
            }
            let answer = self.arguments_compared(left_given, right_given)?;
            if answer.is_equal() && !self.rigids_one(left, right, false)? {
                return Ok(different(self));
            }
            return Ok(answer);
        }
        match left.as_it_stands() {
            ValueForm::Neutral(_) => {
                if right.as_it_stands().neutral().is_none() {
                    return Ok(different(self));
                }
                self.written_compared(left, right)
            }
            // A member applied is read above.
            ValueForm::Rigid(_)
            | ValueForm::Constructed(_)
            | ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => Ok(different(self)),
        }
    }

    /// A value read by a rule where it is stuck: `to` is the value
    /// opened by the definitions to the end, which waits. The calls
    /// opened on the way are asked in order, the value itself first and
    /// `to` last, where the way kept reaches it.
    pub(super) fn read_on_the_way(&mut self, from: Value, to: Value) -> Result<OnTheWay, Wrong> {
        self.read_until(from, Some(to), false)
    }

    /// Whether a rule may read a neutral: a rule is in force on the
    /// member at the head of its spine, which every level holds. A rule
    /// reads the call at the bottom of a spine (`head_call`), so where
    /// none is in force on the head none reads any level. O(1) where no
    /// rule is in force; otherwise O(log32 of the blocks with rules).
    pub(super) fn rules_on_head(&self, neutral: Neutral) -> bool {
        let head = self.machine.region()[neutral].head();
        let Some(called) = self.machine.region().member_called(head) else {
            return false;
        };
        let global = called.global();
        self.has_rules(global).is_some()
    }

    /// As `read_on_the_way`, to the value given or, with none, to where
    /// the way ends, at a value that does not open. Each step is read in
    /// the cell evaluation kept of it, or taken again where it kept none:
    /// a step that read the position keeps no cell, which outlives a move
    /// of it, and one that read a refinement keeps it only until the
    /// refinement ends (`luminus_values`, `Region::keep_step`); the calls
    /// past it are on the way all the same.
    /// A neutral that was opened through the weak head of what it
    /// eliminates (`luminus_values`, `opening.rs`, `towards_weak_head`) has no cell for
    /// each step: the calls opened on the way of what it eliminates are
    /// asked, and what a rule reads there is read under the neutral's own
    /// elimination. One level of nesting for each such neutral of a
    /// spine.
    ///
    /// A rule reads the call at the bottom of a spine, which every level
    /// at or above it holds (`head_call`), so the rules are asked of a
    /// spine once: not of what a neutral asked eliminates (`below`), not
    /// of a neutral over one asked that has an elimination (what is found
    /// through a spine is the weak head the walk inside ended at,
    /// eliminated once more), and not of a neutral found whole
    /// (`spine.rs`, Whole). Asking at each level would walk the spine to
    /// its call each time, the square of its depth.
    fn read_until(
        &mut self,
        from: Value,
        to: Option<Value>,
        below: bool,
    ) -> Result<OnTheWay, Wrong> {
        let mut at = from;
        // The neutral whose spine the rules were last asked of.
        let mut asked: Option<Neutral> = None;
        let mut first = true;
        loop {
            self.machine.step()?;
            at = self.machine.force(self.writer, at)?;
            let known = match at.as_it_stands().neutral() {
                Some(neutral) => {
                    let node = self.machine.region()[neutral];
                    (first && below)
                        || asked.is_some_and(|asked| {
                            node.of() == Some(asked)
                                && self.machine.region()[asked].elimination().is_some()
                        })
                        || self.machine.waits(self.writer, neutral, true)
                }
                None => false,
            };
            if !known && let Reading::Read(read) = self.rule_step(at)? {
                return Ok(OnTheWay::Read(read));
            }
            first = false;
            asked = at.as_it_stands().neutral();
            if Some(at) == to {
                return Ok(OnTheWay::Reached);
            }
            let next = match at.as_it_stands() {
                ValueForm::Neutral(neutral) => {
                    let node = self.machine.region()[neutral];
                    let writer = &*self.writer;
                    let through = self
                        .machine
                        .values()
                        .kept_through(neutral, |unknown| writer.solution(unknown).is_none());
                    match (node.unfolded(), through) {
                        (Some(unfolded), _) => Some(unfolded),
                        (None, Some(through)) => {
                            let (Some(of), Some(elimination)) = (node.of(), node.elimination())
                            else {
                                return Err(Wrong::malformed());
                            };
                            let inside = Value::neutral(of);
                            match self.nested(|check| check.read_until(inside, None, true))? {
                                OnTheWay::Read(read) => {
                                    let read = self.machine.eliminate_value(
                                        self.writer,
                                        read,
                                        elimination,
                                    )?;
                                    return Ok(OnTheWay::Read(read));
                                }
                                OnTheWay::Ended(Some(ended)) => asked = Some(ended),
                                OnTheWay::Reached | OnTheWay::Ended(_) => asked = None,
                            }
                            Some(through)
                        }
                        // A step that read the position keeps no cell,
                        // and one that read a refinement ended keeps it no
                        // more (`Region::keep_step`): it is taken again, so
                        // the way goes on to where the value waits.
                        (None, None) => self.machine.unfolded(self.writer, neutral)?,
                    }
                }
                // A value a refinement gave is read as one: what is found
                // through it rests on the refinements in force.
                ValueForm::Local(local) => self.machine.opened_local(local),
                ValueForm::Sort(..)
                | ValueForm::FunctionType(_)
                | ValueForm::Function(_)
                | ValueForm::Rigid(_)
                | ValueForm::Constructed(_)
                | ValueForm::TupleType(_)
                | ValueForm::Tuple(_)
                | ValueForm::Unknown(_)
                | ValueForm::Suspended(_)
                | ValueForm::Over(_)
                | ValueForm::Literal(_) => None,
            };
            match next {
                Some(next) => at = next,
                None => return Ok(OnTheWay::Ended(asked)),
            }
        }
    }

    /// What a rule with no condition gives of the call a value is, where
    /// the call is stuck: the step conversion and `Check::weak_head` take
    /// there, for a reader that opens a call by the machine alone, as
    /// decided equality does. None where no rule reads it. O(1) where its
    /// head has no rule.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn rule_read(&mut self, value: Value) -> Result<Option<Value>, Wrong> {
        match self.machine.force(self.writer, value)?.as_it_stands() {
            ValueForm::Neutral(neutral) => self.rule_step_where_stuck(neutral),
            rigid @ (ValueForm::Rigid(_) | ValueForm::Constructed(_)) => {
                Ok(match self.rule_step(Value::from(rigid))? {
                    Reading::Read(read) => Some(read),
                    Reading::None | Reading::Waits(_) => None,
                })
            }
            ValueForm::Sort(..)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => Ok(None),
        }
    }

    /// A neutral read by a rule on the call at its head, where the
    /// neutral is stuck. O(1) where the head has no rule.
    pub(crate) fn rule_step_where_stuck(
        &mut self,
        neutral: Neutral,
    ) -> Result<Option<Value>, Wrong> {
        if !self.rules_on_head(neutral) {
            return Ok(None);
        }
        let value = Value::neutral(neutral);
        let weak =
            self.nested(|check| Ok::<_, Wrong>(check.machine.weak_head(check.writer, value)?))?;
        if !self.is_stuck(weak) {
            return Ok(None);
        }
        match self.rule_step(value)? {
            Reading::Read(read) => Ok(Some(read)),
            Reading::None | Reading::Waits(_) => Ok(None),
        }
    }
}

/// What of `rules_of_computation.rs` the layers of the rules above conversion run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export
/// it. Each method is written once, in the `impl` below.
pub trait RulesOfComputationForRules<'s> {
    /// The lemma of a rule as the block in work mentions it, whose
    /// reading the two sides are read in. None where the block in work
    /// does not state the rule.
    fn rule_lemma(&mut self, rule: &'s Arc<Rule>) -> Result<Option<Mention>, Wrong>;
    /// The environment of a closed term under these values, the first
    /// outermost.
    fn frame_of<V: Copy + Into<Value>>(&mut self, values: &[V]) -> Environment;
}

impl<'s> RulesOfComputationForRules<'s> for Converting<'_, 's> {
    fn rule_lemma(&mut self, rule: &'s Arc<Rule>) -> Result<Option<Mention>, Wrong> {
        let (lemma, member) = rule.lemma();
        let Some((_, lemma)) = self.stated_mention(Stating::Rule, Some((lemma, member)))? else {
            return Ok(None);
        };
        let Some(neutral) = lemma.as_it_stands().neutral() else {
            return Err(Wrong::NoRule);
        };
        let Some(lemma) = self.machine.region()[neutral].head().definition() else {
            return Err(Wrong::NoRule);
        };
        Ok(Some(lemma))
    }

    fn frame_of<V: Copy + Into<Value>>(&mut self, values: &[V]) -> Environment {
        let given = self.machine.values().reserve(values.len());
        for (position, &value) in values.iter().enumerate() {
            self.machine.values().give(given, position as u32, value);
        }
        let frame = self.machine.values().frame_over(Environment::EMPTY, given);
        Environment::of(Environment::EMPTY, frame, values.len() as u32)
    }
}
