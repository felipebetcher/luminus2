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
//! `symbol_of` is the one place that says which member a value is
//! written with: a closed `Natural` is `.Zero` or `.Successor` there,
//! and a list `.Nil` or `.Prepend`. Where a left side writes a number,
//! the argument is read as a closed number, through every layer, and
//! goes down the edge of the number equal to it (`closed_number`).
//!
//! Time: O(1) for a head with no rule. Otherwise one read of each
//! position the left sides on the head name, each tried as its member
//! and as a parameter, then one comparison of the call with the left
//! side and one evaluation of the right side. Space: the values those
//! make.

use std::sync::Arc;

use crate::rules::check::Check;
use crate::rules::convert::Mode;
use luminus_terms::Site;

use crate::rules::rules_in_force::{Key, Node, Rule, Symbol};
use crate::rules::run::{Conversion, Part, Run, Wrong};
use crate::rules::value::{
    Arguments, Elimination, Environment, Global, Head, Instance, Neutral, Value,
};

/// What a rule makes of a value.
pub(crate) enum Reading<U> {
    /// No rule reads it.
    None,
    Read(Value<U>),
    /// A rule may read it once this unknown is solved.
    Waits(U),
}

/// The call at the head of a value, and what eliminates it, innermost
/// first.
struct Call<U> {
    global: Global,
    arguments: Arguments,
    call: Value<U>,
    eliminations: Vec<Elimination>,
}

/// How a value is written, for a pattern.
enum Written<U> {
    Applied(Symbol, Arguments),
    /// A closed number: whether it is below zero, and its magnitude.
    Number(bool, Vec<u32>),
    Unknown(U),
    Other,
}

impl<'s, R: Run<'s>> Check<'s, R> {
    pub(crate) fn symbol(&self, global: Global) -> Symbol {
        Symbol {
            block: self
                .state
                .block_of(global)
                .map_or_else(|| self.run.address(), |block| Arc::as_ptr(block) as usize),
            member: global.member,
        }
    }

    /// Whether the rules in force hold a left side on a member. O(1)
    /// where no rule is in force.
    fn has_rules(&self, global: Global) -> Option<&'s Node> {
        if !self.run.any_rules() {
            return None;
        }
        let symbol = self.symbol(global);
        self.run.rules(symbol)?.head(symbol)?.tree.as_deref()
    }

    /// Whether a value that does not open is a call that waits: a local,
    /// a neutral, or what a member with no body gives.
    pub(crate) fn is_stuck(&mut self, value: Value<R::Unknown>) -> bool {
        match value {
            Value::Local(_) | Value::Neutral(_) => true,
            Value::Rigid(rigid) => {
                let global = self.state.region.rigids[rigid.0].global;
                self.state.has_no_body(&self.run, global)
            }
            _ => false,
        }
    }

    /// The call at the head of a value, where the head has a rule.
    fn head_call(&mut self, value: Value<R::Unknown>) -> Option<(Call<R::Unknown>, &'s Node)> {
        let rigid_call = |check: &mut Self, rigid: crate::rules::value::Rigid, eliminations| {
            let node = check.state.region.rigids[rigid.0];
            let tree = check.has_rules(node.global)?;
            Some((
                Call {
                    global: node.global,
                    arguments: node.arguments?,
                    call: Value::Rigid(rigid),
                    eliminations,
                },
                tree,
            ))
        };
        let mut neutral = match value {
            Value::Rigid(rigid) => return rigid_call(self, rigid, Vec::new()),
            Value::Neutral(neutral) => neutral,
            _ => return None,
        };
        let head = self.state.region.neutrals[neutral.0].head;
        let tree = match head {
            Head::Definition { global, .. } => self.has_rules(global)?,
            Head::Member(rigid) => {
                let global = self.state.region.rigids[rigid.0].global;
                self.has_rules(global)?
            }
            _ => return None,
        };
        let mut eliminations = Vec::new();
        loop {
            let node = self.state.region.neutrals[neutral.0];
            match (node.of, node.elimination, node.head) {
                (None, Some(elimination), Head::Member(rigid)) => {
                    eliminations.push(elimination);
                    eliminations.reverse();
                    return rigid_call(self, rigid, eliminations);
                }
                (Some(of), Some(elimination), Head::Definition { global, .. }) => {
                    let below = self.state.region.neutrals[of.0];
                    if let (None, Elimination::Apply(arguments)) = (below.of, elimination)
                        && below.elimination.is_none()
                    {
                        eliminations.reverse();
                        return Some((
                            Call {
                                global,
                                arguments,
                                call: Value::Neutral(neutral),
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
    fn symbol_of(&mut self, value: Value<R::Unknown>) -> Written<R::Unknown> {
        if let Some(unknown) = self.state.flexible(value) {
            return Written::Unknown(unknown);
        }
        // A number and a list are written with the constructor they
        // stand for.
        let Ok(value) = self.state.constructor_form(&self.run, value) else {
            return Written::Other;
        };
        match value {
            Value::Rigid(rigid) => {
                let node = self.state.region.rigids[rigid.0];
                Written::Applied(
                    self.symbol(node.global),
                    node.arguments.unwrap_or(Arguments::NONE),
                )
            }
            Value::Neutral(neutral) => {
                let node = self.state.region.neutrals[neutral.0];
                let (
                    Some(of),
                    Some(Elimination::Apply(arguments)),
                    Head::Definition { global, .. },
                ) = (node.of, node.elimination, node.head)
                else {
                    return Written::Other;
                };
                let below = self.state.region.neutrals[of.0];
                if below.of.is_none() && below.elimination.is_none() {
                    Written::Applied(self.symbol(global), arguments)
                } else {
                    Written::Other
                }
            }
            _ => Written::Other,
        }
    }

    /// A value as the closed number it is: a number of a fixed type as
    /// it stands, and a `Natural` through every layer of it, however it
    /// is written. O(the layers, each costing its words).
    fn closed_number(&mut self, value: Value<R::Unknown>) -> Result<Written<R::Unknown>, Wrong> {
        if let Value::Literal(literal) = value
            && let crate::rules::value::LiteralNode::Word {
                negative,
                magnitude,
                ..
            } = self.state.region.literals[literal.0]
        {
            let words = self.state.region.words(magnitude).to_vec();
            return Ok(Written::Number(negative, words));
        }
        if self.state.layer(&self.run, value).of.is_none() {
            return Ok(Written::Other);
        }
        let form = self.natural_form(value)?;
        Ok(match form.rest {
            None => Written::Number(false, form.closed),
            Some(rest) => match self.state.flexible(rest) {
                Some(unknown) => Written::Unknown(unknown),
                None => Written::Other,
            },
        })
    }

    /// The rules whose left side matches the values still to read, from
    /// a node of the tree, with the value each parameter position met.
    /// `todo` holds the values to read, the next one last.
    fn match_node(
        &mut self,
        node: &'s Node,
        todo: &[Value<R::Unknown>],
        bound: &mut Vec<Value<R::Unknown>>,
        waits: &mut Option<R::Unknown>,
    ) -> Result<Option<&'s [Arc<Rule>]>, Wrong> {
        let Some((&value, rest)) = todo.split_last() else {
            return Ok((!node.rules.is_empty()).then_some(&node.rules[..]));
        };
        if !node.applied.is_empty() || !node.numbers.is_empty() {
            let mut at = value;
            loop {
                self.state.step()?;
                at = self.state.force(&self.run, at)?;
                if !node.numbers.is_empty() {
                    match self.closed_number(at)? {
                        Written::Unknown(unknown) => {
                            waits.get_or_insert(unknown);
                        }
                        Written::Number(negative, magnitude) => {
                            if let Some(child) = node.number(negative, &magnitude) {
                                let kept = bound.len();
                                let found = self
                                    .nested(|check| check.match_node(child, rest, bound, waits))?;
                                if found.is_some() {
                                    return Ok(found);
                                }
                                bound.truncate(kept);
                            }
                        }
                        _ => {}
                    }
                }
                match self.symbol_of(at) {
                    Written::Unknown(unknown) => {
                        waits.get_or_insert(unknown);
                        break;
                    }
                    Written::Applied(symbol, arguments) => {
                        if let Some(child) = node.child(symbol, arguments.count) {
                            let mut below = rest.to_vec();
                            for position in (0..arguments.count).rev() {
                                let argument = self
                                    .state
                                    .region
                                    .value(arguments.start + position)
                                    .ok_or(Wrong::Malformed)?;
                                below.push(argument);
                            }
                            let kept = bound.len();
                            let found =
                                self.nested(|check| check.match_node(child, &below, bound, waits))?;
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
            let found = self.nested(|check| check.match_node(child, rest, bound, waits))?;
            if found.is_some() {
                return Ok(found);
            }
            bound.truncate(kept);
        }
        Ok(None)
    }

    /// The call at the head of a value read by a rule, where one reads
    /// it.
    pub(crate) fn rule_step(
        &mut self,
        value: Value<R::Unknown>,
    ) -> Result<Reading<R::Unknown>, Wrong> {
        let Some((call, tree)) = self.head_call(value) else {
            return Ok(Reading::None);
        };
        if let Some(block) = self.state.block_of(call.global) {
            self.run.read(block, call.global.member, Part::Rules);
        }
        let mut todo = Vec::with_capacity(call.arguments.count as usize);
        for position in (0..call.arguments.count).rev() {
            let argument = self.state.region.value(call.arguments.start + position);
            todo.push(argument.ok_or(Wrong::Malformed)?);
        }
        let (mut bound, mut waits) = (Vec::new(), None);
        let found = self.nested(|check| check.match_node(tree, &todo, &mut bound, &mut waits))?;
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
            Some(unknown) => {
                self.rule_waits.get_or_insert(unknown);
                Reading::Waits(unknown)
            }
            None => Reading::None,
        })
    }

    /// The lemma of a rule as the block in work mentions it: the
    /// member, the mention, and the reading of its block under the
    /// mention, which the two sides are read in. None where the block in
    /// work does not state the rule.
    #[expect(clippy::type_complexity, reason = "the parts of one mention")]
    pub(crate) fn rule_lemma(
        &mut self,
        rule: &'s Arc<Rule>,
    ) -> Result<Option<(Global, Instance, Option<Site>, Instance)>, Wrong> {
        let Some(mention) = self.run.rule_read(rule) else {
            return Ok(None);
        };
        let lemma = self.evaluate(mention, Environment::EMPTY)?;
        let Value::Neutral(neutral) = lemma else {
            return Err(Wrong::NoRule);
        };
        let Head::Definition { global, at, site } = self.state.region.neutrals[neutral.0].head
        else {
            return Err(Wrong::NoRule);
        };
        let same = self
            .state
            .block_of(global)
            .is_some_and(|block| Arc::ptr_eq(block, &rule.lemma))
            && global.member == rule.member;
        if !same {
            return Err(Wrong::NoRule);
        }
        let instance = self.state.instance_of(&self.run, global, at, site)?;
        Ok(Some((global, at, site, instance)))
    }

    /// The environment of a closed term under these values, the first
    /// outermost.
    pub(crate) fn frame_of(&mut self, values: &[Value<R::Unknown>]) -> Environment {
        let given = self.state.region.reserve(values.len());
        for (position, value) in values.iter().enumerate() {
            self.state
                .region
                .give(given.start + position as u32, *value);
        }
        let frame = self
            .state
            .region
            .frame_over(Environment::EMPTY, given.start);
        Environment::of(Environment::EMPTY, frame, values.len() as u32)
    }

    /// The reading and the environment of the two sides of a rule at the
    /// values its parameter positions met, the first for each parameter.
    fn rule_sides(
        &mut self,
        rule: &'s Arc<Rule>,
        bound: &[Value<R::Unknown>],
    ) -> Result<Option<(Instance, Environment)>, Wrong> {
        let Some((_, _, _, instance)) = self.rule_lemma(rule)? else {
            return Ok(None);
        };
        let mut values = vec![None; rule.binders as usize];
        let parameters = rule.keys.iter().filter_map(|key| match key {
            Key::Parameter(parameter) => Some(*parameter),
            Key::Applied { .. } | Key::Number => None,
        });
        for (parameter, value) in parameters.zip(bound) {
            values[parameter as usize].get_or_insert(*value);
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
        call: &Call<R::Unknown>,
        bound: &[Value<R::Unknown>],
    ) -> Result<Reading<R::Unknown>, Wrong> {
        let Some((instance, environment)) = self.rule_sides(rule, bound)? else {
            return Ok(Reading::None);
        };
        let left = self
            .state
            .evaluate(&self.run, instance, rule.lhs, environment)?;
        match self.calls_one(call.call, left)? {
            Conversion::Equal => {}
            Conversion::Different => return Ok(Reading::None),
            Conversion::Stuck(unknown) => return Ok(Reading::Waits(unknown)),
        }
        let mut value = self
            .state
            .evaluate(&self.run, instance, rule.rhs, environment)?;
        for elimination in &call.eliminations {
            value = self.state.eliminate_value(&self.run, value, *elimination)?;
        }
        Ok(Reading::Read(value))
    }

    /// Whether two calls of one member are one: the two mentions, and
    /// each pair of arguments by conversion. Neither call is opened.
    fn calls_one(
        &mut self,
        left: Value<R::Unknown>,
        right: Value<R::Unknown>,
    ) -> Result<Conversion<R::Unknown>, Wrong> {
        match (left, right) {
            (Value::Neutral(_), Value::Neutral(_)) => self.written_one(left, right, Mode::Lazy),
            (Value::Rigid(left), Value::Rigid(right)) => {
                let (left, right) = (
                    self.state.region.rigids[left.0],
                    self.state.region.rigids[right.0],
                );
                let (Some(left_given), Some(right_given)) = (left.arguments, right.arguments)
                else {
                    return Ok(Conversion::Different);
                };
                if !self.state.same_global(left.global, right.global) {
                    return Ok(Conversion::Different);
                }
                let answer = self.compare_arguments(
                    left_given,
                    right_given,
                    left_given.count,
                    Mode::Lazy,
                    None,
                )?;
                if answer == Conversion::Equal && !self.rigids_one(left, right, false)? {
                    return Ok(Conversion::Different);
                }
                Ok(answer)
            }
            _ => Ok(Conversion::Different),
        }
    }

    /// A value read by a rule where it is stuck: `to` is the value
    /// opened by the definitions to the end, which waits. The calls
    /// opened on the way are asked in order, the value itself first.
    pub(crate) fn read_on_the_way(
        &mut self,
        from: Value<R::Unknown>,
        to: Value<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        self.read_until(from, Some(to))
    }

    /// As `read_on_the_way`, to the value given or, with none, to the
    /// end of what is kept opened. A neutral that was opened through
    /// the weak head of what it eliminates (`evaluate.rs`,
    /// `towards_weak_head`) has no cell for each step: the calls opened
    /// on the way of what it eliminates are asked, and what a rule reads
    /// there is read under the neutral's own elimination. One level of
    /// nesting for each such neutral of a spine.
    fn read_until(
        &mut self,
        from: Value<R::Unknown>,
        to: Option<Value<R::Unknown>>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let mut at = from;
        loop {
            self.state.step()?;
            at = self.state.force(&self.run, at)?;
            if let Reading::Read(read) = self.rule_step(at)? {
                return Ok(Some(read));
            }
            if Some(at) == to {
                return Ok(None);
            }
            let next = match at {
                Value::Neutral(neutral) => {
                    let node = self.state.region.neutrals[neutral.0];
                    match (node.unfolded, self.state.region.through.get(neutral)) {
                        (Some(unfolded), _) => Some(unfolded),
                        (None, Some(through)) => {
                            let (Some(of), Some(elimination)) = (node.of, node.elimination) else {
                                return Err(Wrong::Malformed);
                            };
                            let inside = Value::Neutral(of);
                            if let Some(read) =
                                self.nested(|check| check.read_until(inside, None))?
                            {
                                let read =
                                    self.state.eliminate_value(&self.run, read, elimination)?;
                                return Ok(Some(read));
                            }
                            Some(through)
                        }
                        (None, None) => None,
                    }
                }
                // A value a refinement gave is read as one: what is found
                // through it rests on the refinements in force.
                Value::Local(local) => self.state.opened_local(local),
                _ => None,
            };
            match next {
                Some(next) => at = next,
                None => return Ok(None),
            }
        }
    }

    /// A neutral read by a rule on the call at its head, where the
    /// neutral is stuck. O(1) where the head has no rule.
    pub(crate) fn rule_step_where_stuck(
        &mut self,
        neutral: Neutral<R::Unknown>,
    ) -> Result<Option<Value<R::Unknown>>, Wrong> {
        let head = self.state.region.neutrals[neutral.0].head;
        let global = match head {
            Head::Definition { global, .. } => global,
            Head::Member(rigid) => self.state.region.rigids[rigid.0].global,
            _ => return Ok(None),
        };
        if self.has_rules(global).is_none() {
            return Ok(None);
        }
        let value = Value::Neutral(neutral);
        let weak = self.nested(|check| check.state.weak_head(&check.run, value))?;
        if !self.is_stuck(weak) {
            return Ok(None);
        }
        match self.rule_step(value)? {
            Reading::Read(read) => Ok(Some(read)),
            _ => Ok(None),
        }
    }
}
