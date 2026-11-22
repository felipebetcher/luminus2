//! Rules of computation (`language/theory.md`, Rules of computation): a
//! call that is stuck and matches the left side of a rule in force is
//! read as its right side.
//!
//! The rules in force are those the block states (`Block::rules`), each
//! the mention of a lemma of a block admitted before, whose type is a
//! function to the `Computes` the library states: no proof rests on the
//! rule it proves. A rule is read off the type of its lemma, and stored
//! by the head of its left side. A rule with a condition, a binder the
//! left side does not name, is read by no conversion, so a block that
//! states one is refused.
//!
//! A rule fires where the head of a value is read (`evaluate.rs`,
//! `open`): a call whose definition computes is computed, and one that
//! waits, or whose definition does not unfold, is read by the first
//! rule whose left side it matches. Matching walks the left side
//! against the arguments: a parameter takes the value it meets, and one
//! met again asks that the two convert; a member applied reads the
//! value one step at a time until it is that member applied; a part
//! that names no parameter is evaluated and compared. The right side is
//! read at the values of the parameters, under the mention of the
//! lemma: the lemma proves the two sides equal, so a reading states
//! nothing the library has not proved.
//!
//! What keeps conversion a decision, that the rules end and agree, is
//! asked of each lemma by whoever proposes its block: a set of rules
//! that does not end reaches the bound of a rule, which refuses.
//!
//! Time: O(1) for a head with no rule. Otherwise, for each rule on the
//! head, one walk of its left side, each part read at the cost of its
//! weak head, and one evaluation of the right side. Space: the rules,
//! one entry each.

use luminus_structures::{Map, Set};

use luminus_terms::{Block, Declaration, Form, Known, Read, Stating, Target, Term};

use crate::World;
use crate::convert::Comparison;
use crate::evaluate::Reader;
use crate::values::{
    Elimination, Environment, Global, Head, Instance, Node, Refinements, Source, Spine, Value,
};
use crate::world::{Clock, Context, Wrong};
use luminus_rules::{Values, waits};

/// A rule of computation, as its lemma states it.
#[derive(Clone, Copy, Debug)]
pub struct Rule {
    /// The lemma, and the instance its mention reads it under.
    lemma: Global,
    instance: Instance,
    binders: u32,
    /// The two sides, terms of the lemma's block under its binders.
    left: Term,
    right: Term,
    /// How many arguments the left side gives its head.
    arity: usize,
}

/// The rules in force in the block in work, by the head of their left
/// side; and the members the block states it reads in a role a rule asks
/// for (`Known::stating`), by the role and the member the role names.
#[derive(Default)]
pub struct Rules {
    by_head: Map<Global, Vec<Rule>>,
    stated: Map<(Stating, Option<Global>), (Global, Instance)>,
}

impl Rules {
    /// The rules the block states. A mention that states a role a rule
    /// reads beside its terms (`Known::stating`) is no rule.
    ///
    /// # Errors
    ///
    /// `NoRule` where a mention is of a member of the block itself, or of
    /// one whose type states no rule that conversion reads.
    pub(crate) fn read(world: &World<'_>) -> Result<Rules, Wrong> {
        let reader = Reader {
            world,
            region: (),
            clock: Clock {
                declared: 0,
                position: 0,
            },
            refinements: Refinements::NONE,
            context: Context::EMPTY,
            depth: 0,
        };
        let mut rules = Rules::default();
        for &mention in world.block.rules() {
            let Form::Mention(target @ Target::Imported(_), site) = world.block.form(mention)
            else {
                return Err(Wrong::NoRule);
            };
            let (lemma, instance) = reader.global(Source::Work, Instance::OWN, target, site);
            if let Some((stating, named)) = reader.known(lemma).and_then(Known::stating) {
                let named = named.map(|named| reader.global(lemma.source, instance, named, None).0);
                rules.stated.insert((stating, named), (lemma, instance));
                continue;
            }
            let (head, rule) = reader.rule(lemma, instance).ok_or(Wrong::NoRule)?;
            rules.by_head.entry(head).or_default().push(rule);
        }
        Ok(rules)
    }

    /// The rules whose left side is a call of `head`.
    pub(crate) fn on(&self, head: Global) -> &[Rule] {
        self.by_head.get(&head).map_or(&[], Vec::as_slice)
    }

    /// The member the block states it reads in `stating` of `named`.
    pub(crate) fn stated(
        &self,
        stating: Stating,
        named: Option<Global>,
    ) -> Option<(Global, Instance)> {
        self.stated.get(&(stating, named)).copied()
    }

    fn any(&self) -> bool {
        !self.by_head.is_empty()
    }
}

impl<'w, 'b> Reader<'w, 'b> {
    /// The rules in force.
    fn rules(self) -> Option<&'w Rules> {
        self.world.rules.as_ref().ok().filter(|rules| rules.any())
    }

    /// A call of `global` given `spine`, opened: the definition unfolded,
    /// where it unfolds; where it then waits, or does not unfold, the
    /// call read by a rule of computation that matches it. None where
    /// neither opens it.
    #[waits]
    pub(crate) fn call_opened(
        self,
        global: Global,
        instance: Instance,
        spine: Spine,
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let body = match self.declaration(global) {
            Some(Declaration::Definition { body, .. }) if self.unfolds(global) => Some(body),
            _ => None,
        };
        let (eliminations, called) = {
            let eliminations = store.eliminations(spine);
            let called = match (self.rules(), eliminations.first()) {
                (Some(rules), Some(Elimination::Apply(arguments)))
                    if !rules.on(global).is_empty() =>
                {
                    Some(Values::of(run, store.list(*arguments)))
                }
                _ => None,
            };
            (Values::of(run, &eliminations), called)
        };
        let Some(arguments) = called else {
            let Some(body) = body else {
                return Ok(None);
            };
            let value = self
                .evaluate(global.source, instance, Environment::EMPTY, body)
                .await?;
            return self.eliminate_values(value, eliminations).await.map(Some);
        };
        let rest = Values::of(run, &eliminations.read(&run)[1..]);
        let unfolded = match body {
            Some(body) => {
                let function = self
                    .evaluate(global.source, instance, Environment::EMPTY, body)
                    .await?;
                let value = self.apply_values(function, arguments).await?;
                let head = self.weak_head(value).await?;
                if !matches!(store.node(head), Node::Waits { .. }) {
                    return self.eliminate_values(head, rest).await.map(Some);
                }
                Some(head)
            }
            None => None,
        };
        let read = match self.read_by_rule(global, arguments).await? {
            Some(read) => Some(read),
            None => unfolded,
        };
        match read {
            Some(value) => self.eliminate_values(value, rest).await.map(Some),
            None => Ok(None),
        }
    }

    /// The call of `global` at `arguments` read by the first rule in
    /// force that matches it.
    #[waits]
    fn read_by_rule(
        self,
        global: Global,
        arguments: Values<Value>,
    ) -> Result<Option<Value>, Wrong> {
        let Some(rules) = self.rules() else {
            return Ok(None);
        };
        for rule in rules.on(global) {
            if rule.arity != arguments.len(run) {
                continue;
            }
            let block = self.world.source(rule.lemma.source);
            let patterns: Values<Term> = match block.form(rule.left) {
                Form::Application { arguments, .. } => {
                    let patterns = Values::new(run);
                    for pattern in arguments.iter() {
                        patterns.push(run, pattern);
                    }
                    patterns
                }
                _ => Values::new(run),
            };
            // Each parameter met, with the value it is bound to.
            let bound = Values::new(run);
            let mut all = true;
            for index in 0..patterns.len(run).min(arguments.len(run)) {
                let (pattern, value) = (patterns.get(run, index), arguments.get(run, index));
                if !self.matches(rule, pattern, value, bound).await? {
                    all = false;
                    break;
                }
            }
            if !all {
                continue;
            }
            let mut environment = Environment::EMPTY;
            for binder in 0..rule.binders as usize {
                let value = bound_value(bound.read(&run), binder).ok_or(Wrong::NoRule)?;
                environment = self.store().push(environment, value);
            }
            return self
                .evaluate(rule.lemma.source, rule.instance, environment, rule.right)
                .await
                .map(Some);
        }
        Ok(None)
    }

    /// Whether `value` matches `pattern`, a part of the left side of
    /// `rule`, the parameters met so far in `bound`, each with its value.
    #[waits]
    fn matches(
        self,
        rule: &'w Rule,
        pattern: Term,
        value: Value,
        bound: Values<(usize, Value)>,
    ) -> Result<bool, Wrong> {
        let block = self.world.source(rule.lemma.source);
        let source = rule.lemma.source;
        match block.form(pattern) {
            Form::Variable(index) => {
                let binder = rule
                    .binders
                    .checked_sub(index + 1)
                    .ok_or(Wrong::Malformed)? as usize;
                return match bound_value(bound.read(&run), binder) {
                    None => {
                        bound.push(run, (binder, value));
                        Ok(true)
                    }
                    Some(met) => self.converts(met, value).await,
                };
            }
            // A part that names no parameter is the value it is.
            _ if block.free_range(pattern) == 0 => {
                let written = self
                    .evaluate(source, rule.instance, Environment::EMPTY, pattern)
                    .await?;
                return self.converts(written, value).await;
            }
            Form::List { items, .. } => {
                let mut rest = value;
                for index in 0..items.len() {
                    let Some([head, tail]) = self.list_parts(rest).await? else {
                        return Ok(false);
                    };
                    if !self.matches(rule, items.get(index), head, bound).await? {
                        return Ok(false);
                    }
                    rest = tail;
                }
                return Ok(self.list_parts(rest).await?.is_none() && self.is_nil(rest).await?);
            }
            _ => {}
        }
        let (head, patterns) = match block.form(pattern) {
            Form::Application {
                function,
                arguments,
            } => {
                let patterns = Values::new(run);
                for pattern in arguments.iter() {
                    patterns.push(run, pattern);
                }
                (function, patterns)
            }
            _ => (pattern, Values::new(run)),
        };
        let Form::Mention(target, site) = block.form(head) else {
            return Ok(false);
        };
        let (member, _) = self.global(source, rule.instance, target, site);
        let arguments = Values::new(run);
        if !self
            .applied_as(member, patterns.len(run), value, arguments)
            .await?
        {
            return Ok(false);
        }
        for index in 0..patterns.len(run).min(arguments.len(run)) {
            let (pattern, argument) = (patterns.get(run, index), arguments.get(run, index));
            if !self.matches(rule, pattern, argument, bound).await? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether `value` reads as `member` applied to `count` arguments,
    /// read one step at a time until it is: its arguments pushed to
    /// `arguments`.
    #[waits]
    fn applied_as(
        self,
        member: Global,
        count: usize,
        value: Value,
        arguments: Values<Value>,
    ) -> Result<bool, Wrong> {
        let store = self.store();
        let mut value = value;
        loop {
            let found = match self.rigid_parts(value) {
                Some((global, _, found)) if global == member && found.len() == count => {
                    Some(Values::of(run, &found))
                }
                _ => None,
            };
            if let Some(found) = found {
                for argument in found.read(&run) {
                    arguments.push(run, *argument);
                }
                return Ok(true);
            }
            if let Node::Waits {
                head: Head::Global(global, _),
                spine,
            } = store.node(value)
                && global == member
            {
                let given = match store.eliminations(spine)[..] {
                    [] if count == 0 => Some(&[][..]),
                    [Elimination::Apply(given)] if store.list(given).len() == count => {
                        Some(store.list(given))
                    }
                    _ => None,
                };
                if let Some(given) = given {
                    for argument in given {
                        arguments.push(run, *argument);
                    }
                    return Ok(true);
                }
            }
            match self.open(value).await? {
                Some(opened) => value = opened,
                None => return Ok(false),
            }
        }
    }

    /// The item and the rest of a list made with its `.Prepend`; none for
    /// any other value.
    #[waits]
    fn list_parts(self, list: Value) -> Result<Option<[Value; 2]>, Wrong> {
        let list = self.weak_head(list).await?;
        let Some((constructor, _, arguments)) = self.rigid_parts(list) else {
            return Ok(None);
        };
        Ok(match (self.list_constructor(constructor), &arguments[..]) {
            (Some(1), [_, head, tail]) => Some([*head, *tail]),
            _ => None,
        })
    }

    #[waits]
    fn is_nil(self, list: Value) -> Result<bool, Wrong> {
        let list = self.weak_head(list).await?;
        Ok(self
            .rigid_parts(list)
            .is_some_and(|(constructor, _, _)| self.list_constructor(constructor) == Some(0)))
    }

    /// The number of a constructor of the `List`.
    fn list_constructor(self, constructor: Global) -> Option<u32> {
        let block = self.world.source(constructor.source);
        let Some(Declaration::Constructor { former, number, .. }) =
            block.declaration(constructor.member)
        else {
            return None;
        };
        (block.known(former) == Some(Known::List)).then_some(number)
    }

    /// Whether two values convert, their levels aside: a rule is at every
    /// level of its lemma's mention.
    #[waits]
    pub(crate) fn converts(self, one: Value, other: Value) -> Result<bool, Wrong> {
        match self.compare(self.depth, one, other, Comparison::Same).await {
            Err(Wrong::Missing(_)) => Ok(false),
            answer => answer,
        }
    }
}

impl<'w, 'b, R: Copy> Reader<'w, 'b, R> {
    /// The rule the type of `lemma` states, read under `instance`, and
    /// the head of its left side: none where the type is no function to
    /// `Computes`, where the left side is no call of a definition or a
    /// declared member, or where a binder is a condition.
    fn rule(self, lemma: Global, instance: Instance) -> Option<(Global, Rule)> {
        let block = self.world.source(lemma.source);
        let type_ = block.declaration(lemma.member)?.type_();
        let (binders, stated) = match block.form(type_) {
            Form::FunctionType {
                binders, result, ..
            } => (binders.len() as u32, result),
            _ => (0, type_),
        };
        let Form::Application {
            function,
            arguments,
        } = block.form(stated)
        else {
            return None;
        };
        let Form::Mention(computes, site) = block.form(function) else {
            return None;
        };
        let (computes, _) = self.global(lemma.source, instance, computes, site);
        if !matches!(self.known(computes), Some(Known::Computes { .. })) || arguments.len() != 3 {
            return None;
        }
        let (left, right) = (arguments.get(1), arguments.get(2));
        let (head, arity) = match block.form(left) {
            Form::Application {
                function,
                arguments,
            } => (function, arguments.len()),
            _ => (left, 0),
        };
        let Form::Mention(target, site) = block.form(head) else {
            return None;
        };
        let (head, _) = self.global(lemma.source, instance, target, site);
        if !matches!(
            self.world.source(head.source).declaration(head.member),
            Some(
                Declaration::Definition { .. }
                    | Declaration::External { .. }
                    | Declaration::Declared { .. }
            )
        ) {
            return None;
        }
        let named = parameters_named(block, left, binders);
        if named.iter().any(|named| !named) {
            return None;
        }
        Some((
            head,
            Rule {
                lemma,
                instance,
                binders,
                left,
                right,
                arity,
            },
        ))
    }
}

/// The value `bound` gives `binder`, where it gives one.
fn bound_value(bound: &[(usize, Value)], binder: usize) -> Option<Value> {
    bound
        .iter()
        .find(|(at, _)| *at == binder)
        .map(|(_, value)| *value)
}

/// Which of the `binders` around it the term `left` names, the first
/// binder the outermost: the binders of a lemma its rule's left side
/// names, whose others are its conditions; the binders before a key its
/// type names (`features/constants.rs`). A walk on a stack of its own.
pub(crate) fn parameters_named(
    block: &luminus_terms::Block,
    left: Term,
    binders: u32,
) -> Vec<bool> {
    let mut named = vec![false; binders as usize];
    let mut pending = vec![(left, 0u32)];
    while let Some((term, under)) = pending.pop() {
        match block.form(term) {
            Form::Variable(index) if index >= under => {
                if let Some(binder) = binders.checked_sub(index - under + 1) {
                    named[binder as usize] = true;
                }
            }
            form => form.parts(|branch| block.branch_form(branch), &mut |part, inside| {
                pending.push((part, under + inside));
            }),
        }
    }
    named
}

/// The binders of the function type `term`, written in `block`, that a
/// later binder's type or the result calls through, by their positions:
/// a call whose callee is the binder. One loop over the parts still to
/// read, each with the binders of the type before it and its own binders
/// opened around it.
pub(crate) fn calls_through(block: &Block, term: Term) -> Vec<u32> {
    let Form::FunctionType {
        binders, result, ..
    } = block.form(term)
    else {
        return Vec::new();
    };
    let mut called = Vec::new();
    let mut work: Vec<(Term, u32, u32)> = Vec::new();
    for position in 1..binders.len() {
        work.push((binders.get(position).type_, position as u32, 0));
    }
    work.push((result, binders.len() as u32, 0));
    let mut seen = Set::default();
    while let Some((term, before, inside)) = work.pop() {
        // A term that sees no binder of the type calls through none.
        if block.free_range(term) <= inside || !seen.insert((term, before, inside)) {
            continue;
        }
        let form = block.form(term);
        if let Form::Application { function, .. } = form
            && let Form::Variable(index) = block.form(function)
            && let Some(out) = index.checked_sub(inside)
            && out < before
        {
            called.push(before - 1 - out);
        }
        form.parts(|branch| block.branch_form(branch), &mut |part, more| {
            work.push((part, before, inside + more))
        });
    }
    called.sort_unstable();
    called.dedup();
    called
}
