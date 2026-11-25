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

use luminus_terms::{Declaration, Form, Known, Stating, Target, Term, Terms};

use crate::World;
use crate::convert::Comparison;
use crate::evaluate::Reader;
use crate::values::{
    Elimination, Environment, Global, Head, HolesThrough, Instance, Node, Refinements, Source,
    Spine, Value, WeakHead,
};
use crate::world::{Clock, Context, Wrong};
use luminus_rules::{FrozenArray, InRun, waits};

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
            clock: Clock::FINISHED,
            refinements: Refinements::NONE,
            context: Context::EMPTY,
            depth: 0,
            reading: crate::evaluate::Reading::Opened,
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

    /// Whether the call of `global` given `spine` passes, at a parameter
    /// of the list its cycle goes down by, a piece of a variable: a
    /// projection or an application of it, alone or under further ones.
    /// Such a call does not unfold (`language/syntax.md`, When a definition
    /// unfolds): it would go down without taking a constructor apart, and
    /// so would the call its body makes, without end, as a function with a
    /// fuel does on a fuel that is not known. O(the list), each argument
    /// read at its node, each hole at its head read through: a hole told a
    /// piece is a piece, whenever it is read.
    #[waits]
    fn goes_down_on_a_piece(self, global: Global, spine: Spine) -> Result<bool, Wrong> {
        let store = self.store();
        let Some(Elimination::Apply(arguments)) = store.eliminations(spine).first().copied() else {
            return Ok(false);
        };
        let arguments = store.list(arguments);
        let Some(termination) = self.world.source(global.source).termination(global.member) else {
            return Ok(false);
        };
        for index in 0..termination.order.len() {
            let luminus_terms::Measure::Parameter(position) = termination.order[index] else {
                continue;
            };
            let Some(&argument) = arguments.get(position as usize) else {
                continue;
            };
            if is_piece(store, self.holes_read(argument).await?) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The call `value` is, at its weak head, where it calls a definition
    /// written `#[unfolds_only_when_closed]`. O(1).
    pub(crate) fn held_definition(self, value: WeakHead) -> Option<(Global, Instance, Spine)> {
        let Node::Waits {
            head: Head::Global(global, instance),
            spine,
        } = self.store().node(value)
        else {
            return None;
        };
        self.world
            .source(global.source)
            .only_when_closed(global.member)
            .then_some((global, instance, spine))
    }

    /// Whether the call of `held`, a definition written
    /// `#[unfolds_only_when_closed]`, given `spine`, is held shut: it
    /// unfolds only where the arguments it is applied to name no
    /// variable, read through each hole once it is told
    /// (`language/theory.md`, Conversion and equality). O(the values the
    /// arguments reach).
    #[waits]
    fn held_shut(self, spine: Spine) -> Result<bool, Wrong> {
        let store = self.store();
        let Some(Elimination::Apply(arguments)) = store.eliminations(spine).first().copied() else {
            return Ok(false);
        };
        let arguments = store.list(arguments);
        for index in 0..arguments.len() {
            if !self.world.named(arguments[index]).await?.is_empty() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// A call of `global` given `spine`, opened: the definition unfolded,
    /// where it unfolds; where it then waits, or does not unfold, the
    /// call read by a rule of computation that matches it. None where
    /// neither opens it. A call held shut is unfolded only as the step
    /// conversion takes where it is of no number system's type
    /// (`held_step`, `convert.rs`).
    #[waits]
    pub(crate) fn call_opened(
        self,
        global: Global,
        instance: Instance,
        spine: Spine,
        held_step: bool,
    ) -> Result<Option<Value>, Wrong> {
        let held = !held_step
            && self
                .world
                .source(global.source)
                .only_when_closed(global.member);
        let opens = !(held && self.held_shut(spine).await?);
        let store = self.store();
        let declared = loop {
            match self.declaration_now(global) {
                Ok(declared) => break declared?,
                Err(fact) => self.wait_for(fact).await?,
            }
        };
        let unfolds = loop {
            match self.unfolds_now(global) {
                Ok(unfolds) => break unfolds,
                Err(wanted) => {
                    self.world.reply(self.region, wanted).await?;
                }
            }
        };
        let piece = opens && unfolds && self.goes_down_on_a_piece(global, spine).await?;
        let body = match declared {
            Some((Declaration::Definition { body, .. }, source)) if opens && unfolds && !piece => {
                Some((body, source))
            }
            _ => None,
        };
        let (eliminations, called) = {
            let eliminations = store.eliminations(spine);
            let called = match (self.rules(), eliminations.first()) {
                (Some(rules), Some(Elimination::Apply(arguments)))
                    if !rules.on(global).is_empty() =>
                {
                    Some(store.list(*arguments))
                }
                _ => None,
            };
            (self.freeze(&eliminations), called)
        };
        let Some(arguments) = called else {
            let Some((body, source)) = body else {
                return Ok(None);
            };
            let value = self
                .evaluate(source, instance, Environment::EMPTY, body)
                .await?;
            return self.eliminate(value, eliminations).await.map(Some);
        };
        let rest = &eliminations[1..];
        let unfolded = match body {
            Some((body, source)) => {
                let function = self
                    .evaluate(source, instance, Environment::EMPTY, body)
                    .await?;
                let value = self.apply(function, arguments).await?;
                let head = self.weak_head(value).await?;
                if !matches!(store.node(head), Node::Waits { .. }) {
                    return self.eliminate(head.value(), rest).await.map(Some);
                }
                Some(head)
            }
            None => None,
        };
        let read = match self.read_by_rule(global, arguments).await? {
            Some(read) => Some(read),
            None => unfolded.map(WeakHead::value),
        };
        match read {
            Some(value) => self.eliminate(value, rest).await.map(Some),
            None => Ok(None),
        }
    }

    /// The call of `global` at `arguments` read by the first rule in
    /// force that matches it.
    #[waits]
    fn read_by_rule(self, global: Global, arguments: &'w [Value]) -> Result<Option<Value>, Wrong> {
        let Some(rules) = self.rules() else {
            return Ok(None);
        };
        for rule in rules.on(global) {
            if rule.arity != arguments.len() {
                continue;
            }
            let block = self.world.source(rule.lemma.source);
            let patterns = match block.form(rule.left) {
                Form::Application { arguments, .. } => Some(arguments),
                _ => None,
            };
            let count = patterns.map_or(0, Terms::len);
            // Each parameter met, with the value it is bound to.
            let mut bound = Some(FrozenArray::new());
            for index in 0..count.min(arguments.len()) {
                let (Some(patterns), Some(met)) = (patterns, bound) else {
                    break;
                };
                bound = self
                    .matches(rule, patterns.get(index), arguments[index], met)
                    .await?;
            }
            let Some(bound) = bound else {
                continue;
            };
            let mut environment = Environment::EMPTY;
            for binder in 0..rule.binders as usize {
                let value = bound_value(&bound, binder).ok_or(Wrong::NoRule)?;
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
    /// `rule`, the parameters met so far in `bound`, each with its value:
    /// `bound` with the parameters the match meets, none where it does
    /// not match.
    #[waits]
    fn matches(
        self,
        rule: &'w Rule,
        pattern: Term,
        value: Value,
        bound: Bound<'w>,
    ) -> Result<Option<Bound<'w>>, Wrong> {
        let block = self.world.source(rule.lemma.source);
        let source = rule.lemma.source;
        match block.form(pattern) {
            Form::Variable(index) => {
                let binder = rule
                    .binders
                    .checked_sub(index + 1)
                    .ok_or(Wrong::Malformed)? as usize;
                return match bound_value(&bound, binder) {
                    None => Ok(Some(bound.push(self, (binder, value)))),
                    Some(met) => Ok(self.converts(met, value).await?.then_some(bound)),
                };
            }
            // A part that names no parameter is the value it is.
            _ if block.free_range(pattern) == 0 => {
                let written = self
                    .evaluate(source, rule.instance, Environment::EMPTY, pattern)
                    .await?;
                return Ok(self.converts(written, value).await?.then_some(bound));
            }
            Form::List { items, .. } => {
                let mut rest = value;
                let mut bound = bound;
                for index in 0..items.len() {
                    let Some([head, tail]) = self.list_parts(rest).await? else {
                        return Ok(None);
                    };
                    let Some(met) = self.matches(rule, items.get(index), head, bound).await? else {
                        return Ok(None);
                    };
                    bound = met;
                    rest = tail;
                }
                let ends = self.list_parts(rest).await?.is_none() && self.is_nil(rest).await?;
                return Ok(ends.then_some(bound));
            }
            _ => {}
        }
        let (head, patterns) = match block.form(pattern) {
            Form::Application {
                function,
                arguments,
            } => (function, Some(arguments)),
            _ => (pattern, None),
        };
        let Form::Mention(target, site) = block.form(head) else {
            return Ok(None);
        };
        let (member, _) = self.global(source, rule.instance, target, site);
        let count = patterns.map_or(0, Terms::len);
        let Some(arguments) = self.applied_as(member, count, value).await? else {
            return Ok(None);
        };
        let mut bound = bound;
        for index in 0..count.min(arguments.len()) {
            let Some(patterns) = patterns else {
                break;
            };
            let Some(met) = self
                .matches(rule, patterns.get(index), arguments[index], bound)
                .await?
            else {
                return Ok(None);
            };
            bound = met;
        }
        Ok(Some(bound))
    }

    /// The arguments of `value` where it reads as `member` applied to
    /// `count` arguments, read one step at a time until it is; none where
    /// it does not.
    #[waits]
    fn applied_as(
        self,
        member: Global,
        count: usize,
        value: Value,
    ) -> Result<Option<&'w [Value]>, Wrong> {
        let store = self.store();
        let mut value = value;
        loop {
            let read = self.holes_read(value).await?;
            if let Some((global, _, found)) = self.rigid_parts(read)
                && global == member
                && found.len() == count
            {
                return Ok(Some(self.freeze(&found)));
            }
            if let Node::Waits {
                head: Head::Global(global, _),
                spine,
            } = store.node(read)
                && global == member
            {
                let given = match store.eliminations(spine)[..] {
                    [] if count == 0 => Some(&[][..]),
                    [Elimination::Apply(given)] if store.list(given).len() == count => {
                        Some(store.list(given))
                    }
                    _ => None,
                };
                if given.is_some() {
                    return Ok(given);
                }
            }
            match self.open(read.value()).await? {
                Some(opened) => value = opened,
                None => return Ok(None),
            }
        }
    }

    /// The item and the rest of a list made with its `.Prepend`; none for
    /// any other value.
    #[waits]
    fn list_parts(self, list: Value) -> Result<Option<[Value; 2]>, Wrong> {
        let list = self.weak_head(list).await?;
        let Some((constructor, _, arguments)) =
            self.rigid_parts(list)
                .map(|(constructor, instance, arguments)| {
                    (constructor, instance, self.freeze(&arguments))
                })
        else {
            return Ok(None);
        };
        Ok(
            match (self.list_constructor(constructor).await?, arguments) {
                (Some(1), [_, head, tail]) => Some([*head, *tail]),
                _ => None,
            },
        )
    }

    #[waits]
    fn is_nil(self, list: Value) -> Result<bool, Wrong> {
        let list = self.weak_head(list).await?;
        let Some((constructor, _, _)) = self.rigid_parts(list) else {
            return Ok(false);
        };
        Ok(self.list_constructor(constructor).await? == Some(0))
    }

    /// The number of a constructor of the `List`.
    #[waits]
    fn list_constructor(self, constructor: Global) -> Result<Option<u32>, Wrong> {
        let block = self.world.source(constructor.source);
        let Some((Declaration::Constructor { former, number, .. }, _)) =
            self.declaration_whole(constructor).await?
        else {
            return Ok(None);
        };
        Ok((block.known(former) == Some(Known::List)).then_some(number))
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
        let (declaration, source) = self.world.declaration_at_once(lemma)?;
        let block = self.world.source(source);
        let type_ = declaration.type_();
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
        let (computes, _) = self.global(source, instance, computes, site);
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
        let (head, _) = self.global(source, instance, target, site);
        if !matches!(
            self.world.declaration_at_once(head),
            Some((
                Declaration::Definition { .. }
                    | Declaration::External { .. }
                    | Declaration::Declared { .. },
                _
            ))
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
/// The parameters of a rule met so far in a match, each with its value.
type Bound<'w> = FrozenArray<'w, (usize, Value)>;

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
    block: crate::sources::SourceTerms<'_>,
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
pub(crate) fn calls_through(block: crate::sources::SourceTerms<'_>, term: Term) -> Vec<u32> {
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

/// Whether `value` is a piece of a variable: the variable projected or
/// applied, once or more, and nothing else.
fn is_piece(store: &crate::values::Store, value: HolesThrough) -> bool {
    let Node::Waits {
        head: Head::Variable(_),
        spine,
    } = store.node(value)
    else {
        return false;
    };
    let eliminations = store.eliminations(spine);
    !eliminations.is_empty()
        && eliminations.iter().all(|elimination| {
            matches!(elimination, Elimination::Apply(_) | Elimination::Project(_))
        })
}
