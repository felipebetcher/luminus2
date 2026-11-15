//! The rules of computation a check may read, by the head of their left
//! side (`language/theory.md`, Rules of computation).
//!
//! A rule is read off the type of its lemma, a function to the known
//! `Computes(T, lhs, rhs)`, and is stored nowhere else: `Rule::read`
//! gives the two sides as terms of the lemma's block and the left side
//! in preorder, one key for each position. A position is a parameter of
//! the lemma, a member applied to positions, or a number as written: a
//! number is one position whatever it is, and is matched by a closed
//! number equal to it, so a rule on `f(1000000)` costs one key.
//!
//! `Rules` is the rules in force somewhere: a persistent map from a head
//! to a discrimination tree of the left sides on it (first-order term
//! indexing; Lean 4's `DiscrTree`, `Meta/DiscrTree/Main.lean`, keeps the
//! arity on each key and always tries the edge of a variable; Dedukti
//! compiles the same rules to a tree of switches, `kernel/dtree.mli`).
//! A member is named by the address of its block and its number, which
//! every check that reaches the block agrees on. Adding a rule gives
//! another `Rules`, so what one block is checked under does not change
//! when a later lemma is declared.
//!
//! The tree finds a candidate and the values of its parameters. It is
//! not what makes a reading sound: the rule that takes the candidate
//! compares the value with the left side at those values
//! (`computation.rs`).
//!
//! Time: reading a rule is O(its left side). Adding one copies one path
//! of the map, the path of its left side in the tree of its head, and
//! the list of the rules on each head it names. Finding the tree of a
//! head is O(log32 of the heads that have a rule). Space: a rule holds
//! its left side once; a version of the map shares all but the paths
//! copied.

use std::sync::Arc;

use luminus_structures::PersistentMap;
use luminus_terms::{Block, Declaration, Form, Known, Member, Read, Target, Term};

/// A member, as every check names it: the address of its block, which
/// the rule that names it keeps alive, and its number there.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Symbol {
    pub(crate) block: usize,
    pub(crate) member: Member,
}

impl Symbol {
    /// The address of the block of the member; zero for the block still
    /// being written.
    #[must_use]
    pub fn block(&self) -> usize {
        self.block
    }

    pub(crate) fn of(block: &Arc<Block>, member: Member) -> Self {
        Self {
            block: Arc::as_ptr(block) as usize,
            member,
        }
    }
}

/// One position of a left side.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Key {
    /// A parameter of the lemma, counted from the first.
    Parameter(u32),
    /// A member applied to that many positions, which follow it. `call`
    /// says the member is a definition or a declared member, which a
    /// value holds as a call that waits; any other is a constructor or a
    /// former.
    Applied {
        symbol: Symbol,
        arity: u32,
        call: bool,
    },
    /// A number as written: its sign and its magnitude are in the term
    /// of the position (`Rule::number`).
    Number,
}

/// A rule of computation, as its lemma states it.
pub struct Rule {
    pub(crate) lemma: Arc<Block>,
    pub(crate) member: Member,
    pub(crate) binders: u32,
    /// The two sides, terms of the lemma's block under its binders.
    pub(crate) lhs: Term,
    pub(crate) rhs: Term,
    /// The left side in preorder, and the term of each position.
    pub(crate) keys: Box<[Key]>,
    pub(crate) terms: Box<[Term]>,
}

/// The block and the member a mention of a block names.
pub(crate) fn named(block: &Arc<Block>, target: Target) -> (&Arc<Block>, Member) {
    match target {
        Target::Own(member) => (block, member),
        Target::Imported(import) => block.imported(import),
    }
}

/// The two sides a type states, where it is a function to the known
/// `Computes`, or `Computes` itself: how many binders, then the sides.
fn stated(block: &Arc<Block>, type_: Term) -> Option<(u32, Term, Term)> {
    let (binders, result) = match block.form(type_) {
        Form::FunctionType {
            binders, result, ..
        } => (binders.len() as u32, result),
        _ => (0, type_),
    };
    let Form::Application {
        function,
        arguments,
    } = block.form(result)
    else {
        return None;
    };
    let Form::Mention(target, _) = block.form(function) else {
        return None;
    };
    let (of, member) = named(block, target);
    if !matches!(of.known(member), Some(Known::Computes { .. })) || arguments.len() != 3 {
        return None;
    }
    Some((binders, arguments.get(1), arguments.get(2)))
}

impl Rule {
    /// Whether the type of a member states a rule, whatever its left
    /// side is. O(1).
    #[must_use]
    pub fn is_stated(block: &Arc<Block>, member: Member) -> bool {
        matches!(
            block.declaration(member),
            Some(Declaration::Definition { type_, .. }) if stated(block, type_).is_some()
        )
    }

    /// The block of the head of the left side a member's type states,
    /// whatever the member is: of a lemma that failed and kept its type,
    /// the head its rule would be on. O(1).
    #[must_use]
    pub fn head_stated(block: &Arc<Block>, member: Member) -> Option<usize> {
        let type_ = match block.declaration(member)? {
            Declaration::Declared { type_ }
            | Declaration::Definition { type_, .. }
            | Declaration::External { type_, .. } => type_,
            _ => return None,
        };
        let (_, lhs, _) = stated(block, type_)?;
        let target = match block.form(lhs) {
            Form::Mention(target, _) => target,
            Form::Application { function, .. } => match block.form(function) {
                Form::Mention(target, _) => target,
                _ => return None,
            },
            _ => return None,
        };
        let (of, _) = named(block, target);
        Some(Arc::as_ptr(of) as usize)
    }

    /// The rule a member of a frozen block states. None where its type
    /// is no function to `Computes`, or where the left side is no call
    /// of a definition or of a declared member on patterns that name
    /// every parameter. O(the left side).
    #[must_use]
    pub fn read(block: &Arc<Block>, member: Member) -> Option<Self> {
        let Some(Declaration::Definition { type_, .. }) = block.declaration(member) else {
            return None;
        };
        let (binders, lhs, rhs) = stated(block, type_)?;
        let (mut keys, mut terms) = (Vec::new(), Vec::new());
        let mut named_parameters = vec![false; binders as usize];
        let mut work = vec![lhs];
        while let Some(term) = work.pop() {
            terms.push(term);
            let (target, arguments) = match block.form(term) {
                Form::Variable(index) if index < binders => {
                    let parameter = binders - 1 - index;
                    named_parameters[parameter as usize] = true;
                    keys.push(Key::Parameter(parameter));
                    continue;
                }
                Form::Number { .. } => {
                    keys.push(Key::Number);
                    continue;
                }
                Form::Mention(target, _) => (target, None),
                Form::Application {
                    function,
                    arguments,
                } => match block.form(function) {
                    Form::Mention(target, _) => (target, Some(arguments)),
                    _ => return None,
                },
                _ => return None,
            };
            let (of, named_member) = named(block, target);
            let call = matches!(
                of.declaration(named_member),
                Some(Declaration::Definition { .. } | Declaration::External { .. })
            );
            let arity = arguments.map_or(0, |arguments| arguments.len());
            keys.push(Key::Applied {
                symbol: Symbol::of(of, named_member),
                arity: arity as u32,
                call,
            });
            if let Some(arguments) = arguments {
                // Preorder: the first argument is taken up next.
                work.extend((0..arity).rev().map(|position| arguments.get(position)));
            }
        }
        let head_is_a_call = matches!(
            keys.first(),
            Some(Key::Applied {
                call: true,
                arity: 1..,
                ..
            })
        );
        if !head_is_a_call || named_parameters.contains(&false) {
            return None;
        }
        Some(Self {
            lemma: Arc::clone(block),
            member,
            binders,
            lhs,
            rhs,
            keys: keys.into(),
            terms: terms.into(),
        })
    }

    /// The lemma: its block and its member there.
    #[must_use]
    pub fn lemma(&self) -> (&Arc<Block>, Member) {
        (&self.lemma, self.member)
    }

    /// The number written at a position: whether it is below zero, and
    /// its magnitude.
    pub(crate) fn number(&self, position: usize) -> Option<(bool, &[u32])> {
        match self.lemma.form(self.terms[position]) {
            Form::Number {
                negative,
                magnitude,
                ..
            } => Some((negative, magnitude)),
            _ => None,
        }
    }

    /// The constructors of the `Natural` a number written at a position
    /// is of, `.Zero` then `.Successor`: none for a number of another
    /// type, which no constructor writes.
    pub(crate) fn natural_constructors(&self, position: usize) -> Option<[Symbol; 2]> {
        let Form::Number { type_, .. } = self.lemma.form(self.terms[position]) else {
            return None;
        };
        let Form::Mention(target, _) = self.lemma.form(type_) else {
            return None;
        };
        let (of, former) = named(&self.lemma, target);
        if of.known(former) != Some(Known::Natural) {
            return None;
        }
        match of.constructors(former) {
            [zero, successor] => Some([Symbol::of(of, *zero), Symbol::of(of, *successor)]),
            _ => None,
        }
    }

    /// The head of the left side.
    #[must_use]
    pub fn head(&self) -> Symbol {
        match self.keys[0] {
            Key::Applied { symbol, .. } => symbol,
            Key::Parameter(_) | Key::Number => unreachable!("a left side is a call"),
        }
    }

    /// The position after the last one of the pattern that starts at a
    /// position. O(the pattern).
    pub(crate) fn end(&self, start: usize) -> usize {
        let (mut at, mut owed) = (start, 1usize);
        while owed > 0 {
            if let Key::Applied { arity, .. } = self.keys[at] {
                owed += arity as usize;
            }
            owed -= 1;
            at += 1;
        }
        at
    }

    /// The positions below the head that are calls.
    pub(crate) fn calls_inside(&self) -> impl Iterator<Item = (usize, Symbol)> + '_ {
        self.keys
            .iter()
            .enumerate()
            .skip(1)
            .filter_map(|(position, key)| match key {
                Key::Applied {
                    symbol, call: true, ..
                } => Some((position, *symbol)),
                _ => None,
            })
    }
}

/// A node of the tree of the left sides on one head: the positions read
/// so far are the path to it.
#[derive(Clone, Default)]
pub(crate) struct Node {
    /// Where the next position is a parameter.
    pub(crate) parameter: Option<Arc<Node>>,
    /// Where it is a member applied, by the member and its arity.
    pub(crate) applied: Vec<(Symbol, u32, Arc<Node>)>,
    /// Where it is a number as written, by its sign and its magnitude.
    pub(crate) numbers: Vec<(bool, Box<[u32]>, Arc<Node>)>,
    /// The rules whose left side ends here.
    pub(crate) rules: Vec<Arc<Rule>>,
}

impl Node {
    pub(crate) fn child(&self, symbol: Symbol, arity: u32) -> Option<&Arc<Node>> {
        self.applied
            .iter()
            .find(|(held, held_arity, _)| *held == symbol && *held_arity == arity)
            .map(|(_, _, node)| node)
    }

    pub(crate) fn number(&self, negative: bool, magnitude: &[u32]) -> Option<&Arc<Node>> {
        self.numbers
            .iter()
            .find(|(held, words, _)| *held == negative && **words == *magnitude)
            .map(|(_, _, node)| node)
    }

    /// The tree with one more left side, from the position `first` of
    /// its keys on: the nodes on the way of its keys are copied, the
    /// last holding the rule, and every other node is shared. A loop
    /// down the keys and one back up, so a long left side nests nothing.
    /// O(the keys, and the edges of each node on the way).
    fn with(node: Option<&Arc<Node>>, first: usize, rule: &Arc<Rule>) -> Arc<Node> {
        let copy_of =
            |node: Option<&Arc<Node>>| node.map_or_else(Node::default, |node| (**node).clone());
        let keys = &rule.keys[first..];
        let number = |position: usize| rule.number(first + position).expect("a number is written");
        let mut copies = Vec::with_capacity(keys.len());
        let mut at = copy_of(node);
        for (position, key) in keys.iter().enumerate() {
            let next = match key {
                Key::Parameter(_) => copy_of(at.parameter.as_ref()),
                Key::Applied { symbol, arity, .. } => copy_of(at.child(*symbol, *arity)),
                Key::Number => {
                    let (negative, magnitude) = number(position);
                    copy_of(at.number(negative, magnitude))
                }
            };
            copies.push(std::mem::replace(&mut at, next));
        }
        at.rules.push(Arc::clone(rule));
        let mut below = Arc::new(at);
        for ((position, key), mut copy) in keys.iter().enumerate().zip(copies).rev() {
            match key {
                Key::Number => {
                    let (negative, magnitude) = number(position);
                    let place = copy
                        .numbers
                        .iter()
                        .position(|(held, words, _)| *held == negative && **words == *magnitude);
                    match place {
                        Some(place) => copy.numbers[place].2 = below,
                        None => copy.numbers.push((negative, magnitude.into(), below)),
                    }
                }
                Key::Parameter(_) => copy.parameter = Some(below),
                Key::Applied { symbol, arity, .. } => {
                    let place = copy
                        .applied
                        .iter()
                        .position(|(held, held_arity, _)| held == symbol && held_arity == arity);
                    match place {
                        Some(place) => copy.applied[place].2 = below,
                        None => copy.applied.push((*symbol, *arity, below)),
                    }
                }
            }
            below = Arc::new(copy);
        }
        below
    }
}

impl Drop for Node {
    /// A node holds the nodes under it, so a tree as deep as a long
    /// left side is taken apart in a loop: the nodes this one was the
    /// last to hold, and those they were.
    fn drop(&mut self) {
        let held = |node: &mut Node| -> Vec<Arc<Node>> {
            let applied = std::mem::take(&mut node.applied);
            let applied = applied.into_iter().map(|(_, _, node)| node);
            let numbers = std::mem::take(&mut node.numbers);
            let numbers = numbers.into_iter().map(|(_, _, node)| node);
            let parameter = node.parameter.take().into_iter();
            parameter.chain(applied).chain(numbers).collect()
        };
        let mut last = held(self);
        while let Some(node) = last.pop() {
            if let Some(mut node) = Arc::into_inner(node) {
                last.extend(held(&mut node));
            }
        }
    }
}

/// What the rules in force hold of one member.
#[derive(Clone, Default)]
pub(crate) struct Head {
    /// The tree of the left sides whose head it is, their head aside.
    pub(crate) tree: Option<Arc<Node>>,
    /// The rules whose head it is.
    pub(crate) rules: Vec<Arc<Rule>>,
    /// The rules whose left side holds a call of it below the head.
    pub(crate) inside: Vec<Arc<Rule>>,
}

/// The rules of computation in force somewhere.
#[derive(Clone, Default)]
pub struct Rules {
    heads: PersistentMap<Symbol, Head>,
}

impl Rules {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.heads.is_empty()
    }

    pub(crate) fn head(&self, symbol: Symbol) -> Option<&Head> {
        self.heads.get(&symbol)
    }

    /// These rules and one more.
    #[must_use]
    pub fn with(&self, rule: Arc<Rule>) -> Self {
        let head = rule.head();
        let mut entry = self.heads.get(&head).cloned().unwrap_or_default();
        entry.tree = Some(Node::with(entry.tree.as_ref(), 1, &rule));
        entry.rules.push(Arc::clone(&rule));
        let mut heads = self.heads.with(head, entry);
        for (_, symbol) in rule.calls_inside() {
            let mut entry = heads.get(&symbol).cloned().unwrap_or_default();
            entry.inside.push(Arc::clone(&rule));
            heads = heads.with(symbol, entry);
        }
        Self { heads }
    }
}
