//! The rules of computation a check may read, by the head of their left
//! side (`language/theory.md`, Rules of computation).
//!
//! A rule is read off the type of its lemma, a function to the known
//! `Computes(T, lhs, rhs)`, and is stored nowhere else: `Rule::read`
//! gives the two sides as terms of the lemma's block and the left side
//! in preorder, one key for each position. A position is a parameter of
//! the lemma, a member applied to positions, a number as written, or a
//! call of a definition that names no parameter, as `u8` in `take(T =
//! u8, ..)`, which any value takes, as at a parameter, since the value
//! there may hold the definition opened: a number is one position
//! whatever it is, and is matched by a closed number equal to it, so a
//! rule on `f(1000000)` costs one key. A list
//! written there is `.Prepend` of each item and then `.Nil`, as a list
//! value is read (`computation.rs`, `symbol_of`). A binder the left side
//! does not name is a condition: a rule with one is put in a tree of its
//! own on its head, which conversion never reads and the decided
//! procedures do (`Check::conditional_matches`).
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
//! What a check reads is `InForce`, data its driver gives before a rule
//! runs and does not change while one does: the rules on a head of the
//! file of the block in work, and the rules of the module of each block
//! of another file, by the address of the block, a persistent map the
//! program keeps as it adds a module. A rule is stated in the file of
//! its head, so the rules of the file are every rule on such a head and
//! none on another, and a head is read in the map of its block or else
//! in the rules of the file: a block of another module that states no
//! rule, and a block of a shape, which belongs to no module and on whose
//! heads no file states a rule, read none either way.
//!
//! Time: reading a rule is O(its left side). Adding one copies one path
//! of the map, the path of its left side in the tree of its head, and
//! the list of the rules on each head it names. Finding the tree of a
//! head is O(log32 of the heads that have a rule). Space: a rule holds
//! its left side once; a version of the map shares all but the paths
//! copied.

use std::sync::Arc;

use luminus_structures::PersistentMap;
use luminus_terms::{Among, Block, Declaration, Form, Known, Member, Read, Target, Term};
use luminus_values::enumerations::{ListForm, NaturalForm};

/// A member, as every check names it: the address of its block, which
/// the rule that names it keeps alive, and its number there.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Symbol {
    pub block: usize,
    pub member: Member,
}

impl Symbol {
    /// The address of the block of the member; zero for the block in
    /// work, which no rule names: a block reads only rules of lemmas of
    /// blocks before it, and those mention no member of it.
    #[must_use]
    pub fn block(&self) -> usize {
        self.block
    }

    /// Its number in its block.
    #[must_use]
    pub fn member(&self) -> Member {
        self.member
    }

    pub fn of(block: &Arc<Block>, member: Member) -> Self {
        Self {
            block: Arc::as_ptr(block) as usize,
            member,
        }
    }

    /// A member of the block in work.
    pub fn in_work(member: Member) -> Self {
        Self { block: 0, member }
    }
}

/// The rules of computation by the address of the block of their head:
/// for each block of a module that states a rule, the rules of the
/// module.
pub type RulesByBlock = PersistentMap<usize, Rules>;

/// What is in force for the block in work, which a check is made with
/// and reads from its first rule: the rules of computation, and the
/// members the library answers rows with (`stated.rs`). It is part of
/// every question the check asks, so no check stands without it.
#[derive(Clone, Copy, Default)]
pub struct InForceForBlock<'s> {
    pub rules: InForce<'s>,
    pub rows: crate::stated::RowsInForce<'s>,
}

/// The rules of computation in force for the block in work, which a
/// check is made with (`InForceForBlock`): the rules of its
/// file, and those of the module of each block of another file. Neither
/// is copied: each is a version of a persistent map, held where the
/// driver keeps it. None of them is in force where both are empty.
#[derive(Clone, Copy, Default)]
pub struct InForce<'s> {
    own: Option<&'s Rules>,
    beyond: Option<&'s RulesByBlock>,
}

impl<'s> InForce<'s> {
    /// The rules on a head of the file of the block in work, and those
    /// of the module of each block of another file, where the block in
    /// work may read one.
    #[must_use]
    pub fn new(own: &'s Rules, beyond: Option<&'s RulesByBlock>) -> Self {
        Self {
            own: (!own.is_empty()).then_some(own),
            beyond: beyond.filter(|beyond| !beyond.is_empty()),
        }
    }

    /// Whether any rule may be in force: where none is, no stuck call is
    /// looked at. O(1).
    #[must_use]
    pub fn any(self) -> bool {
        self.own.is_some() || self.beyond.is_some()
    }

    /// The rules that hold those on a head: of the module of its block,
    /// or of the file. O(log32 of the blocks with rules).
    pub fn on(self, head: Symbol) -> Option<&'s Rules> {
        self.beyond
            .and_then(|beyond| beyond.get(&head.block))
            .or(self.own)
    }
}

/// Whether a term of a left side names a parameter of the lemma, or is
/// of a form a left side does not read, which is taken to. O(the term),
/// with a stack of its own.
fn names_parameter(block: &Arc<Block>, term: Term, binders: u32) -> bool {
    let mut work = vec![term];
    while let Some(term) = work.pop() {
        match block.form(term) {
            Form::Variable(index) if matches!(index.among(binders), Among::Binder(_)) => {
                return true;
            }
            Form::Mention(..) | Form::Number { .. } => {}
            Form::Application {
                function,
                arguments,
            } => {
                work.push(function.term());
                work.extend(arguments.iter());
            }
            Form::List { type_, items } => {
                work.push(type_);
                work.extend(items.iter());
            }
            Form::Variable(_)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Sequence { .. }
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Offset { .. }
            | Form::Unknown { .. } => return true,
        }
    }
    false
}

/// One position of a left side.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Key {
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
    /// A call of a definition that reads no parameter of the lemma, as
    /// `u8` in `take(T = u8, ..)`: the value there may be the definition
    /// opened, which no symbol tells, so the tree takes any value there,
    /// as at a parameter, and binds nothing; the comparison of the call
    /// with the left side, which every reader of a rule makes, decides.
    Any,
}

/// The term a position of a left side is read from: a term of the
/// lemma, or the items of a list written there from one of them on,
/// which are `.Prepend` of that item and the rest, or `.Nil` past the
/// last.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Written {
    Term(Term),
    List { list: Term, from: u32 },
}

/// A rule of computation, as its lemma states it.
pub struct Rule {
    pub lemma: Arc<Block>,
    pub member: Member,
    pub binders: u32,
    /// The two sides, terms of the lemma's block under its binders: of
    /// a rule of a goal (`Gives`), the goal and no right side.
    pub lhs: Term,
    pub rhs: Option<Term>,
    /// The left side in preorder, and what each position is read from.
    pub keys: Box<[Key]>,
    pub terms: Box<[Written]>,
    /// The binders the left side does not name, in order: its
    /// conditions. A rule with one is read by the decided procedures
    /// alone, never by conversion.
    pub conditions: Box<[u32]>,
}

/// The block and the member a mention of a block names.
pub fn named(block: &Arc<Block>, target: Target) -> (&Arc<Block>, Member) {
    match target {
        Target::Own(member) => (block, member),
        Target::Imported(import) => block.imported(import),
    }
}

/// `.Nil` and `.Prepend` of the `List` a list term is of, its type
/// written `List(T)`.
pub fn list_constructors(block: &Arc<Block>, type_: Term) -> Option<[Symbol; 2]> {
    let Form::Application { function, .. } = block.form(type_) else {
        return None;
    };
    let Form::Mention(target, _) = block.form(function.term()) else {
        return None;
    };
    let (of, former) = named(block, target);
    if of.known(former) != Some(Known::List) {
        return None;
    }
    let constructors = of.constructors(former);
    if constructors.len() != ListForm::NAMES.len() {
        return None;
    }
    let nil = *ListForm::Nil.number().item(constructors)?;
    let prepend = *ListForm::Prepend.number().item(constructors)?;
    Some([Symbol::of(of, nil), Symbol::of(of, prepend)])
}

/// What a type states, where it is a function to the known `Computes`
/// or `Gives`, or one of them itself: how many binders, the left side,
/// and the right side of an equation, none for a rule of a goal.
fn stated(block: &Arc<Block>, type_: Term) -> Option<(u32, Term, Option<Term>)> {
    let (binders, result) = match block.form(type_) {
        Form::FunctionType {
            binders, result, ..
        } => (binders.len() as u32, result),
        Form::Variable(_)
        | Form::Mention(..)
        | Form::Sort(..)
        | Form::Function { .. }
        | Form::Application { .. }
        | Form::Sequence { .. }
        | Form::TupleType { .. }
        | Form::Tuple { .. }
        | Form::Projection { .. }
        | Form::Primitive { .. }
        | Form::Cast { .. }
        | Form::Decided { .. }
        | Form::Ap { .. }
        | Form::Number { .. }
        | Form::Offset { .. }
        | Form::List { .. }
        | Form::Unknown { .. } => (0, type_),
    };
    let Form::Application {
        function,
        arguments,
    } = block.form(result)
    else {
        return None;
    };
    let Form::Mention(target, _) = block.form(function.term()) else {
        return None;
    };
    let (of, member) = named(block, target);
    match (of.known(member), arguments.len()) {
        (Some(Known::Computes { .. }), 3) => {
            Some((binders, arguments.get(1), Some(arguments.get(2))))
        }
        (Some(Known::Gives), 1) => Some((binders, arguments.get(0), None)),
        _ => None,
    }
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
            Declaration::StaticCell { .. }
            | Declaration::Former { .. }
            | Declaration::Constructor { .. } => return None,
        };
        let (_, lhs, _) = stated(block, type_)?;
        let target = match block.form(lhs) {
            Form::Mention(target, _) => target,
            Form::Application { function, .. } => match block.form(function.term()) {
                Form::Mention(target, _) => target,
                Form::Variable(_)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Projection { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                | Form::Unknown { .. } => return None,
            },
            Form::Variable(_)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Sequence { .. }
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => return None,
        };
        let (of, _) = named(block, target);
        Some(Arc::as_ptr(of) as usize)
    }

    /// The rule a member of a frozen block states. None where its type
    /// is no function to `Computes`, or where the left side is no call
    /// of a definition or of a declared member on patterns. A binder
    /// the left side does not name is a condition. O(the left side).
    #[must_use]
    pub fn read(block: &Arc<Block>, member: Member) -> Option<Self> {
        let Some(Declaration::Definition { type_, .. }) = block.declaration(member) else {
            return None;
        };
        let (binders, lhs, rhs) = stated(block, type_)?;
        let (mut keys, mut terms) = (Vec::new(), Vec::new());
        let mut named_parameters = vec![false; binders as usize];
        let mut work = vec![Written::Term(lhs)];
        while let Some(written) = work.pop() {
            terms.push(written);
            let term = match written {
                Written::Term(term) => term,
                Written::List { list, from } => {
                    let Form::List { type_, items } = block.form(list) else {
                        return None;
                    };
                    let [nil, prepend] = list_constructors(block, type_)?;
                    let element = match block.form(type_) {
                        Form::Application { arguments, .. } if arguments.len() == 1 => {
                            arguments.get(0)
                        }
                        Form::Variable(_)
                        | Form::Mention(..)
                        | Form::Sort(..)
                        | Form::FunctionType { .. }
                        | Form::Function { .. }
                        | Form::Application { .. }
                        | Form::Sequence { .. }
                        | Form::TupleType { .. }
                        | Form::Tuple { .. }
                        | Form::Projection { .. }
                        | Form::Primitive { .. }
                        | Form::Cast { .. }
                        | Form::Decided { .. }
                        | Form::Ap { .. }
                        | Form::Number { .. }
                        | Form::Offset { .. }
                        | Form::List { .. }
                        | Form::Unknown { .. } => return None,
                    };
                    match items.iter().nth(from as usize) {
                        None => {
                            keys.push(Key::Applied {
                                symbol: nil,
                                arity: 1,
                                call: false,
                            });
                            work.push(Written::Term(element));
                        }
                        Some(item) => {
                            keys.push(Key::Applied {
                                symbol: prepend,
                                arity: 3,
                                call: false,
                            });
                            // Preorder: the parameter, the item, the rest.
                            work.push(Written::List {
                                list,
                                from: from + 1,
                            });
                            work.push(Written::Term(item));
                            work.push(Written::Term(element));
                        }
                    }
                    continue;
                }
            };
            let (target, arguments) = match block.form(term) {
                Form::Variable(index) if let Among::Binder(parameter) = index.among(binders) => {
                    named_parameters[parameter as usize] = true;
                    keys.push(Key::Parameter(parameter));
                    continue;
                }
                Form::Number { .. } => {
                    keys.push(Key::Number);
                    continue;
                }
                Form::List { .. } => {
                    terms.pop();
                    work.push(Written::List {
                        list: term,
                        from: 0,
                    });
                    continue;
                }
                Form::Mention(target, _) => (target, None),
                Form::Application {
                    function,
                    arguments,
                } => match block.form(function.term()) {
                    Form::Mention(target, _) => (target, Some(arguments)),
                    Form::Variable(_)
                    | Form::Sort(..)
                    | Form::FunctionType { .. }
                    | Form::Function { .. }
                    | Form::Application { .. }
                    | Form::Sequence { .. }
                    | Form::TupleType { .. }
                    | Form::Tuple { .. }
                    | Form::Projection { .. }
                    | Form::Primitive { .. }
                    | Form::Cast { .. }
                    | Form::Decided { .. }
                    | Form::Ap { .. }
                    | Form::Number { .. }
                    | Form::Offset { .. }
                    | Form::List { .. }
                    | Form::Unknown { .. } => return None,
                },
                Form::Variable(_)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Sequence { .. }
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Projection { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Offset { .. }
                | Form::Unknown { .. } => return None,
            };
            let (of, named_member) = named(block, target);
            let call = matches!(
                of.declaration(named_member),
                Some(Declaration::Definition { .. } | Declaration::External { .. })
            );
            // A definition below the head that names no parameter.
            if !keys.is_empty()
                && matches!(
                    of.declaration(named_member),
                    Some(Declaration::Definition { .. })
                )
                && !names_parameter(block, term, binders)
            {
                keys.push(Key::Any);
                continue;
            }
            let arity = arguments.map_or(0, |arguments| arguments.len());
            keys.push(Key::Applied {
                symbol: Symbol::of(of, named_member),
                arity: arity as u32,
                call,
            });
            if let Some(arguments) = arguments {
                // Preorder: the first argument is taken up next.
                work.extend(
                    (0..arity)
                        .rev()
                        .map(|position| Written::Term(arguments.get(position))),
                );
            }
        }
        // The left side of an equation is a call; a goal may be a
        // former applied too.
        let head_is_applied = match keys.first() {
            Some(Key::Applied { call, arity, .. }) => *arity > 0 && (*call || rhs.is_none()),
            _ => false,
        };
        if !head_is_applied {
            return None;
        }
        let conditions = (0..binders)
            .filter(|parameter| !named_parameters[*parameter as usize])
            .collect();
        Some(Self {
            lemma: Arc::clone(block),
            member,
            binders,
            lhs,
            rhs,
            keys: keys.into(),
            terms: terms.into(),
            conditions,
        })
    }

    /// Whether conversion reads the rule: an equation with no
    /// condition. Any other is read by the decided procedures alone.
    #[must_use]
    pub fn read_by_conversion(&self) -> bool {
        self.conditions.is_empty() && self.rhs.is_some()
    }

    /// Whether the rule is of a goal (`Gives`), which proves a goal that
    /// matches its left side, where a rule of computation reads a call.
    #[must_use]
    pub fn of_a_goal(&self) -> bool {
        self.rhs.is_none()
    }

    /// Whether the goal of a rule of a goal is a judgment the rules
    /// read off a type by its walk, which an instance states and no
    /// rule (`language/theory.md`, Rules of a goal).
    #[must_use]
    pub fn of_a_judgment(&self) -> bool {
        let target = match self.lemma.form(self.lhs) {
            Form::Application { function, .. } => match self.lemma.form(function.term()) {
                Form::Mention(target, _) => target,
                Form::Variable(_)
                | Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::Function { .. }
                | Form::Application { .. }
                | Form::Sequence { .. }
                | Form::TupleType { .. }
                | Form::Tuple { .. }
                | Form::Projection { .. }
                | Form::Primitive { .. }
                | Form::Cast { .. }
                | Form::Decided { .. }
                | Form::Ap { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                | Form::Unknown { .. } => return false,
            },
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Sequence { .. }
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => return false,
        };
        let (of, member) = named(&self.lemma, target);
        self.of_a_goal()
            && of
                .known(member)
                .and_then(luminus_terms::Judgment::of)
                .is_some()
    }

    /// The right side, of an equation.
    pub fn right(&self) -> Result<Term, crate::run::Wrong> {
        self.rhs.ok_or(crate::run::Wrong::malformed())
    }

    /// The lemma: its block and its member there.
    #[must_use]
    pub fn lemma(&self) -> (&Arc<Block>, Member) {
        (&self.lemma, self.member)
    }

    /// The number written at a position: whether it is below zero, and
    /// its magnitude.
    pub fn number(&self, position: usize) -> Option<(bool, &[u32])> {
        let Written::Term(term) = self.terms[position] else {
            return None;
        };
        match self.lemma.form(term) {
            Form::Number {
                negative,
                magnitude,
                ..
            } => Some((negative, magnitude)),
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Application { .. }
            | Form::Sequence { .. }
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => None,
        }
    }

    /// The constructors of the `Natural` a number written at a position
    /// is of, `.Zero` then `.Successor`: none for a number of another
    /// type, which no constructor writes.
    pub fn natural_constructors(&self, position: usize) -> Option<[Symbol; 2]> {
        let Written::Term(term) = self.terms[position] else {
            return None;
        };
        let Form::Number { type_, .. } = self.lemma.form(term) else {
            return None;
        };
        let Form::Mention(target, _) = self.lemma.form(type_) else {
            return None;
        };
        let (of, former) = named(&self.lemma, target);
        if of.known(former) != Some(Known::Natural) {
            return None;
        }
        let constructors = of.constructors(former);
        if constructors.len() != NaturalForm::NAMES.len() {
            return None;
        }
        let zero = *NaturalForm::Zero.number().item(constructors)?;
        let successor = *NaturalForm::Successor.number().item(constructors)?;
        Some([Symbol::of(of, zero), Symbol::of(of, successor)])
    }

    /// The head of the left side.
    #[must_use]
    pub fn head(&self) -> Symbol {
        match self.keys[0] {
            Key::Applied { symbol, .. } => symbol,
            Key::Parameter(_) | Key::Number | Key::Any => unreachable!("a left side is a call"),
        }
    }

    /// The positions the tree takes on its edge of a parameter, in order,
    /// each the parameter it binds, or none at a position any value
    /// takes (`Key::Any`): the values a walk of the tree met there, in
    /// order, are those of these.
    pub fn parameter_edges(&self) -> impl Iterator<Item = Option<u32>> + '_ {
        self.keys.iter().filter_map(|key| match key {
            Key::Parameter(parameter) => Some(Some(*parameter)),
            Key::Any => Some(None),
            Key::Applied { .. } | Key::Number => None,
        })
    }

    /// The position after the last one of the pattern that starts at a
    /// position. O(the pattern).
    pub fn end(&self, start: usize) -> usize {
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
    pub fn calls_inside(&self) -> impl Iterator<Item = (usize, Symbol)> + '_ {
        self.keys
            .iter()
            .enumerate()
            .skip(1)
            .filter_map(|(position, key)| match key {
                Key::Applied {
                    symbol, call: true, ..
                } => Some((position, *symbol)),
                Key::Parameter(_) | Key::Applied { .. } | Key::Number | Key::Any => None,
            })
    }
}

/// A node of the tree of the left sides on one head: the positions read
/// so far are the path to it.
#[derive(Clone, Default)]
pub struct Node {
    /// Where the next position is a parameter.
    pub parameter: Option<Arc<Node>>,
    /// Where it is a member applied, by the member and its arity.
    pub applied: Vec<(Symbol, u32, Arc<Node>)>,
    /// Where it is a number as written, by its sign and its magnitude.
    pub numbers: Vec<(bool, Box<[u32]>, Arc<Node>)>,
    /// The rules whose left side ends here.
    pub rules: Vec<Arc<Rule>>,
}

impl Node {
    pub fn child(&self, symbol: Symbol, arity: u32) -> Option<&Arc<Node>> {
        self.applied
            .iter()
            .find(|(held, held_arity, _)| *held == symbol && *held_arity == arity)
            .map(|(_, _, node)| node)
    }

    pub fn number(&self, negative: bool, magnitude: &[u32]) -> Option<&Arc<Node>> {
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
                Key::Parameter(_) | Key::Any => copy_of(at.parameter.as_ref()),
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
                Key::Parameter(_) | Key::Any => copy.parameter = Some(below),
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
pub struct Head {
    /// The tree of the left sides whose head it is, their head aside.
    pub tree: Option<Arc<Node>>,
    /// The rules whose head it is.
    pub rules: Vec<Arc<Rule>>,
    /// The rules whose left side holds a call of it below the head.
    pub inside: Vec<Arc<Rule>>,
    /// The tree of the left sides of the rules with a condition whose
    /// head it is, which only the decided procedures read.
    pub conditional: Option<Arc<Node>>,
    /// The rules with a condition whose head it is.
    pub conditional_rules: Vec<Arc<Rule>>,
}

/// How two calls of one member are compared in the order a rule ends
/// by (`rule_stands.rs`): by the multiset of their arguments, or
/// lexicographically.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Status {
    Multiset,
    Lexicographic,
}

/// The statuses of some members of one file under which a rule ends.
pub type Assignment = Box<[(Symbol, Status)]>;

/// The rules of computation in force somewhere.
#[derive(Clone, Default)]
pub struct Rules {
    heads: PersistentMap<Symbol, Head>,
    /// For each rule of the file whose order compared two calls of a
    /// member of the file, the statuses under which it ends, any of
    /// them: the statuses of the file are some choice that meets one of
    /// each. A member none of them names is `Multiset`.
    orders: PersistentMap<u32, Arc<[Assignment]>>,
    /// How many `orders` there are.
    ordered: u32,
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

    pub fn head(&self, symbol: Symbol) -> Option<&Head> {
        self.heads.get(&symbol)
    }

    /// The statuses under which each rule ends that compared two calls
    /// of a member of the file, in the order the rules were added.
    pub fn orders(&self) -> impl Iterator<Item = &Arc<[Assignment]>> + '_ {
        (0..self.ordered).filter_map(|at| self.orders.get(&at))
    }

    /// These rules and one more. A rule with a condition goes in the
    /// tree of its head that only the decided procedures read, and is in
    /// no critical pair.
    #[must_use]
    pub fn with(&self, rule: Arc<Rule>) -> Self {
        let head = rule.head();
        let mut entry = self.heads.get(&head).cloned().unwrap_or_default();
        if !rule.read_by_conversion() {
            entry.conditional = Some(Node::with(entry.conditional.as_ref(), 1, &rule));
            entry.conditional_rules.push(Arc::clone(&rule));
            return Self {
                heads: self.heads.with(head, entry),
                ..self.clone()
            };
        }
        entry.tree = Some(Node::with(entry.tree.as_ref(), 1, &rule));
        entry.rules.push(Arc::clone(&rule));
        let mut heads = self.heads.with(head, entry);
        for (_, symbol) in rule.calls_inside() {
            let mut entry = heads.get(&symbol).cloned().unwrap_or_default();
            entry.inside.push(Arc::clone(&rule));
            heads = heads.with(symbol, entry);
        }
        Self {
            heads,
            ..self.clone()
        }
    }

    /// These rules and the statuses under which one more ends, where it
    /// compared two calls of a member of the file.
    #[must_use]
    pub fn ordered(&self, order: Arc<[Assignment]>) -> Self {
        Self {
            orders: self.orders.with(self.ordered, order),
            ordered: self.ordered + 1,
            heads: self.heads.clone(),
        }
    }

    /// A choice of the statuses of the file that meets one assignment of
    /// each rule, `Multiset` before `Lexicographic` for each member in
    /// the order the rules name them, and that meets `more` too where it
    /// is given. None where there is none, or where the search takes
    /// more than `bound` steps. A search with backtracking over the rules
    /// (as a SAT solver's), each a few members: O(the steps).
    #[must_use]
    pub fn statuses(
        &self,
        more: Option<&[Assignment]>,
        bound: usize,
    ) -> Option<Vec<(Symbol, Status)>> {
        let mut orders: Vec<&[Assignment]> = self.orders().map(|order| &order[..]).collect();
        orders.extend(more);
        // The choice, each with the assignment of its rule it came from;
        // `tried[k]` is the next assignment of rule `k` to try.
        let mut chosen: Vec<(Symbol, Status)> = Vec::new();
        let mut marks: Vec<usize> = Vec::new();
        let mut tried = vec![0usize; orders.len()];
        let mut steps = 0usize;
        let mut at = 0usize;
        while at < orders.len() {
            steps += 1;
            if steps > bound {
                return None;
            }
            let fits = |assignment: &Assignment| {
                assignment.iter().all(|(symbol, status)| {
                    chosen
                        .iter()
                        .all(|(held, its)| held != symbol || its == status)
                })
            };
            let next = (tried[at]..orders[at].len()).find(|index| fits(&orders[at][*index]));
            match next {
                Some(index) => {
                    tried[at] = index + 1;
                    marks.push(chosen.len());
                    for (symbol, status) in orders[at][index].iter() {
                        if !chosen.iter().any(|(held, _)| held == symbol) {
                            chosen.push((*symbol, *status));
                        }
                    }
                    at += 1;
                }
                None => {
                    tried[at] = 0;
                    let mark = marks.pop()?;
                    chosen.truncate(mark);
                    at -= 1;
                }
            }
        }
        Some(chosen)
    }
}
