//! What keeps conversion a decision once a lemma is read as a rule of
//! computation (`language/theory.md`, Rules of computation): LUS2051.
//!
//! Whoever proposes a block asks `rule_stands` of each lemma that states
//! a rule, with the rules in force where the lemma is declared. The
//! kernel never runs it: no answer of the kernel rests on a rule ending
//! or on two rules agreeing, since every reading is an equation its
//! lemma proves (`computation.rs`), and a set of rules that does not end
//! reaches the bound of a check, which refuses. What is asked needs the
//! order of the definitions of the program and every rule in scope,
//! which a block does not hold.
//!
//! **It ends.** The right side is below the left side in the recursive
//! path order with status (Dershowitz, "Orderings for term-rewriting
//! systems", 1982; Kamin and Lévy, 1980, for the lexicographic status),
//! where a definition is above every one whose body is written before its
//! own, and a constructor, a former and a sort are below every
//! definition. Both sides are read as first-order terms: a parameter, a
//! member applied, a list as its constructors, or a number as written,
//! which is above a lesser number of its sign and above nothing else. A
//! right side that holds a function, a `match`, a binder or a parameter
//! applied is not shown to end. O(the pairs of positions of the two
//! sides), each pair asked once.
//!
//! **The status of a member.** Two calls of one member are compared by
//! the multiset of their arguments or lexicographically, in the order of
//! `argument_order`. Multiset alone refuses `content_at(drop(n, c), i) ->
//! content_at(c, n + i)` and associativity; lexicographic alone refuses a
//! rule that permutes arguments with one smaller. A status chosen at each
//! comparison would be unsound (`f(a, b, b) >lex f(b, a, a) >mul f(a, b,
//! b)`), so a member has one in every rule, and the order with any such
//! choice is well founded. A member of another module has the status its
//! file chose (`Rules::statuses`), multiset where none of its rules
//! compared two of its calls. One of the file is open: each open one the
//! order compares is tried each way (`ends`), and the rule stands where
//! one of the ways it ends meets one way of each rule before it in the
//! file (`Rules::statuses`, a search with backtracking). So the rules
//! that stand do not depend on the order the lemmas are written in, but
//! for which of two that cannot stand together is refused. As AProVE and
//! CiME search a status for each symbol, here over the rules of one file:
//! O(2^k) readings of the order for the k open members a rule compares.
//!
//! **A rule with a condition** is read by the decided procedures alone,
//! as an equation (`luminus_elaborator`, `conditional.rs`): of it only
//! that each condition is a proposition is asked. A rule of a goal
//! (`Gives`) is read by the driver of goals alone, never by conversion:
//! of it, that each condition is erased, a proposition or of class
//! `ghost`, and that its goal is no judgment an instance states
//! (`OfJudgment`).
//!
//! **Its critical pairs join** (Knuth and Bendix, 1970; with the order
//! above, Newman's lemma gives confluence). A left side is unified with
//! each position of a left side that is a call on a head they share: the
//! new rule against the rules on its head and on the heads of the calls
//! it holds, itself included, and against the rules that hold a call of
//! its head. Where the two unify, the term they both read is read each
//! way and the two results are compared, every rule in force. Two left
//! sides that match no term together make no pair. Unification is of
//! first-order terms (Robinson, 1965), with a parameter defined in place
//! as a branch of a `match` defines a variable. A number of the
//! `Natural` meets `.Zero` where it is zero and `.Successor(p)` where it
//! is not, `p` then meeting the number one less: a position says how
//! many less than the number written there it stands for, so a number
//! is never written out as its constructors. O(the left sides on the
//! heads the rule names) to find the pairs, and one comparison for each.
//!
//! **It joins the definitions.** The same question against unfolding.
//! Each call of the left side is opened one step by its definition,
//! innermost first. Where that waits on a `match` on a parameter not
//! split yet, the parameter is split into the constructors that fit its
//! type, by the unification a `match` uses (`matching.rs`), and the
//! question is asked again at each. Where it waits on nothing of the
//! kind, what the left side computed to is compared with the right
//! side, every rule in force. A parameter is split once on a path, so
//! the paths are the leaves of the case trees of the definitions the
//! left side calls: one comparison for each.
//!
//! The comparison of a pair is conversion as it stands: a pair that
//! would join only by another order of reading is refused.

use std::sync::Arc;

use luminus_terms::{
    Block, Declaration, Form, Import, Member, Read, Stating, Target, Term, TermBuilder, Unknown,
};

use luminus_structures::{GrowingStack, deeper, natural};

use crate::rules::check::Check;
use crate::rules::rules_in_force::{
    Assignment, Key, Rule, Rules, Status, Symbol, Written, list_constructors, named,
};
use crate::rules::run::{Conversion, Limits, Refusal, Run, Wrong};
use crate::rules::value::{Environment, Instance, Local, Region, Value};
use crate::writer::builder::Writer;
use luminus_structures::Map;

/// Why a lemma that states a rule is no rule.
#[derive(Clone, Debug)]
pub enum RuleRefused {
    /// Its left side is no call of a definition on patterns that name
    /// every parameter.
    NoPattern,
    /// Its right side is not below its left side in the order.
    MayNotEnd,
    /// Its left side and that of this lemma read one term two ways that
    /// do not convert.
    Overlaps(Arc<Block>, Member),
    /// Its left side computes, by the definitions, to a value that does
    /// not convert with its right side.
    DoesNotJoin,
    /// A binder its left side does not name, which is a condition, and
    /// whose type is no proposition: its number among the binders.
    ConditionNoGoal(u32),
    /// Under the statuses the other rules of its file end by, it does
    /// not end.
    StatusesDisagree,
    /// It is a rule of a goal that is a judgment of a type, which an
    /// instance states.
    OfJudgment,
    /// The check passed this budget.
    Bound(crate::Budget),
}

/// A lemma that is a rule: the rule, and the statuses under which it
/// ends where its order compared two calls of a member of its file,
/// which the rules of the file keep (`Rules::ordered`).
pub struct Stood {
    pub rule: Arc<Rule>,
    pub order: Option<Arc<[Assignment]>>,
}

/// Where a definition stands in the order of the program: the place of
/// its module among the modules, as its height and its name, of its
/// block among the blocks of the module, then of its body in the block.
/// The order of modules is a fact of the modules, so a rule checked in
/// one run is ordered alike in every run that holds its module.
pub type Rank = ((u32, Arc<str>), u32, u32);

/// Checks that a lemma which states a rule of computation is one, with
/// the rules in force where it is declared, and gives the rule. `scope`
/// is the rules of the lemmas of its file that stand before it, and
/// `beyond` answers the rules on a head of another module, none for a
/// head of the file. `precedence` is asked the rank of each definition
/// and declared member the two sides name.
///
/// # Errors
///
/// Why it is none.
pub fn rule_stands<'a>(
    block: &Arc<Block>,
    member: Member,
    scope: &Rules,
    beyond: &'a dyn Fn(Symbol) -> Option<&'a Rules>,
    own: &dyn Fn(Symbol) -> bool,
    precedence: &dyn Fn(&Arc<Block>, Member) -> Rank,
    limits: Limits,
) -> Result<Stood, RuleRefused> {
    let rule = Arc::new(Rule::read(block, member).ok_or(RuleRefused::NoPattern)?);
    if rule.of_a_judgment() {
        return Err(RuleRefused::OfJudgment);
    }
    let with = scope.with(Arc::clone(&rule));
    let run = Proposal {
        writer: Writer::new(),
        imported: Vec::new(),
        mentions: Map::default(),
        rules: &with,
        beyond: &|head| beyond(head),
    };
    let mut check = Check::new(run, Region::new(), limits);
    // A rule with a condition is read by the decided procedures alone,
    // as an equation: nothing of conversion is asked of it.
    if !rule.read_by_conversion() {
        let opened = check.rule_opened(&rule);
        return match opened.and_then(|opened| check.conditions_are_goals(&rule, &opened)) {
            Ok(None) => Ok(Stood {
                rule: Arc::clone(&rule),
                order: None,
            }),
            Ok(Some(refused)) => Err(refused),
            Err(Refusal::Wrong(Wrong::Bound(budget))) => Err(RuleRefused::Bound(budget)),
            Err(_) => Err(RuleRefused::NoPattern),
        };
    }
    // The statuses of the members of other modules are those their own
    // files chose; of a member of the file, open.
    let bound = limits.steps as usize;
    let fixed = |symbol: Symbol| -> Option<Status> {
        if own(symbol) {
            return None;
        }
        let chosen = beyond(symbol).and_then(|rules| rules.statuses(None, bound));
        Some(
            chosen
                .and_then(|chosen| {
                    chosen
                        .iter()
                        .find(|(held, _)| *held == symbol)
                        .map(|(_, status)| *status)
                })
                .unwrap_or(Status::Multiset),
        )
    };
    let order = match ends(&rule, precedence, &fixed, limits) {
        Ok(satisfying) if satisfying.is_empty() => return Err(RuleRefused::MayNotEnd),
        Ok(satisfying) => satisfying,
        Err(Stopped::Stack) => return Err(RuleRefused::Bound(crate::Budget::Stack)),
        Err(Stopped::Open(_)) => unreachable!("`ends` answers every open status"),
    };
    // Where the order compared calls of a member of the file, the rules
    // of the file and this one end under one choice of statuses.
    let order = (order.iter().any(|assignment| !assignment.is_empty()))
        .then(|| Arc::<[Assignment]>::from(order));
    if let Some(order) = &order
        && scope.statuses(Some(order), bound).is_none()
    {
        return Err(RuleRefused::StatusesDisagree);
    }
    let candidate = with
        .head(rule.head())
        .and_then(|head| head.rules.last())
        .expect("the rule was added");
    let outcome = check
        .pairs_join(candidate, &with)
        .and_then(|refused| match refused {
            Some(refused) => Ok(Some(refused)),
            // EXPERIMENT: a declared lemma is assumed, as its `external` is.
            None if matches!(
                block.declaration(member),
                Some(Declaration::External { .. })
            ) =>
            {
                Ok(None)
            }
            None => check.definitions_join(candidate),
        });
    match outcome {
        Ok(None) => Ok(Stood {
            rule: Arc::clone(&rule),
            order,
        }),
        Ok(Some(refused)) => Err(refused),
        Err(Refusal::Wrong(Wrong::Bound(budget))) => Err(RuleRefused::Bound(budget)),
        Err(_) => Err(RuleRefused::DoesNotJoin),
    }
}

/// The run of the questions asked of a rule: a block of no member, which
/// mentions the lemma of each rule it reads. It keeps no level.
struct Proposal<'s> {
    writer: Writer,
    imported: Vec<(&'s Arc<Block>, Member)>,
    mentions: Map<Symbol, Term>,
    /// The rules of the file, the one asked about among them.
    rules: &'s Rules,
    /// The rules on a head of another module.
    beyond: &'s dyn Fn(Symbol) -> Option<&'s Rules>,
}

impl<'s> Run<'s> for Proposal<'s> {
    type Law = crate::Law;
    type Unknown = Unknown;
    type Place = ();
    type Root = TermBuilder;
    type Writing = Writer;

    fn root(&self) -> &TermBuilder {
        &self.writer.builder
    }

    fn writing(&mut self) -> &mut Writer {
        &mut self.writer
    }

    fn imported(&self, import: Import) -> (&'s Arc<Block>, Member) {
        self.imported[import.index()]
    }

    fn solution(&self, unknown: Unknown) -> Option<Term> {
        self.writer.builder.solution(unknown)
    }

    fn whole(&self, _member: Member) -> bool {
        true
    }

    fn rules(&self, head: Symbol) -> Option<&'s Rules> {
        (self.beyond)(head).or(Some(self.rules))
    }

    fn any_rules(&self) -> bool {
        true
    }

    fn stated(
        &mut self,
        stating: Stating,
        named: Option<(&'s Arc<Block>, Member)>,
    ) -> Option<Term> {
        let (Stating::Rule, Some((lemma, member))) = (stating, named) else {
            return None;
        };
        let key = Symbol::of(lemma, member);
        if let Some(mention) = self.mentions.get(&key) {
            return Some(*mention);
        }
        let target = self.writer.builder.import(lemma, member);
        if let Target::Imported(import) = target
            && import.index() == self.imported.len()
        {
            self.imported.push((lemma, member));
        }
        let mention = self.writer.builder.mention(target, None);
        self.mentions.insert(key, mention);
        Some(mention)
    }

    fn flexible(
        check: &mut Check<'s, Self>,
        _unknown: Unknown,
        _flexible: Value<Unknown>,
        _other: Value<Unknown>,
    ) -> Result<Conversion<Unknown>, Wrong> {
        Ok(check.different())
    }
}

/// A side of a rule as a first-order term, for the order. Its walks nest
/// as the terms do, each level through `deeper`, so a side as deep as
/// the stacks of the check may grow is read, and one deeper is refused
/// as the check's bound.
struct Shapes<'f> {
    /// Each node, its head and its children, these in the order the
    /// lexicographic status reads them (`argument_order`).
    nodes: Vec<(Symbolic, Vec<u32>)>,
    greater: Map<(u32, u32), bool>,
    equal: Map<(u32, u32), bool>,
    stack: GrowingStack,
    /// The status of a member another file chose; none for one of the
    /// file, whose status is in `assigned` or open.
    fixed: &'f dyn Fn(Symbol) -> Option<Status>,
    assigned: Vec<(Symbol, Status)>,
}

/// Why the walk stopped.
enum Stopped {
    /// The stacks of the walk may grow no more.
    Stack,
    /// It compared two calls of a member of the file whose status is
    /// open.
    Open(Symbol),
}

type Deep<T> = Result<T, Stopped>;

#[derive(Clone, PartialEq, Eq)]
enum Symbolic {
    /// A number as written: whether it is below zero, and its magnitude.
    Number(bool, Box<[u32]>),
    Parameter(u32),
    /// A member, with its rank where it is a definition or a declared
    /// member.
    Member(Symbol, Option<Rank>),
    Sort,
}

impl Shapes<'_> {
    /// One level deeper on the stacks of the walk.
    fn deeper<T>(&mut self, level: impl FnOnce(&mut Self) -> Deep<T>) -> Deep<T> {
        deeper(self, |shapes| &mut shapes.stack, level).unwrap_or(Err(Stopped::Stack))
    }

    /// The status two calls of a member are compared by.
    fn status(&self, symbol: Symbol) -> Deep<Status> {
        if let Some(status) = (self.fixed)(symbol) {
            return Ok(status);
        }
        self.assigned
            .iter()
            .find(|(held, _)| *held == symbol)
            .map(|(_, status)| *status)
            .ok_or(Stopped::Open(symbol))
    }

    /// A side as a node of the shapes; none where it is no first-order
    /// term.
    fn read(
        &mut self,
        block: &Arc<Block>,
        binders: u32,
        term: Term,
        precedence: &dyn Fn(&Arc<Block>, Member) -> Rank,
    ) -> Deep<Option<u32>> {
        let (target, arguments) = match block.form(term) {
            Form::Variable(index) if index < binders => {
                self.nodes
                    .push((Symbolic::Parameter(binders - 1 - index), Vec::new()));
                return Ok(Some(self.nodes.len() as u32 - 1));
            }
            Form::Sort(..) => {
                self.nodes.push((Symbolic::Sort, Vec::new()));
                return Ok(Some(self.nodes.len() as u32 - 1));
            }
            Form::Number {
                negative,
                magnitude,
                ..
            } => {
                let number = Symbolic::Number(negative, magnitude.into());
                self.nodes.push((number, Vec::new()));
                return Ok(Some(self.nodes.len() as u32 - 1));
            }
            // A list is its constructors, from the last item out, as
            // the same list written with them is.
            Form::List { type_, items } => {
                let (Some([nil, prepend]), Form::Application { arguments, .. }) =
                    (list_constructors(block, type_), block.form(type_))
                else {
                    return Ok(None);
                };
                let element = arguments.get(0);
                let Some(parameter) =
                    self.deeper(|shapes| shapes.read(block, binders, element, precedence))?
                else {
                    return Ok(None);
                };
                self.nodes
                    .push((Symbolic::Member(nil, None), vec![parameter]));
                let mut rest = self.nodes.len() as u32 - 1;
                let items: Vec<Term> = items.iter().collect();
                for item in items.into_iter().rev() {
                    let Some(item) =
                        self.deeper(|shapes| shapes.read(block, binders, item, precedence))?
                    else {
                        return Ok(None);
                    };
                    // In the order `argument_order` gives `.Prepend(T,
                    // head, tail)`: `T`, which the others' types read,
                    // last.
                    self.nodes
                        .push((Symbolic::Member(prepend, None), vec![item, rest, parameter]));
                    rest = self.nodes.len() as u32 - 1;
                }
                return Ok(Some(rest));
            }
            Form::Mention(target, _) => (target, None),
            Form::Application {
                function,
                arguments,
            } => match block.form(function) {
                Form::Mention(target, _) => (target, Some(arguments)),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let (of, member) = named(block, target);
        let rank = matches!(
            of.declaration(member),
            Some(Declaration::Definition { .. } | Declaration::External { .. })
        )
        .then(|| precedence(of, member));
        let mut children = Vec::new();
        if let Some(arguments) = arguments {
            for position in argument_order(of, member, arguments.len()) {
                let argument = arguments.get(position);
                let child =
                    self.deeper(|shapes| shapes.read(block, binders, argument, precedence))?;
                let Some(child) = child else {
                    return Ok(None);
                };
                children.push(child);
            }
        }
        self.nodes
            .push((Symbolic::Member(Symbol::of(of, member), rank), children));
        Ok(Some(self.nodes.len() as u32 - 1))
    }

    fn equal(&mut self, left: u32, right: u32) -> Deep<bool> {
        if left == right {
            return Ok(true);
        }
        if let Some(known) = self.equal.get(&(left, right)) {
            return Ok(*known);
        }
        let (one, other) = (&self.nodes[left as usize], &self.nodes[right as usize]);
        let mut answer = one.0 == other.0 && one.1.len() == other.1.len();
        let pairs: Vec<(u32, u32)> = one.1.iter().copied().zip(other.1.iter().copied()).collect();
        for (one, other) in pairs {
            if !answer {
                break;
            }
            answer = self.deeper(|shapes| shapes.equal(one, other))?;
        }
        self.equal.insert((left, right), answer);
        Ok(answer)
    }

    /// Whether the left term is above the right one in the order.
    fn greater(&mut self, left: u32, right: u32) -> Deep<bool> {
        if let Some(known) = self.greater.get(&(left, right)) {
            return Ok(*known);
        }
        let answer = self.deeper(|shapes| shapes.greater_asked(left, right))?;
        self.greater.insert((left, right), answer);
        Ok(answer)
    }

    fn greater_asked(&mut self, left: u32, right: u32) -> Deep<bool> {
        let (head, arguments) = self.nodes[left as usize].clone();
        let (symbol, rank) = match head {
            Symbolic::Member(symbol, rank) => (symbol, rank),
            // A number is above a lesser number of its sign.
            Symbolic::Number(negative, magnitude) => {
                return Ok(matches!(
                    &self.nodes[right as usize].0,
                    Symbolic::Number(other, lesser) if *other == negative
                        && natural::compare(&magnitude, lesser) == std::cmp::Ordering::Greater
                ));
            }
            // A parameter and a sort are above nothing.
            Symbolic::Parameter(_) | Symbolic::Sort => return Ok(false),
        };
        for argument in &arguments {
            if self.equal(*argument, right)? || self.greater(*argument, right)? {
                return Ok(true);
            }
        }
        let (other, theirs) = self.nodes[right as usize].clone();
        let (same, above) = match other {
            Symbolic::Parameter(_) => return Ok(false),
            Symbolic::Sort | Symbolic::Number(..) => (false, rank.is_some()),
            Symbolic::Member(other_symbol, other_rank) => (
                symbol == other_symbol,
                match (rank, other_rank) {
                    (Some(rank), Some(other_rank)) => rank > other_rank,
                    (Some(_), None) => true,
                    (None, _) => false,
                },
            ),
        };
        if above {
            for argument in &theirs {
                if !self.greater(left, *argument)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if !same {
            return Ok(false);
        }
        match self.status(symbol)? {
            Status::Multiset => self.multiset_greater(&arguments, &theirs),
            Status::Lexicographic => self.lexicographic_greater(left, &arguments, &theirs),
        }
    }

    /// The lexicographic extension: at the first pair of arguments that
    /// are not equal, the left one is above the right one, and the left
    /// term is above each right argument after it.
    fn lexicographic_greater(&mut self, left: u32, mine: &[u32], theirs: &[u32]) -> Deep<bool> {
        for (at, (one, other)) in mine.iter().zip(theirs).enumerate() {
            if self.equal(*one, *other)? {
                continue;
            }
            if !self.greater(*one, *other)? {
                return Ok(false);
            }
            for after in &theirs[at + 1..] {
                if !self.greater(left, *after)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        Ok(false)
    }

    /// The multiset extension: what is left of each side once the items
    /// they share are taken out, where something is left on the left and
    /// each item left on the right is below one of them.
    fn multiset_greater(&mut self, left: &[u32], right: &[u32]) -> Deep<bool> {
        let mut mine = left.to_vec();
        let mut theirs = Vec::new();
        for item in right {
            let mut place = None;
            for (at, other) in mine.iter().enumerate() {
                if self.equal(*other, *item)? {
                    place = Some(at);
                    break;
                }
            }
            match place {
                Some(place) => {
                    mine.remove(place);
                }
                None => theirs.push(*item),
            }
        }
        if mine.is_empty() {
            return Ok(false);
        }
        for item in theirs {
            let mut below = false;
            for big in &mine {
                if self.greater(*big, item)? {
                    below = true;
                    break;
                }
            }
            if !below {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// The statuses of the members of the file under which the right side
/// of a rule is below its left side in the order, each the statuses of
/// those it compared, `Multiset` first: none where there are none, and
/// one empty where it ends whatever they are. A status open where two
/// calls of a member are compared is tried each way, with the order
/// read again: O(2^k) readings for the k members of the file it
/// compares, a handful. `Stopped::Stack` where the stacks of the walk
/// may grow no more.
fn ends(
    rule: &Rule,
    precedence: &dyn Fn(&Arc<Block>, Member) -> Rank,
    fixed: &dyn Fn(Symbol) -> Option<Status>,
    limits: Limits,
) -> Deep<Vec<Assignment>> {
    let mut satisfying = Vec::new();
    let mut work: Vec<Vec<(Symbol, Status)>> = vec![Vec::new()];
    while let Some(assigned) = work.pop() {
        let mut shapes = Shapes {
            nodes: Vec::new(),
            greater: Map::default(),
            equal: Map::default(),
            stack: GrowingStack::new(limits.stack, limits.tuning.stacks),
            fixed,
            assigned,
        };
        let left = shapes.read(&rule.lemma, rule.binders, rule.lhs, precedence)?;
        // A rule of a goal has no right side and is in no order.
        let Some(right) = rule.rhs else {
            return Ok(Vec::new());
        };
        let right = shapes.read(&rule.lemma, rule.binders, right, precedence)?;
        let (Some(left), Some(right)) = (left, right) else {
            return Ok(Vec::new());
        };
        match shapes.greater(left, right) {
            Ok(true) => satisfying.push(shapes.assigned.into()),
            Ok(false) => {}
            Err(Stopped::Open(symbol)) => {
                // Multiset is taken up first.
                for status in [Status::Lexicographic, Status::Multiset] {
                    let mut more = shapes.assigned.clone();
                    more.push((symbol, status));
                    work.push(more);
                }
            }
            Err(Stopped::Stack) => return Err(Stopped::Stack),
        }
    }
    Ok(satisfying)
}

/// The order the lexicographic status reads the arguments of a member
/// in: its binders as written, but a binder the type of another binder
/// reads comes after those no type reads, since that other value fixes
/// it (`T` and `n` of `at_offset(T, n, at, from, count)` come after
/// `at`). As written for a member that is no function type of that many
/// binders. O(the binders' types).
fn argument_order(block: &Arc<Block>, member: Member, count: usize) -> Vec<usize> {
    let written: Vec<usize> = (0..count).collect();
    let Some(declaration) = block.declaration(member) else {
        return written;
    };
    let type_ = declaration.type_();
    let Form::FunctionType { binders, .. } = block.form(type_) else {
        return written;
    };
    if binders.len() != count {
        return written;
    }
    let mut read = vec![false; count];
    for later in 1..count {
        let type_ = binders.get(later).type_;
        // The binders before it, as the variables of its type.
        let mut work = vec![(type_, 0u32)];
        while let Some((term, inside)) = work.pop() {
            if block.free_range(term) <= inside {
                continue;
            }
            let form = block.form(term);
            if let Form::Variable(index) = form
                && let Some(out) = index.checked_sub(inside)
                && (out as usize) < later
            {
                read[later - 1 - out as usize] = true;
            }
            let mut part = |term: Term, more: u32| work.push((term, inside + more));
            form.parts(|branch| block.branch_form(branch), &mut part);
        }
    }
    let mut order: Vec<usize> = (0..count).filter(|at| !read[*at]).collect();
    order.extend((0..count).filter(|at| read[*at]));
    order
}

/// A position of the left side of one of the two rules of a pair: the
/// rule, the position, and how many less than the number written there
/// it stands for, zero at any other position.
type Position = (usize, usize, u32);

/// The number a position stands for, where a number is written there
/// and is not less than what is taken from it.
fn number_at(rules: [&Rule; 2], at: Position) -> Option<(bool, Vec<u32>)> {
    let (negative, magnitude) = rules[at.0].number(at.1)?;
    let magnitude = natural::difference(magnitude, &[at.2][..usize::from(at.2 > 0)])?;
    Some((negative, magnitude))
}

/// The most general unifier of two patterns, where they have one: what
/// each parameter it defines is, as a position. A parameter is named by
/// its side and its number.
fn unify(
    rules: [&Rule; 2],
    left: Position,
    right: Position,
) -> Option<Map<(usize, u32), Position>> {
    let mut defined: Map<(usize, u32), Position> = Map::default();
    let resolve = |defined: &Map<(usize, u32), Position>, mut at: Position| loop {
        match rules[at.0].keys[at.1] {
            Key::Parameter(parameter) => match defined.get(&(at.0, parameter)) {
                Some(next) => at = *next,
                None => return at,
            },
            Key::Applied { .. } | Key::Number => return at,
        }
    };
    let occurs = |defined: &Map<(usize, u32), Position>, parameter: (usize, u32), at: Position| {
        let mut work = vec![at];
        while let Some(at) = work.pop() {
            let at = resolve(defined, at);
            let rule = rules[at.0];
            for position in at.1..rule.end(at.1) {
                match rule.keys[position] {
                    Key::Parameter(inner) if (at.0, inner) == parameter => return true,
                    Key::Parameter(inner) => {
                        if let Some(next) = defined.get(&(at.0, inner)) {
                            work.push(*next);
                        }
                    }
                    Key::Applied { .. } | Key::Number => {}
                }
            }
        }
        false
    };
    let mut work = vec![(left, right)];
    while let Some((one, other)) = work.pop() {
        let (one, other) = (resolve(&defined, one), resolve(&defined, other));
        match (rules[one.0].keys[one.1], rules[other.0].keys[other.1]) {
            (Key::Parameter(left), Key::Parameter(right)) if (one.0, left) == (other.0, right) => {}
            (Key::Parameter(parameter), _) => {
                if occurs(&defined, (one.0, parameter), other) {
                    return None;
                }
                defined.insert((one.0, parameter), other);
            }
            (_, Key::Parameter(parameter)) => {
                if occurs(&defined, (other.0, parameter), one) {
                    return None;
                }
                defined.insert((other.0, parameter), one);
            }
            (
                Key::Applied { symbol, arity, .. },
                Key::Applied {
                    symbol: other_symbol,
                    arity: other_arity,
                    ..
                },
            ) => {
                if symbol != other_symbol || arity != other_arity {
                    return None;
                }
                let (mut left, mut right) = (one.1 + 1, other.1 + 1);
                for _ in 0..arity {
                    work.push(((one.0, left, 0), (other.0, right, 0)));
                    left = rules[one.0].end(left);
                    right = rules[other.0].end(right);
                }
            }
            (Key::Number, Key::Number) => {
                if number_at(rules, one)? != number_at(rules, other)? {
                    return None;
                }
            }
            (Key::Number, Key::Applied { symbol, arity, .. })
            | (Key::Applied { symbol, arity, .. }, Key::Number) => {
                let (number, applied) = match rules[one.0].keys[one.1] {
                    Key::Number => (one, other),
                    _ => (other, one),
                };
                // A number of the `Natural` is the constructor it
                // stands for; a number of any other type is none.
                let [zero, successor] = rules[number.0].natural_constructors(number.1)?;
                let (_, magnitude) = number_at(rules, number)?;
                match magnitude.is_empty() {
                    true if (symbol, arity) == (zero, 0) => {}
                    false if (symbol, arity) == (successor, 1) => work.push((
                        (number.0, number.1, number.2.checked_add(1)?),
                        (applied.0, applied.1 + 1, 0),
                    )),
                    _ => return None,
                }
            }
        }
    }
    Some(defined)
}

/// A rule read at new variables for its parameters.
struct Opened<U> {
    instance: Instance,
    environment: Environment,
    variables: Vec<Value<U>>,
}

/// What a left side comes to with its calls opened by their definitions.
enum Computed<U> {
    /// No call of it opens.
    Unchanged,
    /// It waits on a `match` on this parameter.
    Splits(Local<U>),
    Value(Value<U>),
}

type Asked<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

impl<'s, R: Run<'s>> Check<'s, R> {
    /// A rule at a new variable for each parameter of its lemma.
    fn rule_opened(&mut self, rule: &'s Arc<Rule>) -> Asked<'s, Opened<R::Unknown>, R> {
        let lemma = self.rule_lemma(rule)?.ok_or(Wrong::NoRule)?;
        let instance = lemma.reading();
        let mut variables = Vec::new();
        if rule.binders > 0 {
            let type_ = self.state.declared_type(&self.run, lemma)?;
            let mut telescope = self.telescope(type_)?;
            if telescope.count() != rule.binders {
                return Err(Wrong::NoRule.into());
            }
            for _ in 0..rule.binders {
                variables.push(self.bind(&mut telescope)?);
            }
        }
        let environment = self.frame_of(&variables);
        Ok(Opened {
            instance,
            environment,
            variables,
        })
    }

    /// The left side of a rule as a value, built position by position.
    /// `replaced` stands at one position in place of the pattern there.
    /// With `opening`, each call is opened one step by its definition
    /// once its arguments are built, and `split` says which parameters
    /// were split already.
    fn left_side(
        &mut self,
        rule: &'s Arc<Rule>,
        opened: &Opened<R::Unknown>,
        replaced: Option<(usize, Value<R::Unknown>)>,
        opening: Option<&[bool]>,
    ) -> Asked<'s, Computed<R::Unknown>, R> {
        let mut changed = false;
        let mut splits = None;
        let (value, _) = self.pattern_at(
            rule,
            opened,
            0,
            replaced,
            opening,
            &mut changed,
            &mut splits,
        )?;
        Ok(match (splits, opening.is_some() && !changed) {
            (Some(local), _) => Computed::Splits(local),
            (None, true) => Computed::Unchanged,
            (None, false) => Computed::Value(value),
        })
    }

    /// A constructor of the `List` a type term writes, by its number,
    /// as a value to apply.
    fn list_constructor(
        &mut self,
        instance: Instance,
        type_: Term,
        environment: Environment,
        number: usize,
    ) -> Asked<'s, Value<R::Unknown>, R> {
        let former = self
            .state
            .evaluate(&self.run, instance, type_, environment)?;
        let Value::Rigid(former) = former else {
            return Err(Wrong::Malformed.into());
        };
        let mention = self.state.region.rigids[former.0].mention;
        let constructor = self
            .state
            .constructor_mention(&self.run, mention, number)
            .ok_or(Wrong::Malformed)?;
        Ok(self.state.region.rigid(crate::rules::value::RigidNode {
            mention: constructor,
            arguments: None,
        }))
    }

    /// Whether the type of each condition of a rule is a proposition;
    /// the first that is not otherwise.
    fn conditions_are_goals(
        &mut self,
        rule: &'s Arc<Rule>,
        opened: &Opened<R::Unknown>,
    ) -> Asked<'s, Option<RuleRefused>, R> {
        for &condition in &rule.conditions {
            let Value::Local(local) = opened.variables[condition as usize] else {
                return Err(Wrong::Malformed.into());
            };
            let type_ = self.state.region.locals[local.0].type_;
            // The condition of an equation is a proposition; that of a
            // rule of a goal is a goal too, erased: a proposition or of
            // class `ghost`, as `Filled(v)`.
            let goal = self.is_proposition(type_)?
                || (rule.of_a_goal()
                    && self.class_of(type_)? == crate::rules::class::TypeClass::GHOST);
            if !goal {
                return Ok(Some(RuleRefused::ConditionNoGoal(condition)));
            }
        }
        Ok(None)
    }

    #[expect(clippy::too_many_arguments, reason = "the parts of one walk")]
    fn pattern_at(
        &mut self,
        rule: &'s Arc<Rule>,
        opened: &Opened<R::Unknown>,
        position: usize,
        replaced: Option<(usize, Value<R::Unknown>)>,
        opening: Option<&[bool]>,
        changed: &mut bool,
        splits: &mut Option<Local<R::Unknown>>,
    ) -> Asked<'s, (Value<R::Unknown>, usize), R> {
        if let Some((at, value)) = replaced
            && at == position
        {
            return Ok((value, rule.end(position)));
        }
        let (instance, environment) = (opened.instance, opened.environment);
        let mut value = match rule.terms[position] {
            Written::Term(term) => {
                let Key::Applied { .. } = rule.keys[position] else {
                    let value = self
                        .state
                        .evaluate(&self.run, instance, term, environment)?;
                    return Ok((value, position + 1));
                };
                let callee = match rule.lemma.form(term) {
                    Form::Application { function, .. } => function,
                    _ => term,
                };
                self.state
                    .evaluate(&self.run, instance, callee, environment)?
            }
            // A constructor of the list: `.Prepend` of the item and the
            // rest, or `.Nil`, read off the `List` the list is of.
            Written::List { list, from } => {
                let Form::List { type_, items } = rule.lemma.form(list) else {
                    return Err(Wrong::Malformed.into());
                };
                let number = usize::from(items.len() > from as usize);
                self.list_constructor(instance, type_, environment, number)?
            }
        };
        let Key::Applied { arity, call, .. } = rule.keys[position] else {
            return Err(Wrong::Malformed.into());
        };
        let mut next = position + 1;
        // Whether a call inside an argument was opened.
        let before = std::mem::replace(changed, false);
        if arity > 0 {
            let given = self.state.region.reserve(arity as usize);
            for argument in 0..arity {
                let (built, after) = self.nested(|check| {
                    check.pattern_at(rule, opened, next, replaced, opening, changed, splits)
                })?;
                self.state.region.give(given.start + argument, built);
                next = after;
            }
            value = self.state.applied(&self.run, value, given)?;
        }
        let inside = *changed;
        *changed |= before;
        if let (Some(split), true, Value::Neutral(neutral)) = (opening, call, value)
            && splits.is_none()
            && let Some(unfolded) = self.state.unfolded(&self.run, neutral)?
        {
            // What it waits on, where that is a `match` on a parameter:
            // it is split. Where it waits on anything else and a call in
            // an argument was opened, the call stays, at the arguments
            // opened: a call that does not compute, which a rule may read,
            // and which its opening would hide from the rule.
            let weak = self.weak_head(unfolded)?;
            if let Value::Neutral(waiting) = weak {
                let node = self.state.region.neutrals[waiting.0];
                if let crate::rules::value::Head::Local(local) = node.head
                    && !node.plain
                    && let Some(parameter) = opened
                        .variables
                        .iter()
                        .position(|variable| *variable == Value::Local(local))
                    && !split[parameter]
                {
                    *splits = Some(local);
                } else if inside {
                    return Ok((value, next));
                }
            }
            *changed = true;
            value = unfolded;
        }
        Ok((value, next))
    }

    /// Whether every critical pair of a rule with the rules in force
    /// joins; the lemma of a rule it does not join with otherwise.
    fn pairs_join(
        &mut self,
        candidate: &'s Arc<Rule>,
        rules: &'s Rules,
    ) -> Asked<'s, Option<RuleRefused>, R> {
        let mut pairs: Vec<(&'s Arc<Rule>, usize, &'s Arc<Rule>)> = Vec::new();
        // The rule as the term read: each rule on its head at its root,
        // and each rule on the head of a call it holds, there.
        let run = &self.run;
        let on = |symbol| {
            run.rules(symbol)
                .and_then(|rules| rules.head(symbol))
                .map_or(&[][..], |head| &head.rules[..])
        };
        for other in on(candidate.head()) {
            if !Arc::ptr_eq(other, candidate) {
                pairs.push((candidate, 0, other));
            }
        }
        for (position, symbol) in candidate.calls_inside() {
            for other in on(symbol) {
                pairs.push((candidate, position, other));
            }
        }
        // Each rule that holds a call of its head, read there by it.
        let holders = rules
            .head(candidate.head())
            .map_or(&[][..], |head| &head.inside[..]);
        for holder in holders {
            if Arc::ptr_eq(holder, candidate) {
                continue;
            }
            for (position, symbol) in holder.calls_inside() {
                if symbol == candidate.head() {
                    pairs.push((holder, position, candidate));
                }
            }
        }
        for (host, position, inner) in pairs {
            if !self.nested(|check| check.pair_joins(host, position, inner))? {
                let other = if Arc::ptr_eq(host, candidate) {
                    inner
                } else {
                    host
                };
                return Ok(Some(RuleRefused::Overlaps(
                    Arc::clone(&other.lemma),
                    other.member,
                )));
            }
        }
        Ok(None)
    }

    /// Whether the pair of `inner` read at a position of the left side
    /// of `host` joins: where the two unify, `host` at the unifier is
    /// read by `host` at its root and by `inner` at the position, and the
    /// two results convert.
    fn pair_joins(
        &mut self,
        host: &'s Arc<Rule>,
        position: usize,
        inner: &'s Arc<Rule>,
    ) -> Asked<'s, bool, R> {
        let Some(defined) = unify([host, inner], (0, position, 0), (1, 0, 0)) else {
            return Ok(true);
        };
        let sides = [self.rule_opened(host)?, self.rule_opened(inner)?];
        let rules = [host, inner];
        let before = self.state.region.refined();
        let joined = (|| {
            for ((side, parameter), at) in &defined {
                let Value::Local(local) = sides[*side].variables[*parameter as usize] else {
                    return Err(Wrong::Malformed.into());
                };
                let (mut changed, mut splits) = (false, None);
                let (value, _) = self.pattern_at(
                    rules[at.0],
                    &sides[at.0],
                    at.1,
                    None,
                    None,
                    &mut changed,
                    &mut splits,
                )?;
                let value = self.state.less(&self.run, value, at.2)?;
                self.state.region.refine(local, value);
            }
            let by_inner = self.state.evaluate(
                &self.run,
                sides[1].instance,
                inner.right()?,
                sides[1].environment,
            )?;
            let by_inner = if position == 0 {
                by_inner
            } else {
                match self.left_side(host, &sides[0], Some((position, by_inner)), None)? {
                    Computed::Value(value) => value,
                    _ => return Err(Wrong::Malformed.into()),
                }
            };
            let by_host = self.state.evaluate(
                &self.run,
                sides[0].instance,
                host.right()?,
                sides[0].environment,
            )?;
            Ok(self.convert(by_inner, by_host)? == Conversion::Equal)
        })();
        self.state.region.restore(before);
        joined
    }

    /// Whether a rule joins the definitions.
    fn definitions_join(&mut self, rule: &'s Arc<Rule>) -> Asked<'s, Option<RuleRefused>, R> {
        let opened = self.rule_opened(rule)?;
        let mut split = vec![false; rule.binders as usize];
        let joins = self.joins_from(rule, &opened, &mut split)?;
        Ok((!joins).then_some(RuleRefused::DoesNotJoin))
    }

    fn joins_from(
        &mut self,
        rule: &'s Arc<Rule>,
        opened: &Opened<R::Unknown>,
        split: &mut Vec<bool>,
    ) -> Asked<'s, bool, R> {
        let local = match self.left_side(rule, opened, None, Some(split))? {
            Computed::Unchanged => return Ok(true),
            Computed::Value(computed) => {
                let right = self.state.evaluate(
                    &self.run,
                    opened.instance,
                    rule.right()?,
                    opened.environment,
                )?;
                return Ok(self.convert(computed, right)? == Conversion::Equal);
            }
            Computed::Splits(local) => local,
        };
        let parameter = opened
            .variables
            .iter()
            .position(|variable| *variable == Value::Local(local))
            .ok_or(Wrong::Malformed)?;
        let type_ = self.state.region.locals[local.0].type_;
        let Value::Rigid(former) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let former = self.state.region.rigids[former.0];
        if !matches!(
            self.state
                .declaration(&self.run, former.global(), crate::rules::run::Part::Kind),
            Some(Declaration::Former { .. })
        ) {
            return Ok(false);
        }
        split[parameter] = true;
        let mut joins = true;
        for constructor in self.state.constructor_mentions(&self.run, former.mention) {
            let before = self.state.region.refined();
            let fits = self.fit::<Refusal<R::Unknown>>(
                former,
                constructor,
                type_,
                Value::Local(local),
                Environment::EMPTY,
            );
            let joined = match fits {
                Ok(Some(_)) => self.nested(|check| check.joins_from(rule, opened, split)),
                Ok(None) => Ok(true),
                Err(refusal) => Err(refusal),
            };
            self.state.region.restore(before);
            if !joined? {
                joins = false;
                break;
            }
        }
        split[parameter] = false;
        Ok(joins)
    }
}

/// Every native rule of the kernel beside its own calculus: the
/// extension it is of, the question it answers, what it is about and its
/// name. What the kernel is trusted to know that no declaration states.
#[must_use]
pub fn native_rules() -> Vec<(&'static str, &'static str, String, &'static str)> {
    use crate::rules::extension::Extension;
    let mut listed = Vec::new();
    <crate::Law as Extension<'static, Proposal<'static>>>::each(&mut |extension, rule| {
        let (question, about, name) = rule.listed();
        listed.push((extension, question, about, name));
    });
    listed
}

/// The rules that answer one question about one thing, where more than
/// one does: each thing has one owner, so there is no order among the
/// rules of the kernel.
#[must_use]
pub fn rule_conflicts() -> Vec<String> {
    let rules = native_rules();
    let mut conflicts = Vec::new();
    for (at, (extension, question, about, name)) in rules.iter().enumerate() {
        for (other, other_question, other_about, other_name) in &rules[..at] {
            if question == other_question && about == other_about {
                conflicts.push(format!(
                    "{question} {about}: `{other_name}` of {other} and `{name}` of {extension}"
                ));
            }
        }
    }
    conflicts
}
