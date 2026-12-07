//! What keeps conversion a decision once a lemma is read as a rule of
//! computation (`language/theory.md`, Rules of computation): LUS2051.
//!
//! The admission of a block asks `rule_stands` of each lemma of it that
//! states a rule, with the rules in force where the lemma is declared
//! (`luminus_rules`, `admitted.rs`, `Lemmas`), so a block whose lemma
//! states none does not stand. No rule of typing or conversion reads its
//! answer: no answer of theirs rests on a rule ending or on two rules
//! agreeing, since every reading is an equation its lemma proves
//! (`rules_of_computation.rs`), and a set of rules that does not end reaches the
//! bound of a check, which refuses. What is asked needs the order of the
//! definitions of the program and every rule in scope, which a block
//! does not hold: whoever proposes the block gives them as data.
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
//! as an equation (`luminus_checker_theories`, `conditional.rs`): of it only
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
//!
//! tidy(as_it_stands): whether a lemma states a rule, asked where its block is admitted, over types
//! with no unknown left

use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::ConstructorsForRules;
use luminus_rules_conversion::rules_only::QuestionsForRules;
use luminus_rules_conversion::rules_only::RefiningForRules;
use luminus_rules_conversion::rules_only::RulesOfComputationForRules;
use std::sync::Arc;

use luminus_terms::{Among, Block, Declaration, Form, Inside, Member, Read, Term};
use luminus_values::enumerations::ListForm;

use luminus_structures::{GrowingStack, deeper, natural};

use crate::value::{Environment, Instance, Local, Region, Value};
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::rules_in_force::{
    Assignment, InForce, Key, Rule, Rules, RulesByBlock, Status, Symbol, Written,
    list_constructors, named,
};
use luminus_rules_block_in_work::run::{Limits, Refusal, Wrong};
use luminus_rules_conversion::undecided::Conversion;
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
    Bound(luminus_rules_block_in_work::run::Budget),
    /// It stands, but the head of its left side is a definition of
    /// another file: a rule is stated in the file of that definition.
    OfAnotherFile,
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
/// `beyond` the rules of the module of each block of another file
/// (`InForce`). `own` says whether a head is of the file. `precedence`
/// is asked the rank of each definition and declared member the two
/// sides name.
///
/// # Errors
///
/// Why it is none.
pub fn rule_stands(
    block: &Arc<Block>,
    member: Member,
    scope: &Rules,
    beyond: &RulesByBlock,
    own: &dyn Fn(Symbol) -> bool,
    precedence: &dyn Fn(&Arc<Block>, Member) -> Rank,
    limits: Limits,
) -> Result<Stood, RuleRefused> {
    let rule = Arc::new(Rule::read(block, member).ok_or(RuleRefused::NoPattern)?);
    if rule.of_a_judgment() {
        return Err(RuleRefused::OfJudgment);
    }
    let with = scope.with(Arc::clone(&rule));
    // The questions asked of a rule are asked of a block of no member,
    // which mentions the lemma of each rule it reads. It keeps no level.
    // The rules in force are those of the file, the one asked about
    // among them, and those of the other modules.
    let in_force = luminus_rules_block_in_work::rules_in_force::InForceForBlock {
        rules: InForce::new(&with, Some(beyond)),
        rows: luminus_rules_block_in_work::stated::RowsInForce::default(),
    };
    let (mut writer, mut machine, mut entries, mut work) =
        luminus_rules_block_in_work::layer::new_work(
            luminus_terms::TermBuilder::new(),
            Region::new(),
            limits,
            in_force,
        );
    let mut conversion =
        luminus_rules_conversion::kept::ConversionKept::new(None, luminus_rules_layout::EXTERNALS);
    let mut check = RuleCheck {
        writer: &mut writer,
        machine: &mut machine,
        entries: &mut entries,
        work: &mut work,
        conversion: &mut conversion,
    };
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
        let chosen = beyond
            .get(&symbol.block())
            .and_then(|rules| rules.statuses(None, bound));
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
        Err(Stopped::Stack) => {
            return Err(RuleRefused::Bound(
                luminus_rules_block_in_work::run::Budget::Stack,
            ));
        }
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

/// A side of a rule as a first-order term, for the order. Its walks nest
/// as the terms do, each level through `deeper`, so a side as deep as
/// the stacks of the check may grow is read, and one deeper is refused
/// as the check's bound.
struct Shapes<'f> {
    /// Each node, its head and its children, these in the order the
    /// lexicographic status reads them (`argument_order`).
    nodes: Vec<(Symbolic, Vec<u32>)>,
    // tidy(table): an answer read again: whether one node of the sides is above another in the
    // order, under the one assignment of statuses this walk is made for; a walk stopped keeps
    // nothing
    greater: Map<(u32, u32), bool>,
    // tidy(table): an answer read again, as `greater`: whether two nodes of the sides are one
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
            Form::Variable(index) if let Among::Binder(parameter) = index.among(binders) => {
                self.nodes
                    .push((Symbolic::Parameter(parameter), Vec::new()));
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
                let (Some([nil, prepend]), Some((_, arguments))) = (
                    list_constructors(block, type_),
                    block.form(type_).application(),
                ) else {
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
            } => match block.form(function.term()).mention() {
                Some((target, _)) => (target, Some(arguments)),
                None => return Ok(None),
            },
            Form::Variable(_)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Sequence { .. }
            | Form::Match(..)
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Ap { .. }
            | Form::Offset { .. }
            | Form::Unknown { .. } => return Ok(None),
        };
        let (of, member) = named(block, target);
        let rank = match of.declaration(member) {
            Some(Declaration::Definition { .. } | Declaration::External { .. }) => true,
            Some(
                Declaration::Declared { .. }
                | Declaration::StaticCell { .. }
                | Declaration::Former { .. }
                | Declaration::Constructor { .. },
            )
            | None => false,
        }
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
// tidy(ends): each status open is given once, to one of the members of the file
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
// tidy(ends): the types of the binders, terms
fn argument_order(block: &Arc<Block>, member: Member, count: usize) -> Vec<usize> {
    let written: Vec<usize> = (0..count).collect();
    let Some(declaration) = block.declaration(member) else {
        return written;
    };
    let type_ = declaration.type_();
    let Some((_, binders, _)) = block.form(type_).function_type() else {
        return written;
    };
    if binders.len() != count {
        return written;
    }
    let mut read = vec![false; count];
    for later in 1..count {
        let type_ = binders.get(later).type_;
        // The binders before it, as the variables of its type.
        let mut work = vec![(type_, Inside::ROOT)];
        while let Some((term, inside)) = work.pop() {
            if !inside.reaches_outside(block.free_range(term)) {
                continue;
            }
            let form = block.form(term);
            if let Some(index) = form.variable()
                && let Some(out) = inside.outside(index)
                && let Among::Binder(position) = out.among(later as u32)
            {
                read[position as usize] = true;
            }
            let mut part = |term: Term, more: u32| work.push((term, inside.under(more)));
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
// tidy(ends): the patterns, trees; a parameter is defined only where it does not occur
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
            Key::Applied { .. } | Key::Number | Key::Any => return at,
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
                    Key::Applied { .. } | Key::Number | Key::Any => {}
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
            // A position any value takes binds nothing: the pair is
            // compared, as every reading of the rule is, by conversion.
            (Key::Any, _) | (_, Key::Any) => {}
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
                    Key::Parameter(_) | Key::Applied { .. } | Key::Any => (other, one),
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
struct Opened {
    instance: Instance,
    environment: Environment,
    variables: Vec<Local>,
}

/// What a left side comes to with its calls opened by their definitions.
enum Computed {
    /// No call of it opens.
    Unchanged,
    /// It waits on a `match` on this parameter.
    Splits(Local),
    Value(Value),
}

type Asked<'s, T> = Result<T, Refusal>;

/// The check of a rule at work: the parts of work and what conversion
/// keeps, which is all it reads. Made by `rule_stands` alone, over parts
/// of its own, in O(1).
struct RuleCheck<'c, 's> {
    writer: &'c mut luminus_rules_block_in_work::builder::Writer<'s>,
    machine: &'c mut crate::evaluate::State<'s>,
    entries: &'c mut luminus_rules_block_in_work::entries::Entries,
    work: &'c mut luminus_rules_block_in_work::kept::WorkKept<'s>,
    conversion: &'c mut luminus_rules_conversion::kept::ConversionKept<'s>,
}

impl<'s> HoldsConverting<'s> for RuleCheck<'_, 's> {
    fn converting(&mut self) -> luminus_rules_conversion::layer::Converting<'_, 's> {
        luminus_rules_conversion::layer::converting_of(
            luminus_rules_block_in_work::layer::Working {
                writer: self.writer,
                machine: self.machine,
                entries: self.entries,
                kept: self.work,
            },
            self.conversion,
        )
    }
}

impl<'s> luminus_rules_block_in_work::layer::Layer<'s> for RuleCheck<'_, 's> {
    fn steps(&mut self) -> luminus_rules_block_in_work::layer::Steps<'_, 's> {
        luminus_rules_block_in_work::layer::steps_of(self.machine)
    }

    fn walk_stack(&mut self) -> &mut GrowingStack {
        self.machine.stack()
    }
}

impl<'s> RuleCheck<'_, 's> {
    /// A rule at a new variable for each parameter of its lemma.
    fn rule_opened(&mut self, rule: &'s Arc<Rule>) -> Asked<'s, Opened> {
        let lemma = self.converting().rule_lemma(rule)?.ok_or(Wrong::NoRule)?;
        let instance = lemma.reading();
        let mut variables = Vec::new();
        if rule.binders > 0 {
            let type_ = self.machine.declared_type(self.writer, lemma)?;
            let mut telescope = self.converting().telescope(type_)?;
            if telescope.count() != rule.binders {
                return Err(Wrong::NoRule.into());
            }
            for _ in 0..rule.binders {
                variables.push(self.converting().bind(&mut telescope)?);
            }
        }
        let environment = self.converting().frame_of(&variables);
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
        opened: &Opened,
        replaced: Option<(usize, Value)>,
        opening: Option<&[bool]>,
    ) -> Asked<'s, Computed> {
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
        number: luminus_terms::ConstructorNumber,
    ) -> Asked<'s, Value> {
        let former = self
            .machine
            .evaluate(self.writer, instance, type_, environment)?;
        let Some(former) = former.as_it_stands().member_applied(self.machine.region()) else {
            return Err(Wrong::malformed().into());
        };
        let mention = former.mention();
        let constructor = self
            .machine
            .constructor_mention(self.writer, mention, number)
            .ok_or(Wrong::malformed())?;
        Ok(self
            .machine
            .member_at(self.writer, crate::value::RigidNode::new(constructor, None))?)
    }

    /// Whether the type of each condition of a rule is a proposition;
    /// the first that is not otherwise.
    fn conditions_are_goals(
        &mut self,
        rule: &'s Arc<Rule>,
        opened: &Opened,
    ) -> Asked<'s, Option<RuleRefused>> {
        for &condition in &rule.conditions {
            let local = opened.variables[condition as usize];
            let type_ = self.machine.region()[local].type_();
            // The condition of an equation is a proposition; that of a
            // rule of a goal is a goal too, erased: a proposition or of
            // class `ghost`, as `Filled(v)`.
            let goal = self.converting().is_proposition(type_)?
                || (rule.of_a_goal()
                    && self.converting().class_of(type_)?
                        == luminus_rules_conversion::class::TypeClass::GHOST);
            if !goal {
                return Ok(Some(RuleRefused::ConditionNoGoal(condition)));
            }
        }
        Ok(None)
    }

    #[expect(clippy::too_many_arguments, reason = "the parts of one walk")]
    // tidy(decides plain): a definition waits on a match on its parameter
    fn pattern_at(
        &mut self,
        rule: &'s Arc<Rule>,
        opened: &Opened,
        position: usize,
        replaced: Option<(usize, Value)>,
        opening: Option<&[bool]>,
        changed: &mut bool,
        splits: &mut Option<Local>,
    ) -> Asked<'s, (Value, usize)> {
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
                        .machine
                        .evaluate(self.writer, instance, term, environment)?;
                    return Ok((value, position + 1));
                };
                let callee = match rule.lemma.form(term).application() {
                    Some((function, _)) => function.term(),
                    None => term,
                };
                self.machine
                    .evaluate(self.writer, instance, callee, environment)?
            }
            // A constructor of the list: `.Prepend` of the item and the
            // rest, or `.Nil`, read off the `List` the list is of.
            Written::List { list, from } => {
                let Some((type_, items)) = rule.lemma.form(list).list() else {
                    return Err(Wrong::malformed().into());
                };
                let form = match items.len() > from as usize {
                    true => ListForm::Prepend,
                    false => ListForm::Nil,
                };
                self.list_constructor(instance, type_, environment, form.number())?
            }
        };
        let Key::Applied { arity, call, .. } = rule.keys[position] else {
            return Err(Wrong::malformed().into());
        };
        let mut next = position + 1;
        // Whether a call inside an argument was opened.
        let before = std::mem::replace(changed, false);
        if arity > 0 {
            let given = self.machine.values().reserve(arity as usize);
            for argument in 0..arity {
                let (built, after) = self.nested(|check| {
                    check.pattern_at(rule, opened, next, replaced, opening, changed, splits)
                })?;
                self.machine.values().give(given, argument, built);
                next = after;
            }
            value = self.machine.applied(self.writer, value, given)?;
        }
        let inside = *changed;
        *changed |= before;
        if let (Some(split), true, Some(neutral)) = (opening, call, value.as_it_stands().neutral())
            && splits.is_none()
            && let Some(unfolded) = self.machine.unfolded(self.writer, neutral)?
        {
            // What it waits on, where that is a `match` on a parameter:
            // it is split. Where it waits on anything else and a call in
            // an argument was opened, the call stays, at the arguments
            // opened: a call that does not compute, which a rule may read,
            // and which its opening would hide from the rule.
            let weak = self.converting().weak_head(unfolded)?;
            if let Some(waiting) = weak.as_it_stands().neutral() {
                let node = self.machine.region()[waiting];
                if let Some(local) = node.head().local()
                    && !node.plain()
                    && let Some(parameter) = opened
                        .variables
                        .iter()
                        .position(|&variable| variable == local)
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
    ) -> Asked<'s, Option<RuleRefused>> {
        let mut pairs: Vec<(&'s Arc<Rule>, usize, &'s Arc<Rule>)> = Vec::new();
        // The rule as the term read: each rule on its head at its root,
        // and each rule on the head of a call it holds, there.
        let in_force = self.work.rules_of_computation();
        let on = |symbol| {
            in_force
                .on(symbol)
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
    ) -> Asked<'s, bool> {
        let Some(defined) = unify([host, inner], (0, position, 0), (1, 0, 0)) else {
            return Ok(true);
        };
        let sides = [self.rule_opened(host)?, self.rule_opened(inner)?];
        let rules = [host, inner];
        let before = self.machine.region().refined();
        let joined = (|| {
            for ((side, parameter), at) in &defined {
                let local = sides[*side].variables[*parameter as usize];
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
                let value = self.machine.less(self.writer, value, at.2)?;
                self.converting().refine_local(local, value);
            }
            let right = inner.right()?;
            let by_inner = self.machine.evaluate(
                self.writer,
                sides[1].instance,
                right,
                sides[1].environment,
            )?;
            let by_inner = if position == 0 {
                by_inner
            } else {
                match self.left_side(host, &sides[0], Some((position, by_inner)), None)? {
                    Computed::Value(value) => value,
                    Computed::Unchanged | Computed::Splits(_) => {
                        return Err(Wrong::malformed().into());
                    }
                }
            };
            let right = host.right()?;
            let by_host = self.machine.evaluate(
                self.writer,
                sides[0].instance,
                right,
                sides[0].environment,
            )?;
            // A lemma is asked once its statement ends, over types with
            // no unknown left: the join solves nothing.
            Ok(self.converting().conversion(by_inner, by_host)? == Conversion::Equal)
        })();
        self.converting().refine_to(before);
        joined
    }

    /// Whether a rule joins the definitions.
    fn definitions_join(&mut self, rule: &'s Arc<Rule>) -> Asked<'s, Option<RuleRefused>> {
        let opened = self.rule_opened(rule)?;
        let mut split = vec![false; rule.binders as usize];
        let joins = self.joins_from(rule, &opened, &mut split)?;
        Ok((!joins).then_some(RuleRefused::DoesNotJoin))
    }

    fn joins_from(
        &mut self,
        rule: &'s Arc<Rule>,
        opened: &Opened,
        split: &mut Vec<bool>,
    ) -> Asked<'s, bool> {
        let local = match self.left_side(rule, opened, None, Some(split))? {
            Computed::Unchanged => return Ok(true),
            Computed::Value(computed) => {
                let right = rule.right()?;
                let right = self.machine.evaluate(
                    self.writer,
                    opened.instance,
                    right,
                    opened.environment,
                )?;
                return Ok(self.converting().conversion(computed, right)? == Conversion::Equal);
            }
            Computed::Splits(local) => local,
        };
        let parameter = opened
            .variables
            .iter()
            .position(|&variable| variable == local)
            .ok_or(Wrong::malformed())?;
        let type_ = self.machine.region()[local].type_();
        let Some(former) = self
            .converting()
            .weak_head(type_)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        if !self
            .machine
            .declaration(self.writer, former.global())
            .and_then(Declaration::former)
            .is_some()
        {
            return Ok(false);
        }
        split[parameter] = true;
        let mut joins = true;
        for constructor in self
            .machine
            .constructor_mentions(self.writer, former.mention())
        {
            let before = self.machine.region().refined();
            let fits = self.converting().fit::<Refusal>(
                former,
                constructor,
                type_,
                Value::local(local),
                Environment::EMPTY,
            );
            let joined = match fits {
                Ok(Some(_)) => self.nested(|check| check.joins_from(rule, opened, split)),
                Ok(None) => Ok(true),
                Err(refusal) => Err(refusal),
            };
            self.converting().refine_to(before);
            if !joined? {
                joins = false;
                break;
            }
        }
        split[parameter] = false;
        Ok(joins)
    }
}
