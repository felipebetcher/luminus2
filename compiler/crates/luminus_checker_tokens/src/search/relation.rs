//! How two addresses stand to each other, told by their steps
//! (`luminus_checker_asking`, `addresses.rs`, the steps of an address): the same, one
//! below the other, apart, in doubt or waiting on an unknown a decision
//! read, a range or a cell by decided
//! arithmetic over its start and its count, which the search for
//! tokens proves where it stands (`prove`). Only the search for tokens
//! asks it.
//!
//! Time: O(the steps of the two addresses), beside each proof asked.

use crate::view::Tokens;
use luminus_abstract_syntax::Node;
use luminus_checker_asking::addresses::{Address, Step, class, read, read_again, sum};
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::waited::{AnswerOrWait, Waited};
use luminus_names::role_table::Role;
use luminus_rules::HoldsConverting;
use luminus_rules::Value;
use luminus_rules::terms::Unknown;

/// `high` less `low`, as `Numbers::difference` writes it.
pub(crate) fn difference(
    check: &mut Tokens<'_, '_>,
    node: Node,
    high: Value,
    low: Value,
) -> Stopping<Value> {
    let mut numbers = Numbers {
        check,
        node,
        why: String::new(),
        stopped: None,
        waited: None,
    };
    numbers.difference(high, low)
}

/// Whether `low <= high` is proved where the search stands, or `low <
/// high` where `strict`; where it is not, what the arithmetic found
/// against it.
pub(crate) fn proved_order(
    check: &mut Tokens<'_, '_>,
    node: Node,
    (low, high): (Value, Value),
    strict: bool,
) -> Stopping<Result<(), String>> {
    let mut numbers = Numbers {
        check,
        node,
        why: String::new(),
        stopped: None,
        waited: None,
    };
    let proved = match strict {
        true => numbers.below(low, high)?,
        false => numbers.at_most(low, high)?,
    };
    match proved {
        true => Ok(Ok(())),
        false => numbers.not_proved().map(Err),
    }
}

/// How two numbers stand where the search stands.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SameNumber {
    /// One converts with the other.
    AsWritten,
    /// Decided arithmetic proves them the same, and they do not convert.
    ByArithmetic,
    NotProved,
}

impl SameNumber {
    pub(crate) fn is_same(self) -> bool {
        match self {
            Self::AsWritten | Self::ByArithmetic => true,
            Self::NotProved => false,
        }
    }
}

/// Whether two numbers are the same, by conversion or by decided
/// arithmetic where the search stands: the one reader of whether two
/// edges are one, which the comparison of two steps asks too
/// (`Numbers::same`). Read where it stands, as `relation` reads: a part
/// of a loop's head the answer rests on is kept, and the two read again.
pub(crate) fn same_number(
    check: &mut Tokens<'_, '_>,
    node: Node,
    one: Value,
    other: Value,
) -> Stopping<SameNumber> {
    luminus_checker_asking::heads::where_it_stands(check, |check| {
        let mut numbers = Numbers {
            check,
            node,
            why: String::new(),
            stopped: None,
            waited: None,
        };
        match numbers.same(one, other)? {
            Some(true) => Ok(SameNumber::AsWritten),
            Some(false) => Ok(SameNumber::ByArithmetic),
            None => numbers.not_proved().map(|_| SameNumber::NotProved),
        }
    })
}

/// How the address of a token stands to the address a request asks.
pub(crate) enum Relation {
    /// The same address: each step converts.
    Same,
    /// The same address by decided arithmetic: decided equality proves it
    /// and writes the proof a cast reads.
    Equal,
    /// What is asked is inside the token: it is cut down by these steps.
    Inside(Vec<Step>),
    /// What is asked covers the token, a piece of it.
    Covers,
    /// No cell in common.
    Apart,
    /// Cells in common, and neither holds the other.
    Overlap,
    /// None of these is decided: what the arithmetic found.
    Doubt(String),
    /// The roots do not convert: decided equality says.
    Other,
    /// This budget stopped a decision.
    Stopped(luminus_rules::Budget),
}

/// Whether two roots are of two allocations, as the rules read each
/// (`luminus_rules_conversion`, `addresses.rs`, The allocation): each root, or
/// a root an equation in scope makes it one with (`addresses.rs`, The
/// class), as `Equal(back, home)` of `from_exposed` makes `back` the cell
/// `home` is. O(the roots of the two classes, squared).
fn of_two_allocations(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    one: Value,
    other: Value,
) -> Stopping<bool> {
    let ones = linked_roots(&mut check.asking(), one)?;
    let others = linked_roots(&mut check.asking(), other)?;
    for &one in &ones {
        for &other in &others {
            if check
                .checker
                .rules
                .converting()
                .of_two_allocations(one, other)?
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// A root and the roots the links in scope make one with it.
fn linked_roots(check: &mut Asking<'_, '_>, root: Value) -> Stopping<Vec<Value>> {
    // The root as it stands, as the links in scope keep it.
    let Some(local) = root.as_it_stands_or_fault()?.local() else {
        return Ok(vec![root]);
    };
    let mut roots = vec![root];
    for linked in class(check, local)? {
        if linked != local {
            roots.push(Value::local(linked));
        }
    }
    Ok(roots)
}

/// How the address `held` of a token stands to the address `asked`:
/// by the roots, by conversion, then step by step from the root, each
/// pair of steps by `step_relation`. Two roots that do not convert are
/// apart where the rules read them as two allocations
/// (`luminus_rules_conversion`, `addresses.rs`, The allocation), whatever their
/// types. O(the steps).
pub(crate) fn relation(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Address,
    held: &Address,
) -> Stopping<Relation> {
    // The search chooses where it stands, so the decisions are read there
    // (`heads::where_it_stands`): a part of a loop's head one rests on is
    // kept, and the two read again.
    luminus_checker_asking::heads::where_it_stands(check, |check| {
        relation_here(check, node, asked, held)
    })
}

/// `relation`, read as it stands.
fn relation_here(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: &Address,
    held: &Address,
) -> Stopping<Relation> {
    // A part of a loop's head the comparison of the roots kept is now an
    // address with steps of its own: each address is read again where it
    // stands, and its roots compared so, until neither gains a step. Each
    // part is kept once, so this ends.
    let (mut asked, mut held) = (asked.clone(), held.clone());
    while !check
        .asking()
        .converts_where_it_stands(asked.root, held.root)?
    {
        let again = (
            read_again(&mut check.asking(), &asked)?,
            read_again(&mut check.asking(), &held)?,
        );
        if again.0.is_none() && again.1.is_none() {
            if of_two_allocations(&mut check.asking(), asked.root, held.root)? {
                return Ok(Relation::Apart);
            }
            return Ok(Relation::Other);
        }
        asked = again.0.unwrap_or(asked);
        held = again.1.unwrap_or(held);
    }
    let common = asked.steps.len().min(held.steps.len());
    let mut proved = false;
    for place in 0..common {
        // What the decisions log stands nowhere: only the answer is read.
        let (asked_step, held_step) = (asked.steps[place], held.steps[place]);
        match luminus_rules::Typing::aside(check, |check| {
            step_relation(check, node, asked_step, held_step)
        })? {
            Relation::Same => {}
            Relation::Equal => proved = true,
            Relation::Inside(mut first) => {
                first.extend_from_slice(&asked.steps[place + 1..]);
                return Ok(match held.steps.len() == place + 1 {
                    true => Relation::Inside(first),
                    // The token is below a step inside the one asked:
                    // what it holds is a piece of what is asked, or apart.
                    false => Relation::Doubt(String::new()),
                });
            }
            Relation::Covers if asked.steps.len() == place + 1 => return Ok(Relation::Covers),
            Relation::Covers => return Ok(Relation::Doubt(String::new())),
            other @ (Relation::Apart
            | Relation::Overlap
            | Relation::Doubt(_)
            | Relation::Other
            | Relation::Stopped(_)) => return Ok(other),
        }
    }
    let rest = asked.steps[common..].to_vec();
    // An address read through a law conversion does not read is the
    // same only by decided equality; a piece cut down to it is cast.
    let twice = asked.retyped_twice || held.retyped_twice;
    Ok(if asked.steps.len() == held.steps.len() {
        if proved || twice {
            Relation::Equal
        } else {
            Relation::Same
        }
    } else if proved {
        // Below a step proved the same: decided equality writes the
        // cast first, then the token is cut. Not written yet.
        Relation::Doubt(String::new())
    } else if held.steps.len() < asked.steps.len() {
        Relation::Inside(rest)
    } else {
        Relation::Covers
    })
}

/// How the step `held` of a token stands to the step `asked` at the
/// same place below one address: `Same`, `Equal`, `Inside` with the
/// step that cuts the token down to what is asked, `Covers`, `Apart`,
/// `Overlap`, `Doubt` or `Stopped`. A field by its number; a cell or a
/// range by conversion, then by decided arithmetic over the starts and
/// the counts. At most eight decided goals.
fn step_relation(
    check: &mut Tokens<'_, '_>,
    node: Node,
    asked: Step,
    held: Step,
) -> Stopping<Relation> {
    let (asked_from, asked_count, asked_cell) = match asked {
        Step::View(asked) => return view_relation(&mut check.asking(), asked, held),
        Step::Retype(asked) => return retype_relation(&mut check.asking(), asked, held),
        Step::Field(asked) => {
            return Ok(match held {
                Step::Field(held) if held == asked => Relation::Same,
                Step::Field(held) if held.constructor() == asked.constructor() => Relation::Apart,
                // Fields of two constructors may share an offset, and no
                // law relates their addresses (`language/memory.md`, A
                // variant in a cell).
                Step::Field(_) => {
                    Relation::Doubt("fields of two constructors of one cell".to_string())
                }
                Step::View(_) => Relation::Doubt("a field and a view of one cell".to_string()),
                Step::Retype(_) => {
                    Relation::Doubt("a field and the cell seen at another type".to_string())
                }
                Step::Cell(_) | Step::Range { .. } => {
                    Relation::Doubt("a field and a cell of one address".to_string())
                }
            });
        }
        Step::Cell(index) => (index, None, true),
        Step::Range { from, count } => (from, Some(count), false),
    };
    let (held_from, held_count, held_cell) = match held {
        Step::Retype(_) => {
            return Ok(Relation::Doubt(
                "a cell seen at another type and a step inside it".to_string(),
            ));
        }
        Step::View(_) => {
            return Ok(Relation::Doubt("a cell and a view of one cell".to_string()));
        }
        Step::Field(_) => {
            return Ok(Relation::Doubt(
                "a field and a cell of one address".to_string(),
            ));
        }
        Step::Cell(index) => (index, None, true),
        Step::Range { from, count } => (from, Some(count), false),
    };
    let mut numbers = Numbers {
        check,
        node,
        why: String::new(),
        stopped: None,
        waited: None,
    };
    // Two steps of one kind at starts and counts that convert, or that
    // the arithmetic proves the same.
    if asked_cell == held_cell {
        let from = numbers.same(asked_from, held_from)?;
        let count = match (asked_count, held_count) {
            (Some(asked), Some(held)) => numbers.same(asked, held)?,
            _ => Some(true),
        };
        match (from, count) {
            (Some(true), Some(true)) => return Ok(Relation::Same),
            (Some(_), Some(_)) => return Ok(Relation::Equal),
            _ => {}
        }
        if let Some(budget) = numbers.stopped() {
            return Ok(Relation::Stopped(budget));
        }
    }
    let one = numbers.one()?;
    let asked_count = asked_count.unwrap_or(one);
    let held_count = held_count.unwrap_or(one);
    let asked_end = numbers.sum(asked_from, asked_count)?;
    let held_end = numbers.sum(held_from, held_count)?;
    // What is asked lies inside the token: the token is cut down to it,
    // at the start asked less the token's.
    if numbers.at_most(held_from, asked_from)? && numbers.at_most(asked_end, held_end)? {
        let from = numbers.difference(asked_from, held_from)?;
        return Ok(Relation::Inside(vec![match asked_cell {
            true => Step::Cell(from),
            false => Step::Range {
                from,
                count: asked_count,
            },
        }]));
    }
    if numbers.at_most(asked_from, held_from)? && numbers.at_most(held_end, asked_end)? {
        return Ok(Relation::Covers);
    }
    if numbers.at_most(asked_end, held_from)? || numbers.at_most(held_end, asked_from)? {
        return Ok(Relation::Apart);
    }
    if numbers.below(asked_from, held_end)? && numbers.below(held_from, asked_end)? {
        return Ok(Relation::Overlap);
    }
    // None of these decided: where a decision read a hypothesis that
    // holds an unknown not solved yet, it waits on it, and is read again
    // once it is solved (`language/syntax.md`, Unification).
    if let Some(budget) = numbers.stopped() {
        return Ok(Relation::Stopped(budget));
    }
    numbers.not_proved().map(Relation::Doubt)
}

/// How a view held stands to a view asked of one cell: the same where
/// their values convert, one by one. Two views of one cell at other
/// values hold the same cell at two types, which neither proves apart.
/// O(the values).
fn view_relation(
    check: &mut luminus_checker_asking::view::Asking<'_, '_>,
    asked: luminus_rules::Arguments,
    held: Step,
) -> Stopping<Relation> {
    let Step::View(held) = held else {
        return Ok(Relation::Doubt("a view and a step of one cell".to_string()));
    };
    if asked.count() != held.count() {
        return Err(luminus_rules::Wrong::malformed().into());
    }
    for position in 0..asked.count() {
        let one = check
            .checker
            .rules
            .converting()
            .argument_at(asked, position)?;
        let other = check
            .checker
            .rules
            .converting()
            .argument_at(held, position)?;
        if !check.asking().converts_where_it_stands(one, other)? {
            return Ok(Relation::Doubt(
                "one cell viewed at other values".to_string(),
            ));
        }
    }
    Ok(Relation::Same)
}

/// How a cell seen at a type held stands to the same cell seen at a type
/// asked: the same where the two types convert; inside where the type
/// held is the cell's bytes, an array of `Byte`, which the same step cuts
/// (`retype_retype`: the bytes seen at a type are the cell seen at it).
/// Two other types are two views of its first bytes, which neither
/// proves apart. O(one conversion and the array's type).
fn retype_relation(check: &mut Asking<'_, '_>, asked: Value, held: Step) -> Stopping<Relation> {
    let Step::Retype(held) = held else {
        return Ok(Relation::Doubt(
            "a cell seen at another type and a step inside it".to_string(),
        ));
    };
    if check.converts_where_it_stands(asked, held)? {
        return Ok(Relation::Same);
    }
    Ok(
        match luminus_checker_asking::library::bytes_count(&mut check.checker.rules, held)? {
            Some(_) => Relation::Inside(vec![Step::Retype(asked)]),
            None => Relation::Doubt("one cell seen at two types".to_string()),
        },
    )
}

/// The decided goals over the numbers of two steps, asked where the
/// search stands: what they found against a goal not proved, and the
/// budget that stopped one.
struct Numbers<'c, 'v, 's> {
    check: &'c mut Tokens<'v, 's>,
    node: Node,
    why: String,
    stopped: Option<luminus_rules::Budget>,
    /// The unknown a decision waited on, where one did.
    waited: Option<Unknown>,
}

impl Numbers<'_, '_, '_> {
    /// Whether two numbers are the same: by conversion, `Some(true)`;
    /// proved by decided equality, `Some(false)`; none where not proved.
    fn same(&mut self, one: Value, other: Value) -> Stopping<Option<bool>> {
        if self.check.asking().converts_where_it_stands(one, other)? {
            return Ok(Some(true));
        }
        if self.closed_order(one, other)?.is_some() {
            return Ok(None);
        }
        let Some(natural) = luminus_checker_asking::library::offered_applied(
            &mut self.check.asking(),
            Role::Natural,
            &[],
        )?
        else {
            return Ok(None);
        };
        let node = luminus_checker_state::checker::node(self.node);
        let Some(goal) = luminus_checker_asking::library::equation_goal(
            &mut self.check.asking(),
            node,
            [natural, one, other],
        )?
        else {
            return Ok(None);
        };
        Ok(self.proved(goal)?.then_some(false))
    }

    /// Whether `low <= high` is proved.
    fn at_most(&mut self, low: Value, high: Value) -> Stopping<bool> {
        if self.check.asking().converts_where_it_stands(low, high)? {
            return Ok(true);
        }
        if let Some(order) = self.closed_order(low, high)? {
            return Ok(order.is_le());
        }
        self.order(Role::NaturalLessOrEqual, low, high)
    }

    /// Whether `low < high` is proved.
    fn below(&mut self, low: Value, high: Value) -> Stopping<bool> {
        if let Some(order) = self.closed_order(low, high)? {
            return Ok(order.is_lt());
        }
        self.order(Role::NaturalLess, low, high)
    }

    /// How two closed numbers are ordered, by their values: no proof is
    /// asked of them, so a scope that contradicts, where every goal is
    /// proved, orders them as any other does. None where either is open.
    fn closed_order(&mut self, one: Value, other: Value) -> Stopping<Option<std::cmp::Ordering>> {
        let (Some(one), Some(other)) = (
            self.check.checker.rules.converting().closed_natural(one)?,
            self.check
                .checker
                .rules
                .converting()
                .closed_natural(other)?,
        ) else {
            return Ok(None);
        };
        // Words, the lowest first: the longer once the zero words above
        // are dropped is the larger, and words of one length compare from
        // the highest.
        let trimmed = |words: &[u32]| -> Vec<u32> {
            let mut words = words.to_vec();
            while words.last() == Some(&0) {
                words.pop();
            }
            words
        };
        let (one, other) = (trimmed(&one), trimmed(&other));
        Ok(Some(
            one.len()
                .cmp(&other.len())
                .then_with(|| one.iter().rev().cmp(other.iter().rev())),
        ))
    }

    fn order(&mut self, role: Role, low: Value, high: Value) -> Stopping<bool> {
        match luminus_checker_asking::library::offered_applied(
            &mut self.check.asking(),
            role,
            &[low, high],
        )? {
            Some(goal) => self.proved(goal),
            None => Ok(false),
        }
    }

    /// Whether a goal is proved where the search stands; what was found
    /// against it, and a budget that stopped it, kept.
    fn proved(&mut self, goal: Value) -> Stopping<bool> {
        Ok(
            match Waited::keeping(crate::search::request::prove(self.check, self.node, goal))? {
                AnswerOrWait::Answer(crate::search::request::Proved::Yes(_)) => true,
                AnswerOrWait::Answer(crate::search::request::Proved::No(why)) => {
                    if self.why.is_empty() {
                        self.why = why;
                    }
                    false
                }
                AnswerOrWait::Answer(crate::search::request::Proved::Stopped(budget)) => {
                    self.stopped.get_or_insert(budget);
                    false
                }
                // Not proved yet: what it waits on is kept while the other
                // decisions are asked, one of which may decide the two; where
                // none does, the reader waits on it (`not_proved`).
                AnswerOrWait::Waits(on) => {
                    self.waited.get_or_insert(on);
                    false
                }
            },
        )
    }

    /// What was found where nothing asked was proved: what the arithmetic
    /// found; or, where a decision waited, a wait on what it waited on.
    fn not_proved(self) -> Stopping<String> {
        match self.waited {
            Some(on) => Err(luminus_checker_state::checker::waits(on)),
            None => Ok(self.why),
        }
    }

    fn stopped(&self) -> Option<luminus_rules::Budget> {
        self.stopped
    }

    fn one(&mut self) -> Stopping<Value> {
        luminus_checker_asking::library::natural_value(&mut self.check.asking(), self.node, &[1])
    }

    fn sum(&mut self, one: Value, other: Value) -> Stopping<Value> {
        let natural_sum = self.check.checker.needed(
            Role::NaturalSum,
            luminus_checker_state::checker::node(self.node),
            "the end of a range of an array",
        )?;
        sum(&mut self.check.asking(), natural_sum, one, other)
    }

    /// `high` less `low`, the offset of one edge from another: 0 where
    /// the two convert, so that a token cut down to its own start is cut
    /// at no offset; `high` where `low` is 0, so that an edge from the
    /// first cell is the edge as written; the number it is where the two are one linear form
    /// but for their constants (`.Successor(i)` less `i` is `1`), so that
    /// the count a cut leaves converts with the one a program writes of
    /// the same cells (`language/theory.md`, Arithmetic); otherwise the
    /// truncated difference.
    fn difference(&mut self, high: Value, low: Value) -> Stopping<Value> {
        if self.check.asking().converts_where_it_stands(high, low)? {
            return luminus_checker_asking::library::natural_value(
                &mut self.check.asking(),
                self.node,
                &[],
            );
        }
        if luminus_checker_asking::addresses::is_zero(&mut self.check.checker.rules, low)? {
            return Ok(high);
        }
        if let Some(words) = self
            .check
            .checker
            .rules
            .converting()
            .linear_difference(high, low)?
        {
            return luminus_checker_asking::library::natural_value(
                &mut self.check.asking(),
                self.node,
                &words,
            );
        }
        let difference = self.check.checker.needed(
            Role::TruncatedDifference,
            luminus_checker_state::checker::node(self.node),
            "the count of a range past another",
        )?;
        luminus_checker_asking::library::applied(&mut self.check.asking(), difference, &[high, low])
    }
}

/// Whether an address is the one `target` reads as, each step by
/// conversion.
pub(crate) fn is_at(
    check: &mut Tokens<'_, '_>,
    node: Node,
    address: Value,
    target: &Address,
) -> Stopping<bool> {
    let read = read(&mut check.asking(), address)?;
    Ok(matches!(
        relation(check, node, target, &read)?,
        Relation::Same
    ))
}
