//! An address as a root and its steps (`language/tokens.md`, Cutting and
//! mending): the one place where the search tells two addresses apart.
//!
//! **The steps.** A step is read by the kernel's one reader
//! (`luminus_kernel`, `cells.rs`, `address_step`): the address of a
//! field of the record of a constructor, a range of an array
//! (`at_offset`), a cell of one (`at_cell`), a view of a cell of a
//! some-type, and a cell seen at another type (`retype`: its bytes, a
//! cell over bytes, a narrower cell). A field of a variant in a cell is
//! a field of the constructor its token states, as rustc's `Downcast`
//! then `Field` is one projection there. Two retypes in a row are read
//! as one, the last, by the law `retype_retype`, which decided equality
//! reads and conversion does not: such an address is the same as another
//! only by a proof (`Address::retyped_twice`).
//! Each kind of step gives three things, and a kind added gives the
//! three:
//! - its relation to a step of the other address at the same place
//!   (`step_relation`): a field by its number and its constructor, where
//!   two constructors' fields are in doubt; a cell or a range by
//!   decided arithmetic over its start and its count, conversion first and
//!   two closed numbers by their values, which a scope that contradicts
//!   does not change,
//!   as VeriFast decides which chunk of an array a request falls in and
//!   Viper's quantified permissions leave containment to the solver;
//! - its cut (`tokens/address.rs`, `cut_down`; a range and a cell in
//!   `tokens/sliced.rs`), and
//! - its mend (`tokens/mend.rs`; a cell at another type in
//!   `tokens/reinterpreted.rs`; a range and a cell in `tokens/sliced.rs`,
//!   in order of address).
//!
//! A range under a range is read as one range, and a cell under a range
//! as one cell, by the laws of addresses (`memory.md`, At an index):
//! `at_offset(at_offset(a, i), j)` is `at_offset(a, i + j)`. So a piece
//! has one window below the array it came from, however many cuts made
//! it (`merged`).
//!
//! A field step is cut and mended by a rule of the kernel, since the
//! pieces are the record's fields, a tuple no declaration states for
//! every record: the cut of an access with its shell, or of a token
//! through its former's instance of `Divisible`. A range and a cell are
//! moves of the library, calls through the instance of a trait at the
//! token's former (`tokens/moves.rs`, `moved_through`), whose types a
//! declaration states: the instance of `Sliceable`; and so is a cell at
//! another type, through the instance of `Reinterpretable`.
//!
//! **The root.** An address is read through what it is bound to, then its
//! steps are taken off one at a time; what is left is its root. A root an
//! equation of the scope gives as an address with steps below another
//! root, as `index` gives `Equal(cell, at_cell(at, i))`, is read on as
//! that address (`read`), so a request at the cell is inside the access
//! to the array; the key a token is kept under is its root as written
//! (`root`). A root
//! that is a local may be defined by an equation of the scope: an
//! equation of two addresses links the locals they start from, so
//! `Equal(cell, at_cell(at, i))`, which `index` gives, links `cell` and
//! `at`, and so does `Equal(at_cell(a, i), at_cell(b, j))`; of two
//! locals the one bound later is defined. The links are read where a
//! request stands, from the equations in scope then, so an equation that
//! came after a token is read as one that came before, and nothing is
//! kept that a later equation could leave stale.
//!
//! **The class.** A request reads the tokens of its root, of the root
//! its links lead up to, and of every local the links define under that
//! one (`unify.rs`, `Hypotheses`, which keeps the tokens by the root of
//! their address as written). Whoever reads what is at an address reads
//! the class, through one reader (`tokens/request.rs`, `of_class`), and
//! compares each token (`tokens/address.rs`, `at_address`): one at the
//! address by conversion of the root and of each step (`same`), which
//! asks the arithmetic nothing, one above it by `relation`. The root as
//! written is a key and no answer. Where two roots do not convert, decided
//! equality compares the two addresses whole: the congruence closure
//! decides the pair and writes the proof the cast reads. The class is a
//! union of roots and not a class of the closure: a token at `a` covers
//! `at_cell(b, j)` where `at_cell(a, i)` is that address, and no term
//! equal to `at_cell(b, j)` is at `a`.
//!
//! Time: reading an address is O(its steps and the bindings on the way);
//! a relation O(the steps), each a conversion and, where it does not
//! answer, at most eight decided goals of order over two numbers; a class
//! is O(the links of its locals), each a lookup.

use luminus_kernel::{AddressStep, Local, Value};
use luminus_syntax::Node;

use crate::elaboration::{Elab, Elaborator};
use crate::roles::Role;
use crate::shapes::Stands;
use luminus_structures::Set;

/// The key the tokens of the scope are kept under: the local an address
/// starts from; for one whose address starts from a part of a loop's head
/// not decided, none, which a search at any address reads (`Waiting`);
/// or, for a token whose address starts from no local or that has none,
/// its head.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum Root {
    Local(Local),
    /// The root is a part of a loop's head: what it is, a search at an
    /// address reads where it stands, which keeps it (`heads.rs`), and no
    /// other step does.
    Waiting,
    Head(crate::tokens::Head),
}

/// A step below an address, as the kernel reads it (`AddressStep`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum Step {
    /// The cell of a field of the record of a constructor there.
    Field(luminus_kernel::FieldAt),
    /// The cell at an index of the array there.
    Cell(Value),
    /// The cells of the array there from one, of a count.
    Range { from: Value, count: Value },
    /// The cell of a some-type there, viewed at the values of the
    /// binders it leaves out: the same cell.
    View(luminus_kernel::Arguments),
    /// The first bytes of the cell there seen as a cell of this type,
    /// no larger: its bytes, a cell over bytes, a narrower cell.
    Retype(Value),
}

/// An address read as the value it starts from and its steps, outermost
/// first.
#[derive(Clone)]
pub(crate) struct Address {
    pub(crate) root: Value,
    pub(crate) steps: Vec<Step>,
    /// Whether two retypes in a row were read as one, the last
    /// (`retype_retype`, a law decided equality reads and conversion
    /// does not): a relation through it is proved, never converts.
    pub(crate) retyped_twice: bool,
}

/// Reads an address: through what it is bound to, then each step taken
/// off, until what is left is no step; a root an equation of the scope
/// defines as an address below another root is read as that address.
/// O(the steps, and the equations of each root with a side that is it).
pub(crate) fn read(check: &mut Elaborator<'_>, address: Value) -> Elab<Address> {
    let mut seen: Set<Value> = Set::default();
    let mut read = steps_off(check, address)?;
    let mut steps = Vec::new();
    let mut retyped_twice = false;
    loop {
        retyped_twice |= read.retyped_twice;
        steps.extend(read.steps.iter().rev());
        // As `index` gives `Equal(cell, at_cell(at, i))`. Each root is
        // read so once.
        if !seen.insert(read.root) {
            break;
        }
        let Some(defined) = defined_below(check, (read.written, read.root))? else {
            break;
        };
        read = steps_off(check, defined)?;
    }
    steps.reverse();
    Ok(Address {
        root: read.root,
        steps: merged(check, steps)?,
        retyped_twice,
    })
}

/// The steps of an address with each range under a range, and each cell
/// under a range, made one step by the laws of addresses
/// (`language/memory.md`, At an index): an offset of an offset is one
/// offset, `at_offset(at_offset(a, i), j)` is `at_offset(a, i + j)`,
/// and the cell of an offset range is the shifted cell. So a piece has
/// one window below the array it was cut from, however many cuts made
/// it. O(the steps).
fn merged(check: &mut Elaborator<'_>, steps: Vec<Step>) -> Elab<Vec<Step>> {
    let mut out: Vec<Step> = Vec::with_capacity(steps.len());
    for step in steps {
        let below = match (out.last(), step) {
            (Some(&Step::Range { from: outer, .. }), Step::Range { from, count }) => {
                Some(Step::Range {
                    from: sum(check, outer, from)?,
                    count,
                })
            }
            (Some(&Step::Range { from: outer, .. }), Step::Cell(index)) => {
                Some(Step::Cell(sum(check, outer, index)?))
            }
            _ => None,
        };
        match below {
            Some(below) => {
                out.pop();
                out.push(below);
            }
            None => out.push(step),
        }
    }
    Ok(out)
}

/// The sum of two numbers, either alone where the other computes to 0.
pub(crate) fn sum(check: &mut Elaborator<'_>, one: Value, other: Value) -> Elab<Value> {
    if is_zero(check, other)? {
        return Ok(one);
    }
    if is_zero(check, one)? {
        return Ok(other);
    }
    crate::contents::library_value(check, Role::NaturalSum, &[one, other])?
        .ok_or_else(|| luminus_kernel::Wrong::Malformed.into())
}

/// `high` less `low`, 0 where the two convert.
pub(crate) fn difference(
    check: &mut Elaborator<'_>,
    node: Node,
    high: Value,
    low: Value,
) -> Elab<Value> {
    let mut numbers = Numbers {
        check,
        node,
        why: String::new(),
        stopped: None,
    };
    numbers.difference(high, low)
}

/// Whether `low <= high` is proved where the search stands, or `low <
/// high` where `strict`; where it is not, what the arithmetic found
/// against it.
pub(crate) fn proved_order(
    check: &mut Elaborator<'_>,
    node: Node,
    (low, high): (Value, Value),
    strict: bool,
) -> Elab<Result<(), String>> {
    let mut numbers = Numbers {
        check,
        node,
        why: String::new(),
        stopped: None,
    };
    let proved = match strict {
        true => numbers.below(low, high)?,
        false => numbers.at_most(low, high)?,
    };
    Ok(if proved { Ok(()) } else { Err(numbers.why) })
}

/// Whether a number computes to 0.
pub(crate) fn is_zero(check: &mut Elaborator<'_>, number: Value) -> Elab<bool> {
    Ok(check
        .closed_natural(number)?
        .is_some_and(|words| words.iter().all(|&word| word == 0)))
}

/// Whether two numbers are the same, by conversion or by decided
/// arithmetic where the search stands.
pub(crate) fn same_number(
    check: &mut Elaborator<'_>,
    node: Node,
    one: Value,
    other: Value,
) -> Elab<bool> {
    let mut numbers = Numbers {
        check,
        node,
        why: String::new(),
        stopped: None,
    };
    Ok(numbers.same(one, other)?.is_some())
}

/// An address with its steps taken off: what is left, as written and as
/// it reads, and the steps, outermost first.
struct SteppedOff {
    written: Value,
    root: Value,
    steps: Vec<Step>,
    retyped_twice: bool,
}

/// The steps of an address taken off, through what it is bound to: the
/// equations of the scope are kept by their sides as written, a local
/// bound to the root. O(the steps).
fn steps_off(check: &mut Elaborator<'_>, address: Value) -> Elab<SteppedOff> {
    let mut steps = Vec::new();
    let mut written = address;
    let mut at = check.read_through(address)?;
    let mut retyped_twice = false;
    while let Some((of, step)) = check.address_step(at)? {
        let step = match step {
            AddressStep::Field(field) => Step::Field(field),
            AddressStep::Cell { index } => Step::Cell(index),
            AddressStep::Range { from, count } => Step::Range { from, count },
            AddressStep::View { values } => Step::View(values),
            AddressStep::Retype { to } => Step::Retype(to),
        };
        // A retype of a retype is the outer one alone (`retype_retype`).
        if matches!(step, Step::Retype(_)) && matches!(steps.last(), Some(Step::Retype(_))) {
            retyped_twice = true;
        } else {
            steps.push(step);
        }
        (written, at) = (of, check.read_through(of)?);
    }
    steps.reverse();
    Ok(SteppedOff {
        written,
        root: at,
        steps,
        retyped_twice,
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
    Stopped(luminus_kernel::Budget),
}

/// How the address `held` of a token stands to the address `asked`:
/// by the roots, by conversion, then step by step from the root, each
/// pair of steps by `step_relation`. O(the steps).
pub(crate) fn relation(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: &Address,
    held: &Address,
) -> Elab<Relation> {
    if !check.converts_as_it_stands(asked.root, held.root)? {
        return Ok(Relation::Other);
    }
    let common = asked.steps.len().min(held.steps.len());
    let mut proved = false;
    for place in 0..common {
        // What the decisions log stands nowhere: only the answer is read.
        let (asked_step, held_step) = (asked.steps[place], held.steps[place]);
        if step_converts(check, Stands::WhereTheStepStands, asked_step, held_step)? {
            continue;
        }
        match check.aside(|check| step_relation(check, node, asked_step, held_step))? {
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
            other => return Ok(other),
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

/// Whether two addresses are one as they are written, the `Same` of
/// `relation`: the roots convert, each step converts with the step at its
/// place (`step_converts`), they have as many steps, and neither was read
/// through a law conversion does not read (`retyped_twice`). It asks the
/// arithmetic nothing, so a reader that wants no more than the address
/// itself decides no goal: the facts of tokens, which the arithmetic
/// states as it reads a goal, read the tokens at an address through it
/// (`tokens::at_address`), and a question that would ask itself is not
/// written. Read where `stands` says (`converts`). O(the steps), a
/// conversion each.
pub(crate) fn same(
    check: &mut Elaborator<'_>,
    stands: Stands,
    asked: &Address,
    held: &Address,
) -> Elab<bool> {
    if asked.retyped_twice || held.retyped_twice || asked.steps.len() != held.steps.len() {
        return Ok(false);
    }
    if !converts(check, stands, asked.root, held.root)? {
        return Ok(false);
    }
    for (&asked_step, &held_step) in asked.steps.iter().zip(&held.steps) {
        if !step_converts(check, stands, asked_step, held_step)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether two values of an address convert, read where `stands` says
/// (`shapes.rs`): where the step stands through the door of a loop's
/// head, which keeps a part the answer rests on; as it stands with a part
/// not decided yet counted as differing, for a reader whose "no" proves
/// less and keeps nothing, as a fact of tokens is (`token_facts.rs`).
fn converts(check: &mut Elaborator<'_>, stands: Stands, one: Value, other: Value) -> Elab<bool> {
    match stands {
        Stands::WhereTheStepStands => check.converts_as_it_stands(one, other),
        Stands::AsItStands => check.converts_with_parts_open(one, other),
    }
}

/// Whether two steps at one place are the same step: a field by its
/// number and constructor, a cell, a range, a view and a cell at another
/// type by conversion of what each holds (`converts`). The one reading of
/// two steps the same; `step_relation` is asked only of two that are not.
fn step_converts(
    check: &mut Elaborator<'_>,
    stands: Stands,
    asked: Step,
    held: Step,
) -> Elab<bool> {
    Ok(match (asked, held) {
        (Step::Field(asked), Step::Field(held)) => asked == held,
        (Step::Cell(asked), Step::Cell(held)) | (Step::Retype(asked), Step::Retype(held)) => {
            converts(check, stands, asked, held)?
        }
        (
            Step::Range {
                from: asked_from,
                count: asked_count,
            },
            Step::Range {
                from: held_from,
                count: held_count,
            },
        ) => {
            converts(check, stands, asked_from, held_from)?
                && converts(check, stands, asked_count, held_count)?
        }
        (Step::View(asked), Step::View(held)) => {
            if asked.count() != held.count() {
                return Err(luminus_kernel::Wrong::Malformed.into());
            }
            for position in 0..asked.count() {
                let one = check.argument_at(asked, position)?;
                let other = check.argument_at(held, position)?;
                if !converts(check, stands, one, other)? {
                    return Ok(false);
                }
            }
            true
        }
        _ => false,
    })
}

/// How the step `held` of a token stands to the step `asked` at the
/// same place below one address: `Same`, `Equal`, `Inside` with the
/// step that cuts the token down to what is asked, `Covers`, `Apart`,
/// `Overlap`, `Doubt` or `Stopped`. A field by its number; a cell or a
/// range by conversion, then by decided arithmetic over the starts and
/// the counts. At most eight decided goals.
fn step_relation(
    check: &mut Elaborator<'_>,
    node: Node,
    asked: Step,
    held: Step,
) -> Elab<Relation> {
    let (asked_from, asked_count, asked_cell) = match asked {
        Step::View(asked) => return view_relation(check, asked, held),
        Step::Retype(asked) => return retype_relation(check, asked, held),
        Step::Field(asked) => {
            return Ok(match held {
                Step::Field(held) if held == asked => Relation::Same,
                Step::Field(held) if held.constructor == asked.constructor => Relation::Apart,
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
                _ => Relation::Doubt("a field and a cell of one address".to_string()),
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
    Ok(match numbers.stopped() {
        Some(budget) => Relation::Stopped(budget),
        None => Relation::Doubt(numbers.why),
    })
}

/// How a view held stands to a view asked of one cell: the same where
/// their values convert, one by one. Two views of one cell at other
/// values hold the same cell at two types, which neither proves apart.
/// O(the values).
fn view_relation(
    check: &mut Elaborator<'_>,
    asked: luminus_kernel::Arguments,
    held: Step,
) -> Elab<Relation> {
    let Step::View(held) = held else {
        return Ok(Relation::Doubt("a view and a step of one cell".to_string()));
    };
    if asked.count() != held.count() {
        return Err(luminus_kernel::Wrong::Malformed.into());
    }
    for position in 0..asked.count() {
        let one = check.argument_at(asked, position)?;
        let other = check.argument_at(held, position)?;
        if !check.converts_as_it_stands(one, other)? {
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
fn retype_relation(check: &mut Elaborator<'_>, asked: Value, held: Step) -> Elab<Relation> {
    let Step::Retype(held) = held else {
        return Ok(Relation::Doubt(
            "a cell seen at another type and a step inside it".to_string(),
        ));
    };
    if check.converts_as_it_stands(asked, held)? {
        return Ok(Relation::Same);
    }
    Ok(match crate::arrays::bytes_count(check, held)? {
        Some(_) => Relation::Inside(vec![Step::Retype(asked)]),
        None => Relation::Doubt("one cell seen at two types".to_string()),
    })
}

/// The decided goals over the numbers of two steps, asked where the
/// search stands: what they found against a goal not proved, and the
/// budget that stopped one.
struct Numbers<'c, 's> {
    check: &'c mut Elaborator<'s>,
    node: Node,
    why: String,
    stopped: Option<luminus_kernel::Budget>,
}

impl Numbers<'_, '_> {
    /// Whether two numbers are the same: by conversion, `Some(true)`;
    /// proved by decided equality, `Some(false)`; none where not proved.
    fn same(&mut self, one: Value, other: Value) -> Elab<Option<bool>> {
        if self.check.converts_as_it_stands(one, other)? {
            return Ok(Some(true));
        }
        if self.closed_order(one, other)?.is_some() {
            return Ok(None);
        }
        let Some(natural) = crate::contents::library_value(self.check, Role::Natural, &[])? else {
            return Ok(None);
        };
        let node = crate::elaboration::node(self.node);
        let Some(goal) = crate::casts::equation_goal(self.check, node, [natural, one, other])?
        else {
            return Ok(None);
        };
        Ok(self.proved(goal)?.then_some(false))
    }

    /// Whether `low <= high` is proved.
    fn at_most(&mut self, low: Value, high: Value) -> Elab<bool> {
        if self.check.converts_as_it_stands(low, high)? {
            return Ok(true);
        }
        if let Some(order) = self.closed_order(low, high)? {
            return Ok(order.is_le());
        }
        self.order(Role::NaturalLessOrEqual, low, high)
    }

    /// Whether `low < high` is proved.
    fn below(&mut self, low: Value, high: Value) -> Elab<bool> {
        if let Some(order) = self.closed_order(low, high)? {
            return Ok(order.is_lt());
        }
        self.order(Role::NaturalLess, low, high)
    }

    /// How two closed numbers are ordered, by their values: no proof is
    /// asked of them, so a scope that contradicts, where every goal is
    /// proved, orders them as any other does. None where either is open.
    fn closed_order(&mut self, one: Value, other: Value) -> Elab<Option<std::cmp::Ordering>> {
        let (Some(one), Some(other)) = (
            self.check.closed_natural(one)?,
            self.check.closed_natural(other)?,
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

    fn order(&mut self, role: Role, low: Value, high: Value) -> Elab<bool> {
        match crate::contents::library_value(self.check, role, &[low, high])? {
            Some(goal) => self.proved(goal),
            None => Ok(false),
        }
    }

    /// Whether a goal is proved where the search stands; what was found
    /// against it, and a budget that stopped it, kept.
    fn proved(&mut self, goal: Value) -> Elab<bool> {
        Ok(match crate::tokens::prove(self.check, self.node, goal)? {
            crate::tokens::Proved::Yes(_) => true,
            crate::tokens::Proved::No(why) => {
                if self.why.is_empty() {
                    self.why = why;
                }
                false
            }
            crate::tokens::Proved::Stopped(budget) => {
                self.stopped.get_or_insert(budget);
                false
            }
            crate::tokens::Proved::Waits(_) => false,
        })
    }

    fn stopped(&self) -> Option<luminus_kernel::Budget> {
        self.stopped
    }

    fn one(&mut self) -> Elab<Value> {
        crate::arrays::natural_value(self.check, self.node, &[1])
    }

    fn sum(&mut self, one: Value, other: Value) -> Elab<Value> {
        sum(self.check, one, other)
    }

    /// `high` less `low`: 0 where the two convert, so that a token cut
    /// down to its own start is cut at no offset.
    fn difference(&mut self, high: Value, low: Value) -> Elab<Value> {
        if self.check.converts_as_it_stands(high, low)? {
            return crate::arrays::natural_value(self.check, self.node, &[]);
        }
        crate::contents::library_value(self.check, Role::TruncatedDifference, &[high, low])?
            .ok_or_else(|| luminus_kernel::Wrong::Malformed.into())
    }
}
/// Whether an address is the one `target` reads as, each step by
/// conversion where the step stands (`same`).
pub(crate) fn is_at(check: &mut Elaborator<'_>, address: Value, target: &Address) -> Elab<bool> {
    let read = read(check, address)?;
    same(check, Stands::WhereTheStepStands, target, &read)
}

/// The address an equation of addresses in scope gives `root`, where
/// its other side is an address with steps below another root; none
/// where none does. O(the equations with a side `root`).
fn defined_below(
    check: &mut Elaborator<'_>,
    (written, root): (Value, Value),
) -> Elab<Option<Value>> {
    for (_, type_) in crate::unify::equations_of_sides(check, (written, root))? {
        if !matches!(
            check.known_head(type_)?,
            Some(luminus_terms::Known::Equal { .. })
        ) {
            continue;
        }
        let Some((_, Some(arguments))) =
            crate::shapes::called(check, crate::shapes::Stands::WhereTheStepStands, type_)?
        else {
            continue;
        };
        if arguments.count() != 3 || !is_address_type(check, check.argument_at(arguments, 0)?)? {
            continue;
        }
        let (left, right) = (
            check.argument_at(arguments, 1)?,
            check.argument_at(arguments, 2)?,
        );
        let other = if check.converts_as_it_stands(left, root)? {
            right
        } else if check.converts_as_it_stands(right, root)? {
            left
        } else {
            continue;
        };
        let read = steps_off(check, other)?;
        if !read.steps.is_empty() && !check.converts_as_it_stands(read.root, root)? {
            return Ok(Some(other));
        }
    }
    Ok(None)
}

/// The root as the address is written, no link read: the key the tokens
/// of the scope are kept under, and what a link is made from.
pub(crate) fn root(check: &mut Elaborator<'_>, address: Value) -> Elab<Value> {
    Ok(steps_off(check, address)?.root)
}

/// The key of a token of the head `head` whose address is `address`, or
/// that has none.
pub(crate) fn key(
    check: &mut Elaborator<'_>,
    head: &crate::tokens::Head,
    address: Option<Value>,
) -> Elab<Root> {
    let Some(address) = address else {
        return Ok(Root::Head(head.clone()));
    };
    // A token is kept by the root as it stands: keeping it reads nothing
    // of a part of a loop's head, so the part stays open to the decision
    // until a search at an address compares with it.
    let root = root(check, address)?;
    Ok(match root {
        Value::Local(local) => Root::Local(local),
        _ => match crate::heads::waiting_on_part(check, root)? {
            Some(_) => Root::Waiting,
            None => Root::Head(head.clone()),
        },
    })
}

/// A link an equation of the scope makes: `defined` is an address whose
/// root is the local `root`.
#[derive(Clone, Copy)]
pub(crate) struct Link {
    pub(crate) defined: Local,
    pub(crate) root: Local,
}

/// The link an equation of two addresses makes, where one side is a
/// local and the other starts from a local; none otherwise.
pub(crate) fn link(check: &mut Elaborator<'_>, left: Value, right: Value) -> Elab<Option<Link>> {
    let (left, right) = (root(check, left)?, root(check, right)?);
    let order =
        |check: &Elaborator<'_>, local: Local| check.elaboration.locals.get(&local).copied();
    Ok(match (left, right) {
        (Value::Local(one), Value::Local(other)) if one != other => {
            // Of two locals, the one bound later is defined.
            let (defined, root) = if order(check, one) > order(check, other) {
                (one, other)
            } else {
                (other, one)
            };
            Some(Link { defined, root })
        }
        _ => None,
    })
}

/// The roots whose tokens a request at an address starting from `root`
/// reads: the root its links lead up to, then every local the links
/// define under that one, each once.
pub(crate) fn class(check: &mut Elaborator<'_>, root: Local) -> Elab<Vec<Local>> {
    let mut seen: Set<Local> = Set::default();
    seen.insert(root);
    let mut top = root;
    while let Some(up) = crate::unify::defined_by(check, top)?
        .into_iter()
        .find(|link| !seen.contains(&link.root))
    {
        top = up.root;
        seen.insert(top);
    }
    let mut class = vec![top];
    let mut reached: Set<Local> = Set::default();
    reached.insert(top);
    let mut at = 0;
    while at < class.len() {
        let under = class[at];
        at += 1;
        for link in crate::unify::defined_under(check, under)? {
            if reached.insert(link.defined) {
                class.push(link.defined);
            }
        }
    }
    Ok(class)
}

/// Whether a type is `Pointer(T)` of the module of memory, at its weak
/// head: the one reader of whether a type is an address.
pub(crate) fn is_address_type(check: &mut Elaborator<'_>, type_: Value) -> Elab<bool> {
    let Some((of, _)) =
        crate::shapes::called(check, crate::shapes::Stands::WhereTheStepStands, type_)?
    else {
        return Ok(false);
    };
    Ok(of.block.is_some_and(|block| {
        crate::operators::plays(check, block, of.member, crate::roles::Role::Pointer)
    }))
}
