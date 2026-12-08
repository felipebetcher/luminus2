//! An address as a root and its steps (`language/tokens.md`, Cutting and
//! mending): the one place where the search tells two addresses apart.
//!
//! **The steps.** A step is read by the rules' one reader
//! (`luminus_rules`, `cells.rs`, `address_step`): the address of a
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
//!   (`luminus_checker_tokens`, `relation.rs`, `step_relation`): a field by its number and its constructor, where
//!   two constructors' fields are in doubt; a cell or a range by
//!   decided arithmetic over its start and its count, conversion first and
//!   two closed numbers by their values, which a scope that contradicts
//!   does not change,
//!   as VeriFast decides which chunk of an array a request falls in and
//!   Viper's quantified permissions leave containment to the solver;
//! - its cut (`luminus_checker_tokens`, `address.rs`, `cut_down`; a range and a cell in
//!   `luminus_checker_tokens`, `sliced.rs`), and
//! - its mend (`luminus_checker_tokens`, `mend.rs`; a cell at another type in
//!   `luminus_checker_tokens`, `reinterpreted.rs`; a range and a cell in `luminus_checker_tokens`, `sliced.rs`,
//!   in order of address).
//!
//! A range under a range is read as one range, and a cell under a range
//! as one cell, by the laws of addresses (`memory.md`, At an index):
//! `at_offset(at_offset(a, i), j)` is `at_offset(a, i + j)`. So a piece
//! has one window below the array it came from, however many cuts made
//! it (`merged`).
//!
//! A field step is cut and mended by a rule, since the
//! pieces are the record's fields, a tuple no declaration states for
//! every record: the cut of an access with its shell, or of a token
//! through its former's instance of `Divisible`. A range and a cell are
//! moves of the library, calls through the instance of a trait at the
//! token's former (`luminus_checker_tokens`, `moves.rs`, `moved_through`), whose types a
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
//! the class, through one reader (`luminus_checker_tokens`, `request.rs`, `of_class`), and
//! compares each token by `relation` (`luminus_checker_tokens`, `address.rs`, `at_address`):
//! the root as written is a key and no answer. Where two roots do not
//! convert, they are apart where the rules read them as two allocations
//! (`luminus_rules_conversion`, `addresses.rs`, The allocation), whatever their
//! types; otherwise decided equality compares the two addresses whole:
//! the congruence closure decides the pair and writes the proof the cast
//! reads. The class is a
//! union of roots and not a class of the closure: a token at `a` covers
//! `at_cell(b, j)` where `at_cell(a, i)` is that address, and no term
//! equal to `at_cell(b, j)` is at `a`.
//!
//! Time: reading an address is O(its steps and the bindings on the way);
//! a relation O(the steps), each a conversion and, where it does not
//! answer, at most eight decided goals of order over two numbers; a class
//! is O(the links of its locals), each a lookup.

use luminus_rules::HoldsConverting;
use luminus_rules::ValueForm;
use luminus_rules::{AddressStep, Local, Value};

use crate::view::Asking;
use luminus_checker_state::checker::Stopping;
use luminus_names::role_table::Role;
use luminus_structures::Set;

/// The key the tokens of the scope are kept under: the local an address
/// starts from; for one whose address starts from a part of a loop's head
/// not decided, none, which a search at any address reads (`PartOfAHead`);
/// or, for a token whose address starts from no local or that has none,
/// its head.
#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Root {
    Local(Local),
    /// The root is a part of a loop's head: what it is, a search at an
    /// address reads where it stands, which keeps it (`heads.rs`), and no
    /// other step does.
    PartOfAHead,
    Head(crate::token_requests::Head),
}

/// A step below an address, as the rules read it (`AddressStep`).
#[derive(Clone, Copy, Debug)]
pub enum Step {
    /// The cell of a field of the record of a constructor there.
    Field(luminus_rules::FieldAt),
    /// The cell at an index of the array there.
    Cell(Value),
    /// The cells of the array there from one, of a count.
    Range { from: Value, count: Value },
    /// The cell of a some-type there, viewed at the values of the
    /// binders it leaves out: the same cell.
    View(luminus_rules::Arguments),
    /// The first bytes of the cell there seen as a cell of this type,
    /// no larger: its bytes, a cell over bytes, a narrower cell.
    Retype(Value),
}

/// An address read as the value it starts from and its steps, outermost
/// first.
#[derive(Clone)]
pub struct Address {
    pub root: Value,
    pub steps: Vec<Step>,
    /// Whether two retypes in a row were read as one, the last
    /// (`retype_retype`, a law decided equality reads and conversion
    /// does not): a relation through it is proved, never converts.
    pub retyped_twice: bool,
}

/// Reads an address: through what it is bound to, then each step taken
/// off, until what is left is no step; a root an equation of the scope
/// defines as an address below another root is read as that address.
/// O(the steps, and the equations of each root with a side that is it).
pub fn read(check: &mut Asking<'_, '_>, address: Value) -> Stopping<Address> {
    let mut seen: Set<Value> = Set::default();
    let mut read = steps_off(&mut check.checker.rules, address)?;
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
        read = steps_off(&mut check.checker.rules, defined)?;
    }
    steps.reverse();
    Ok(Address {
        root: read.root,
        steps: merged(check, steps)?,
        retyped_twice,
    })
}

/// An address read again where its root has gained steps: a part of a
/// loop's head, kept since the address was read, is the value it was
/// kept to, an address of its own (`heads.rs`, A step that cannot wait).
/// The root read so, then the steps it gained, then those the address
/// had, merged. None where the root gains none. O(1) for a root that is
/// a local; otherwise as `read` of the root.
pub fn read_again(check: &mut Asking<'_, '_>, address: &Address) -> Stopping<Option<Address>> {
    if steps_off(&mut check.checker.rules, address.root)?
        .steps
        .is_empty()
    {
        return Ok(None);
    }
    let root = read(check, address.root)?;
    let mut steps = root.steps;
    steps.extend_from_slice(&address.steps);
    Ok(Some(Address {
        root: root.root,
        steps: merged(check, steps)?,
        retyped_twice: root.retyped_twice || address.retyped_twice,
    }))
}

/// The steps of an address with each range under a range, and each cell
/// under a range, made one step by the laws of addresses
/// (`language/memory.md`, At an index): an offset of an offset is one
/// offset, `at_offset(at_offset(a, i), j)` is `at_offset(a, i + j)`,
/// and the cell of an offset range is the shifted cell. So a piece has
/// one window below the array it was cut from, however many cuts made
/// it. O(the steps).
fn merged(check: &mut Asking<'_, '_>, steps: Vec<Step>) -> Stopping<Vec<Step>> {
    let mut out: Vec<Step> = Vec::with_capacity(steps.len());
    for step in steps {
        let below = match (out.last(), step) {
            // The law of two offsets reads `natural_sum`: where the run
            // plays none, no two steps are one by it.
            (Some(&Step::Range { from: outer, .. }), Step::Range { from, count }) => {
                match check.checker.members.offered(Role::NaturalSum) {
                    Some(natural_sum) => Some(Step::Range {
                        from: sum(check, natural_sum, outer, from)?,
                        count,
                    }),
                    None => None,
                }
            }
            (Some(&Step::Range { from: outer, .. }), Step::Cell(index)) => {
                match check.checker.members.offered(Role::NaturalSum) {
                    Some(natural_sum) => Some(Step::Cell(sum(check, natural_sum, outer, index)?)),
                    None => None,
                }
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

/// The sum of two numbers by the member that plays `natural_sum`, either
/// alone where the other computes to 0.
pub fn sum<'s>(
    check: &mut Asking<'_, 's>,
    natural_sum: luminus_checker_state::roles::Played<'s>,
    one: Value,
    other: Value,
) -> Stopping<Value> {
    if is_zero(&mut check.checker.rules, other)? {
        return Ok(one);
    }
    if is_zero(&mut check.checker.rules, one)? {
        return Ok(other);
    }
    crate::library::applied(check, natural_sum, &[one, other])
}

/// Whether a number computes to 0.
pub fn is_zero(rules: &mut luminus_rules::Check<'_>, number: Value) -> Stopping<bool> {
    Ok(rules
        .converting()
        .closed_natural(number)?
        .is_some_and(|words| words.iter().all(|&word| word == 0)))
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
fn steps_off(check: &mut luminus_rules::Check<'_>, address: Value) -> Stopping<SteppedOff> {
    let mut steps = Vec::new();
    let mut written = address;
    let mut at = check.converting().read_through(address)?;
    let mut retyped_twice = false;
    while let Some((of, step)) = check.converting().address_step(at)? {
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
        (written, at) = (of, check.converting().read_through(of)?);
    }
    steps.reverse();
    Ok(SteppedOff {
        written,
        root: at,
        steps,
        retyped_twice,
    })
}

/// The address an equation of addresses in scope gives `root`, where
/// its other side is an address with steps below another root; none
/// where none does. O(the equations with a side `root`).
fn defined_below(
    check: &mut Asking<'_, '_>,
    (written, root): (Value, Value),
) -> Stopping<Option<Value>> {
    for (_, type_) in crate::unify::equations_of_sides(check, (written, root))? {
        if !matches!(
            check.checker.rules.converting().known_head(type_)?,
            Some(luminus_rules::terms::Known::Equal { .. })
        ) {
            continue;
        }
        let Some((_, Some(arguments))) =
            crate::shapes::called(check, crate::shapes::Stands::WhereTheStepStands, type_)?
        else {
            continue;
        };
        if arguments.count() != 3 {
            continue;
        }
        let first = check.checker.rules.converting().argument_at(arguments, 0)?;
        if !is_address_type(check, first)? {
            continue;
        }
        let (left, right) = (
            check.checker.rules.converting().argument_at(arguments, 1)?,
            check.checker.rules.converting().argument_at(arguments, 2)?,
        );
        let other = if check.converts_where_it_stands(left, root)? {
            right
        } else if check.converts_where_it_stands(right, root)? {
            left
        } else {
            continue;
        };
        let read = steps_off(&mut check.checker.rules, other)?;
        if !read.steps.is_empty() && !check.converts_where_it_stands(read.root, root)? {
            return Ok(Some(other));
        }
    }
    Ok(None)
}

/// The root as the address is written, no link read: the key the tokens
/// of the scope are kept under, and what a link is made from.
pub fn root(check: &mut luminus_rules::Check<'_>, address: Value) -> Stopping<Value> {
    Ok(steps_off(&mut *check, address)?.root)
}

/// The key of a token of the head `head` whose address is `address`, or
/// that has none.
pub fn key(
    check: &mut Asking<'_, '_>,
    head: &crate::token_requests::Head,
    address: Option<Value>,
) -> Stopping<Root> {
    let Some(address) = address else {
        return Ok(Root::Head(head.clone()));
    };
    // A token is kept by the root as it stands: keeping it reads nothing
    // of a part of a loop's head, so the part stays open to the decision
    // until a search at an address compares with it.
    let root = root(&mut check.checker.rules, address)?;
    Ok(match root.as_it_stands_or_fault()?.local() {
        Some(local) => Root::Local(local),
        None => match check.checker.rules.converting().waits_on(root)? {
            Some(unknown) if crate::heads::waiting_part(check.asking, unknown) => Root::PartOfAHead,
            _ => Root::Head(head.clone()),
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
pub(crate) fn link(
    check: &mut Asking<'_, '_>,
    left: Value,
    right: Value,
) -> Stopping<Option<Link>> {
    let (left, right) = (
        root(&mut check.checker.rules, left)?,
        root(&mut check.checker.rules, right)?,
    );
    let order =
        |check: &Asking<'_, '_>, local: Local| check.checker.scope.locals().get(&local).copied();
    Ok(
        match (
            left.as_it_stands_or_fault()?,
            right.as_it_stands_or_fault()?,
        ) {
            (ValueForm::Local(one), ValueForm::Local(other)) if one != other => {
                // Of two locals, the one bound later is defined.
                let (defined, root) = if order(check, one) > order(check, other) {
                    (one, other)
                } else {
                    (other, one)
                };
                Some(Link { defined, root })
            }
            _ => None,
        },
    )
}

/// The roots whose tokens a request at an address starting from `root`
/// reads: the root its links lead up to, then every local the links
/// define under that one, each once.
pub fn class(check: &mut Asking<'_, '_>, root: Local) -> Stopping<Vec<Local>> {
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
pub fn is_address_type(check: &mut Asking<'_, '_>, type_: Value) -> Stopping<bool> {
    let Some((of, _)) =
        crate::shapes::called(check, crate::shapes::Stands::WhereTheStepStands, type_)?
    else {
        return Ok(false);
    };
    Ok(luminus_checker_state::roles::plays(
        check.checker,
        of.block,
        of.member,
        luminus_names::role_table::Role::Pointer,
    ))
}
