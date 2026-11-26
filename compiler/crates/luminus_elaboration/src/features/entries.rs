//! The entries of a call over the binders of its callee
//! (`language/syntax.md`, Application): what a call, a constructor and a
//! tuple write, each argument a hole.
//!
//! - **The binders** are those of the callee's type: the form asks the
//!   checker's `Infer` of the callee where nothing runs, and reads the
//!   function type it answers with `Final` where it waits on a hole. A
//!   tuple's are those of the tuple type it is of (`features/tuples.rs`):
//!   either is the checker's `CalleeBinders`.
//! - **One order.** The entries stand in the order of the declaration and
//!   each is read by its place: one walk over the entries with a cursor
//!   over the binders (`placed`). `name = e` fills the binder of that name,
//!   which stands at or after the cursor; any other entry fills the next
//!   written binder after it. A binder is written where it has no default,
//!   and implicit where it has one. The one entry of a constructor that is
//!   the bare name of one of its fields fills that field. At a counted
//!   callee an entry by place is the bare name of its binder; whether a
//!   constructor or a tuple is counted is the class of what it builds,
//!   read only where an entry by place is not (`Naming::Built`).
//! - **Every binder gets an argument, given or left out.** An entry is a
//!   hole for its node, made where its binder is met, or the hole a tuple
//!   made for it before it read its binders; `_` asks for its binder at
//!   the call, as `= _` would, and leaves it out. A binder left out is a hole that stands for it
//!   (`Stands::LeftOut`), which unification decides where it can; the
//!   checker's question of it refuses where the binder runs. A default
//!   `= e` answers only where nothing else does: an action of the last
//!   stage (`Defaulted`), which requires the hole to be `e` read at the
//!   arguments before it, in a trial that is given up where the hole was
//!   decided otherwise. Before it, the table of instances gives a binder
//!   whose type is at a slot (`table.rs`).
//!
//! - **No entry at all** is the value of a block with no value
//!   (`functions.rs`, `no_value`).
//!
//! The other ways a binder left out is found (tokens, a type's one
//! value, decided holes, the table of instances, a fact in scope, a
//! hypothesis) are stages of their own; where none of them is written, a
//! hole that only one of them would decide stays open.
//!
//! Time: O(the entries and the binders), a name found by a scan of the
//! binders; a hole for each binder, and an action for each default.

use luminus_checker::{
    CalleeBinders, CalleeType, Comparison, EntriesWrong, Scope, Value, Wrong, builds_erased,
    callee_default, callee_type, type_former, value_at,
};
use luminus_names::Role;
use luminus_rules::{
    Acting, Action, Array, Choice, ContentOrder, Datum, Hole, Refusal, Stage, Until, ask, indices,
    known_by, post, require, waits,
};
use luminus_structures::Handle;
use luminus_syntax::{Expression, Node, Statement, Token};
use luminus_terms::{Default, Kind, Term};

use crate::features::names::{is_former, missing_role, role_written};
use crate::features::{At, left_out, part};
use crate::holes::{Binders, Reading, TypeOfHole};
use crate::{Elaborating, Syntax};

/// The stage of a default: the last of the language's ways of finding
/// a binder a call leaves out (`language/syntax.md`, What is left out):
/// tokens, a type's one value, decided holes, the table of instances, a
/// fact in scope, a hypothesis, then the default; after what a branch
/// taught and a value's own type too (`unify.rs`, `TAUGHT`; `roles.rs`,
/// `OWN_TYPE`). Each kind of choice has a stage of its own: the listing
/// refuses two at one.
pub(crate) const DEFAULT: Stage = Stage(10);

/// What the entries are applied to, for whether they are named.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Callee {
    /// A function that runs, is tracked or is run by the checker, or a
    /// constructor or tuple of a type not of class `ghost`: each written
    /// binder is given under its name.
    Counted,
    /// An erased function, a type former, or a constructor or tuple of a
    /// type of class `ghost`: read by place.
    Erased,
}

/// How the entries are read where an entry given by its place is not the
/// bare name of its binder: as the callee says, or as the class of the
/// type its binders build says (`builds_erased`), read only there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Naming {
    Callee(Callee),
    Built,
}

/// What one entry that is a bare name means.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum One {
    /// What it means among others: a call.
    ByPlace,
    /// The field of its name, where there is one: a constructor.
    Field,
}

/// A binder as the entries read it: its name, and whether it is
/// implicit, with a default.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Sign<'t> {
    pub name: Option<&'t str>,
    pub implicit: bool,
}

/// The callee of a call, read: its term and its type, none where its type
/// is no function type, with the names a node says of that type where it
/// is written there (`holes.rs`, `written_type`).
#[derive(Clone, Copy)]
pub(crate) struct Called {
    pub term: Term,
    pub type_: Option<CalleeType>,
    pub said: Option<luminus_checker::Solved>,
}

impl Called {
    /// The binders of the callee's type, named where it is written.
    pub(crate) fn binders(self) -> Option<Binders> {
        let type_ = self.type_?;
        Some(Binders::named_by(type_.binders(), self.said))
    }
}

/// `callee`, a term written for the node of `at` at its scope, with its
/// type: the checker's `Infer` of it where nothing runs, read where it is
/// written (`holes.rs`, `written_type`), whose binders are named there.
#[waits]
pub(crate) fn called<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    callee: Term,
    world: &'w Elaborating<'b>,
) -> Result<Called, Refusal> {
    if of_a_loop(at, callee, world) {
        let wrong = Wrong::Unwritten("a call of a loop that is no end of its body");
        return Err(at.fault(world, wrong));
    }
    let checker = &world.world;
    let asked = checker.asked_at(at.scope, callee);
    // A join point's name is no value, and the checker gives it no type
    // where it is no callee: its type is the scope's (`joins.rs`).
    let found = match joined_at(at, callee, world) {
        Some(index) => checker
            .type_of(asked.context(), index)
            .ok_or_else(|| at.fault(world, Wrong::Malformed))?,
        None => {
            let typed = ask(checker.infer(asked)).await?;
            checker.type_found(typed)
        }
    };
    let read = (at.scope, found);
    let (found, said) = crate::holes::written_type(acting, read, at.place(), world).await?;
    let type_ = callee_type(asked, found, checker).await?;
    Ok(Called {
        term: callee,
        type_,
        said,
    })
}

/// The index of the variable `callee` is where it names a join point of
/// the scope of `at`.
fn joined_at(at: At<'_>, callee: Term, world: &Elaborating<'_>) -> Option<u32> {
    let luminus_terms::Form::Variable(index) = world.world.growing().form(callee) else {
        return None;
    };
    let locals = world.locals(at.locals);
    let level = (locals.len() as u32).checked_sub(index + 1)?;
    match locals.get(level as usize)? {
        crate::holes::Local::Join { .. } => Some(index),
        crate::holes::Local::Value { .. } => None,
    }
}

/// Whether `callee` names the join point of a loop, which is called only at
/// an end of its body (`loops.rs`, `end_form`).
pub(crate) fn of_a_loop(at: At<'_>, callee: Term, world: &Elaborating<'_>) -> bool {
    joined_at(at, callee, world).is_some_and(|index| {
        let locals = world.locals(at.locals);
        let level = locals.len() - 1 - index as usize;
        matches!(locals[level], crate::holes::Local::Join { node, .. }
            if at.statement.kind(node) == luminus_syntax::NodeKind::Loop)
    })
}

/// Whether the constructor `called` is a counted callee: where an entry of
/// `entries` is read by its place, by the class of its type at its
/// declaration; else it does not matter, and it is said erased.
#[waits]
pub(crate) fn built<'w, 'b>(
    at: At<'b>,
    (called, entries): (Called, Array<Node>),
    world: &'w Elaborating<'b>,
) -> Result<Callee, Refusal> {
    let by_place = entries
        .read(world)
        .iter()
        .any(|&entry| at.statement.entry(entry).name.is_none());
    let Some(type_) = called.type_.filter(|_| by_place) else {
        return Ok(Callee::Erased);
    };
    let checker = &world.world;
    let asked = checker.asked_at(at.scope, called.term);
    Ok(
        match builds_erased(asked, type_.binders(), checker).await? {
            true => Callee::Erased,
            false => Callee::Counted,
        },
    )
}

/// What a function of the kind `kind` is as a callee.
pub(crate) fn callee_of_kind(kind: Kind) -> Callee {
    match kind {
        Kind::Erased => Callee::Erased,
        Kind::Runs | Kind::Tracked | Kind::Checked => Callee::Counted,
    }
}

/// What a binder the entries leave out is (`language/syntax.md`, What is
/// left out; Some value of a type).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Leaving {
    /// Found, as at any call.
    Found,
    /// At the former of a `type` written where a type goes: a value
    /// parameter with no default is a field of the some-type the former
    /// makes; any other is found.
    Packed,
}

/// How the entries of the call of `called`, the node of `at`, leave a
/// binder out: packed at the former of a `type` where a type is written,
/// which a node with no type hole stands; else found.
#[waits]
pub(crate) fn leaving<'w, 'b>(
    at: At<'b>,
    called: Called,
    world: &'w Elaborating<'b>,
) -> Result<Leaving, Refusal> {
    if at.type_.is_some() {
        return Ok(Leaving::Found);
    }
    let checker = &world.world;
    let asked = checker.asked_at(at.scope, called.term);
    let value = value_at(asked, called.term, checker).await?;
    let former = type_former(asked, value, checker).await?;
    Ok(
        match former.is_some_and(|former| is_former(former, world)) {
            true => Leaving::Packed,
            false => Leaving::Found,
        },
    )
}

/// What fills a binder of a call: the node of an entry, or a term the
/// elaborator wrote, as the operands of an operator or the holes a tuple
/// made for its entries.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Given {
    Node(Node),
    Term(Term),
}

/// The application of `called` to an argument for each binder of its
/// type, written for the node of `at` (`arguments`). A callee whose type is
/// no function type takes no entry, and is written alone.
#[waits]
pub(crate) fn applied<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (called, entries, reached): (Called, Array<Node>, u32),
    (callee, one, leaving): (Callee, One, Leaving),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let Some(binders) = called.binders() else {
        return match entries.is_empty() {
            true => Ok(called.term),
            false => Err(at.fault(world, Wrong::Entries(EntriesWrong::Count))),
        };
    };
    let filling = (binders, entries, None, reached);
    let naming = (Naming::Callee(callee), one, leaving);
    let arguments = arguments((at, acting), filling, naming, world).await?;
    // The callee's type is a function type: a call of one with no binder
    // is an application with no argument, not the callee.
    let written = world.world.growing();
    Ok(written.application(called.term, arguments.read(world)))
}

/// Terms the elaborator wrote for a call, each with the name of the
/// binder it fills.
pub(crate) type Named = Array<(&'static str, Term)>;

/// The application of `called` to `given`, terms the elaborator wrote for
/// the node of `at`, each with a name: each fills the binder of its name,
/// and else the next binder written, in order, as a call of the function
/// with the names of its operands is placed (`language/tokens.md`,
/// Operators); each binder they do not fill is left out.
#[waits]
pub(crate) fn applied_to<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (called, given): (Called, Named),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    let Some(callee) = called.binders() else {
        return Err(at.fault(world, Wrong::Entries(EntriesWrong::Count)));
    };
    let given = {
        let binders: Vec<_> = callee.each(world).collect();
        let mut filled: Vec<Option<Given>> = vec![None; binders.len()];
        let mut by_place = Vec::new();
        for &(name, term) in given.read(world) {
            match binders.iter().position(|&(_, named)| named == Some(name)) {
                Some(position) if filled[position].is_none() => {
                    filled[position] = Some(Given::Term(term));
                }
                _ => by_place.push(term),
            }
        }
        let mut by_place = by_place.into_iter();
        for (slot, (binder, _)) in filled.iter_mut().zip(&binders) {
            if slot.is_none() && binder.default == Default::Written {
                *slot = by_place.next().map(Given::Term);
            }
        }
        if by_place.next().is_some() {
            return Err(at.fault(world, Wrong::Entries(EntriesWrong::Count)));
        }
        Array::of(filled, world)
    };
    let written = (callee, given, Leaving::Found);
    let arguments = arguments_written((at, acting), written, world).await?;
    Ok(checker
        .growing()
        .application(called.term, arguments.read(world)))
}

/// The hole of an entry's value, and its mention where the node stands.
pub(crate) type EntryHole = (Hole, Term);

/// A hole for the value of each of `entries`, of the node of `at`, where
/// it stands, of a type hole of the sort written at the entry, where a
/// tuple that makes its own type writes it (`features/tuples.rs`); none for
/// `_`, which asks for its binder at the call, as `= _` would.
#[waits]
pub(crate) fn entry_holes<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    entries: Array<Node>,
    world: &'w Elaborating<'b>,
) -> Result<Array<Option<EntryHole>>, Refusal> {
    let mut holes = Array::new();
    for index in indices(0..entries.len()) {
        let entry = entries.read(world)[index];
        let value = at.statement.entry(entry).value;
        let hole = match at.statement.expression(value) {
            Expression::Hole => None,
            _ => {
                let sorted = TypeOfHole::Sorted(crate::holes::place_of(at.index, entry));
                let typed = (at.scope, at.locals, sorted);
                Some(part((at, acting), (value, Reading::Value), typed, world).await?)
            }
        };
        holes = holes.with(hole, world);
    }
    Ok(holes)
}

/// An argument for each of `binders`, written for the node of `at`: the
/// `entries` of the node fill the binders from the one at `reached` on,
/// read as `naming` and `one` say, and each binder they do not fill, the
/// ones before `reached` among them, is left out. The value of each entry
/// is a hole made where its binder is met, in the order of the binders, or
/// the hole `holes` made for it before the binders were read.
#[waits]
pub(crate) fn arguments<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (binders, entries, holes, reached): (
        Binders,
        Array<Node>,
        Option<Array<Option<EntryHole>>>,
        u32,
    ),
    (naming, one, leaving): (Naming, One, Leaving),
    world: &'w Elaborating<'b>,
) -> Result<Array<Term>, Refusal> {
    // The entry of each binder the entries reach, read before the holes
    // are made.
    let (filled, unnamed) = {
        let signs: Vec<Sign<'_>> = binders
            .each(world)
            .skip(reached as usize)
            .map(|(binder, name)| Sign {
                name,
                implicit: binder.default != Default::Written,
            })
            .collect();
        let Placing { filled, unnamed } =
            placing(at, entries.read(world), &signs, one).map_err(|(wrong, place)| {
                let wrong = Wrong::Entries(wrong);
                match place {
                    Place::Node(node) => at.fault_at(world, node, wrong),
                    Place::Name(name) => at.fault_at_token(world, name, wrong),
                }
            })?;
        (Array::of(filled, world), unnamed)
    };
    if let Some(value) = unnamed {
        let callee = match naming {
            Naming::Callee(callee) => callee,
            Naming::Built => {
                let checker = &world.world;
                let asked = checker.asked_at(at.scope, checker.growing().sort_at(None, None));
                match builds_erased(asked, binders.of, checker).await? {
                    true => Callee::Erased,
                    false => Callee::Counted,
                }
            }
        };
        if callee == Callee::Counted {
            let wrong = Wrong::Entries(EntriesWrong::WithoutName);
            return Err(at.fault_at(world, value, wrong));
        }
    }
    let given = {
        let statement = at.statement;
        let read = |entry: usize| {
            let value = statement.entry(entries.read(world)[entry]).value;
            match holes.and_then(|holes| holes.read(world)[entry]) {
                Some((_, mention)) => Given::Term(mention),
                None => Given::Node(value),
            }
        };
        let before = std::iter::repeat_n(None, reached as usize);
        let placed: Vec<Option<Given>> = filled
            .read(world)
            .iter()
            .map(|entry| entry.map(read))
            .collect();
        Array::of(before.chain(placed), world)
    };
    arguments_written((at, acting), (binders, given, leaving), world).await
}

/// An argument for each of `binders`, written for the node of `at`: what
/// `given` fills each with, and a binder it fills with nothing left out,
/// as `leaving` says: the table of instances gives it where its type is
/// at a slot, in an action of the fourth stage (`table.rs`), and its
/// default `= e` where nothing else does, in an action of the last stage.
#[waits]
fn arguments_written<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (binders, given, leaving): (Binders, Array<Option<Given>>, Leaving),
    world: &'w Elaborating<'b>,
) -> Result<Array<Term>, Refusal> {
    let defaults = Array::of(
        binders
            .each(world)
            .map(|(binder, _)| matches!(binder.default, Default::Given(_))),
        world,
    );
    // Where the entries pack, a value written binder they leave out is a
    // field of the some-type they make.
    let packed = Array::of(
        binders
            .each(world)
            .zip(binders.of.declared_types(&world.world))
            .map(|((binder, _), a_type)| {
                leaving == Leaving::Packed && binder.default == Default::Written && !a_type
            }),
        world,
    );
    // A binder written `Content` of a type takes a value of that type as
    // its `.Initialized` (`content_argument`).
    let contents = Array::of(binders.of.contents(&world.world), world);
    // A default `= e` only a question's names give has no term to read.
    let unread = Array::of(binders.unread(world), world);
    // A key left out is one: the checker computes it.
    let lefts = Array::of(
        binders
            .each(world)
            .enumerate()
            .map(|(index, (binder, _))| match binder.constant {
                true => crate::holes::Left::Key {
                    index: index as u32,
                    within: at.hole,
                },
                false => crate::holes::Left::Binder {
                    index: index as u32,
                    within: at.hole,
                },
            }),
        world,
    );
    let mut arguments: Array<Term> = Array::new();
    for index in indices(0..defaults.len()) {
        // `_` in the place of a binder asks for it at this call, as `= _`
        // would: it is left out, and takes no default. It is the `_`
        // written there, but at a key, which the checker computes.
        let argument = match given.read(world)[index] {
            Some(Given::Term(term)) => term,
            Some(Given::Node(node))
                if matches!(at.statement.expression(node), Expression::Hole) =>
            {
                let left = match lefts.read(world)[index] {
                    key @ crate::holes::Left::Key { .. } => (at.node, key),
                    _ => (node, crate::holes::Left::Hole),
                };
                let hole = left_out((at, acting), left, (at.scope, at.locals), world).await?;
                let arguments = arguments.with(hole, world);
                post(world.table_item(at, binders.of, arguments.read(world))).await;
                hole
            }
            Some(Given::Node(node)) if contents.read(world)[index] => {
                content_argument((at, acting), node, world).await?
            }
            Some(Given::Node(node)) => {
                part(
                    (at, acting),
                    (node, Reading::Value),
                    (at.scope, at.locals, TypeOfHole::Made),
                    world,
                )
                .await?
                .1
            }
            None if packed.read(world)[index] => {
                return Err(at.fault(world, Wrong::Unwritten("a some-type")));
            }
            None if unread.read(world)[index] => {
                let wrong = Wrong::Unwritten("a default of a type only a question names");
                return Err(at.fault(world, wrong));
            }
            None => {
                let hole = left_out(
                    (at, acting),
                    (at.node, lefts.read(world)[index]),
                    (at.scope, at.locals),
                    world,
                )
                .await?;
                let arguments = arguments.with(hole, world);
                post(world.table_item(at, binders.of, arguments.read(world))).await;
                if defaults.read(world)[index] {
                    post(world.defaulted(at.scope, binders.of, arguments.read(world))).await;
                }
                hole
            }
        };
        arguments = arguments.with(argument, world);
    }
    Ok(arguments)
}

/// Where a fault of the entries stands: at a node, or at the name of an
/// entry, where the rule is of the name (`language/syntax.md`,
/// Application: a name that names no binder, a name given twice).
#[derive(Clone, Copy)]
pub(crate) enum Place {
    Node(Node),
    Name(Token),
}

/// The value of the entry of each binder of `signs`, in their order, read
/// as `callee` and `one` say (`placing`).
pub(crate) fn placed(
    at: At<'_>,
    entries: &[Node],
    signs: &[Sign<'_>],
    (callee, one): (Callee, One),
) -> Result<Vec<Option<Node>>, (EntriesWrong, Place)> {
    let statement = at.statement;
    let Placing { filled, unnamed } = placing(at, entries, signs, one)?;
    if let (Callee::Counted, Some(value)) = (callee, unnamed) {
        return Err((EntriesWrong::WithoutName, Place::Node(value)));
    }
    Ok(filled
        .into_iter()
        .map(|entry| entry.map(|entry| statement.entry(entries[entry]).value))
        .collect())
}

/// The entries placed on the binders: the entry of each binder, by its
/// place among the entries; and the value of the first entry given by
/// its place that is not the bare name of its binder, which a counted
/// callee refuses (LUS2059).
pub(crate) struct Placing {
    pub filled: Vec<Option<usize>>,
    pub unnamed: Option<Node>,
}

/// The entry of each binder of `signs`, by its place among `entries`, in
/// their order, read as `one` says; none for a binder the list leaves out.
/// What is wrong with the entries whatever the callee, with the place it
/// stands at, refuses.
pub(crate) fn placing(
    at: At<'_>,
    entries: &[Node],
    signs: &[Sign<'_>],
    one: One,
) -> Result<Placing, (EntriesWrong, Place)> {
    let statement = at.statement;
    let find = |text: &str| signs.iter().position(|sign| sign.name == Some(text));
    let mut filled: Vec<Option<usize>> = vec![None; signs.len()];
    // One bare name of a constructor names its field.
    if let ([entry], One::Field) = (entries, one) {
        let written = statement.entry(*entry);
        if let (None, Some(name)) = (written.name, bare(statement, written.value))
            && let Some(position) = find(name)
        {
            filled[position] = Some(0);
            let unnamed = None;
            return Ok(Placing { filled, unnamed });
        }
    }
    let mut cursor = 0;
    let mut by_place: Vec<(Node, usize)> = Vec::new();
    for (index, &entry) in entries.iter().enumerate() {
        let written = statement.entry(entry);
        let position = match written.name {
            Some(name) => match find(statement.token_text(name)) {
                None => return Err((EntriesWrong::NoBinderOfThatName, Place::Name(name))),
                Some(position) if filled[position].is_some() => {
                    return Err((EntriesWrong::GivenTwice, Place::Name(name)));
                }
                Some(position) if position < cursor => {
                    return Err((EntriesWrong::OutOfOrder, Place::Node(entry)));
                }
                Some(position) => position,
            },
            None => match (cursor..signs.len()).find(|&at| !signs[at].implicit) {
                Some(position) => {
                    by_place.push((written.value, position));
                    position
                }
                None if (0..cursor).any(|at| !signs[at].implicit && filled[at].is_none()) => {
                    return Err((EntriesWrong::OutOfOrder, Place::Node(entry)));
                }
                None => return Err((EntriesWrong::Count, Place::Node(at.node))),
            },
        };
        filled[position] = Some(index);
        cursor = position + 1;
    }
    // A binder with no name is given by its place alone.
    let unnamed = by_place
        .iter()
        .find(|&&(value, position)| {
            signs[position]
                .name
                .is_some_and(|name| bare(statement, value) != Some(name))
        })
        .map(|&(value, _)| value);
    Ok(Placing { filled, unnamed })
}

/// The name an entry's value is, where it is a bare name.
fn bare<'s>(statement: Statement<'s>, value: Node) -> Option<&'s str> {
    match statement.expression(value) {
        Expression::Name(name) => Some(statement.token_text(name)),
        _ => None,
    }
}

/// `term`, written at the scope of `at`, where it is the former of a
/// `type` not applied: its type at every parameter left out, the call of
/// it with no entry, which leaves them as `leaving` says
/// (`language/syntax.md`, Some value of a type). None for any other term.
#[waits]
pub(crate) fn former_applied<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (term, leaving): (Term, Leaving),
    world: &'w Elaborating<'b>,
) -> Result<Option<Term>, Refusal> {
    let checker = &world.world;
    let asked = checker.asked_at(at.scope, term);
    let value = value_at(asked, term, checker).await?;
    let former = type_former(asked, value, checker).await?;
    if !former.is_some_and(|former| is_former(former, world)) {
        return Ok(None);
    }
    let typed = ask(checker.infer(asked)).await?;
    let found = checker.type_found(typed);
    let read = (at.scope, found);
    let (found, said) = crate::holes::written_type(acting, read, at.place(), world).await?;
    let Some(callee) = callee_type(asked, found, checker).await? else {
        return Ok(None);
    };
    let called = Called {
        term,
        type_: Some(callee),
        said,
    };
    let entries = Array::new();
    let applied = applied(
        (at, acting),
        (called, entries, 0),
        (Callee::Erased, One::ByPlace, leaving),
        world,
    )
    .await?;
    Ok(Some(applied))
}

/// How a value given where a `Content` of a type is expected is written
/// (`content_argument`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum AsContent {
    /// As written, checked against the `Content`.
    Written,
    /// Its `.Initialized`, the value read at the type.
    Initialized,
    /// By its type, read with no type expected.
    ByItsType,
}

/// Whether `type_`, read at `at`'s scope, is a `Content` of a type: its
/// head, once it has one.
#[waits]
fn typed_content<'w, 'b>(
    at: At<'b>,
    type_: luminus_checker::Value,
    world: &'w Elaborating<'b>,
) -> Result<bool, Refusal> {
    let checker = &world.world;
    let (under, _) = checker.scope_parts(at.scope);
    let reader = luminus_checker::Reader::of(checker, under).in_run(luminus_rules::region().await);
    let head = reader
        .weak_head(type_)
        .await
        .map_err(|wrong| at.fault(world, wrong))?;
    let known = reader
        .applied(head)
        .and_then(|(global, ..)| reader.known(global));
    Ok(known == Some(luminus_terms::Known::Content))
}

/// The argument for a binder written `Content(T)` of the value the node
/// `node` writes (`language/memory.md`, Cells): a `T` there is its
/// `.Initialized`, and so is a constructor of `T`, a literal or a call
/// whose type only that place fixes, each taken at `T`. A constructor of
/// `Content` stands as written; a name or an operand is read with no type
/// expected, and stands as written where it is of a `Content`, its type
/// read at its head, or where nothing else fixes that type, its
/// `.Initialized`; any other form is checked against the `Content`.
#[waits]
fn content_argument<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    node: Node,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let statement = at.statement;
    let Syntax { names, program, .. } = world.syntax;
    let Some((block, content)) = names.role_played(program, Role::Content) else {
        return Err(at.fault(world, Wrong::Unwritten(missing_role(Role::Content))));
    };
    let of_content = |name: Token| {
        names
            .constructors_of(program, block, content)
            .iter()
            .any(|constructor| constructor.name.as_deref() == Some(statement.token_text(name)))
    };
    let named = match statement.expression(node) {
        Expression::Operand { primary, .. } => match statement.expression(primary) {
            Expression::Constructor { name } => Some(name),
            _ => None,
        },
        Expression::Constructor { name } => Some(name),
        _ => None,
    };
    let how = match (named, statement.expression(node)) {
        (Some(name), _) if of_content(name) => AsContent::Written,
        (Some(_), _) => AsContent::Initialized,
        (
            None,
            Expression::UnnamedConstructor { .. }
            | Expression::Number(_)
            | Expression::Float(_)
            | Expression::List { .. }
            | Expression::Array { .. }
            | Expression::Tuple { .. },
        ) => AsContent::Initialized,
        (None, Expression::Name(_) | Expression::Operand { .. }) => AsContent::ByItsType,
        _ => AsContent::Written,
    };
    let reading = match how {
        AsContent::ByItsType => Reading::Subject,
        _ => Reading::Value,
    };
    let (cell, value) = part(
        (at, acting),
        (node, reading),
        (at.scope, at.locals, TypeOfHole::Made),
        world,
    )
    .await?;
    let initialized = match how {
        AsContent::Written => false,
        AsContent::Initialized => true,
        AsContent::ByItsType => {
            let checker = &world.world;
            let found = ask(checker.infer(checker.asked_at(at.scope, value))).await?;
            let type_ = checker.type_found(found);
            // Its type read with no type expected, as unification reads it
            // first; where nothing gives that type a head once every choice
            // is taken, only this place fixes it, and the value is its
            // `.Initialized`.
            let a_content = known_by(acting, Until::EveryChoice, typed_content(at, type_, world))
                .await
                .transpose()?;
            a_content != Some(true)
        }
    };
    if !initialized {
        return Ok(value);
    }
    let checker = &world.world;
    let former = checker.imported_global(block, content);
    // `.Initialized` is the constructor of `Content` that holds a value.
    let Some(constructor) = crate::features::names::constructor_written(at, former, 1, world)
    else {
        return Err(at.fault(world, Wrong::Unwritten("a content of the block in work")));
    };
    let Some(type_hole) = crate::holes::entry(cell, world).await.type_ else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let type_ = at.mention(world, type_hole)?;
    Ok(checker.growing().application(constructor, &[type_, value]))
}

/// The constructor named `name`, or with no name, of the `type` at the
/// head of `type_`, applied over its binders: its `type`'s parameters left
/// out, then its fields, which `entries` fill.
#[waits]
pub(crate) fn constructor_applied<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (name, entries): (Option<&'b str>, Array<Node>),
    type_: Value,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let (callee, parameters) = constructor_of(at, (name, type_), world).await?;
    let called = called((at, acting), callee, world).await?;
    let callee = built(at, (called, entries), world).await?;
    applied(
        (at, acting),
        (called, entries, parameters),
        (callee, One::Field, Leaving::Found),
        world,
    )
    .await
}

/// The constructor named `name`, or with no name, of the `type` at the
/// head of `type_`, read with `Final`: its mention, and how many
/// parameters its `type` has.
#[waits]
fn constructor_of<'w, 'b>(
    at: At<'b>,
    (name, type_): (Option<&'b str>, Value),
    world: &'w Elaborating<'b>,
) -> Result<(Term, u32), Refusal> {
    let checker = &world.world;
    let written = checker.growing();
    let asked = checker.asked_at(at.scope, written.sort_at(None, None));
    let Some(former) = type_former(asked, type_, checker).await? else {
        return Err(at.fault(world, Wrong::Unwritten("a constructor of what is no type")));
    };
    let (mention, parameters, _) =
        crate::features::names::constructor_named(at, (former, name), world)?;
    Ok((mention, parameters))
}

/// The member that plays `role` for the file, applied to `given`, for the
/// node of `at`.
#[waits]
pub(crate) fn role_applied<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    role: Role,
    given: Named,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let callee = role_written(at, role, world)
        .ok_or_else(|| at.fault(world, Wrong::Unwritten(missing_role(role))))?;
    let called = called((at, acting), callee, world).await?;
    applied_to((at, acting), (called, given), world).await
}

/// That a binder a call leaves out, whose default is `e`, is `e` where
/// nothing else decides it: an action of the last stage, which requires
/// it in a trial. It carries the scope of the call, the callee's binders,
/// and the arguments of the call up to the hole of the binder, its last,
/// interned in the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct Defaulted(pub(crate) Handle<Defaulting>);

/// What a `Defaulted` carries, terms of the store that grows.
#[derive(Clone, Debug, luminus_rules::Identity, ContentOrder)]
pub struct Defaulting {
    #[store]
    terms: luminus_checker::GrownTerms,
    pub(crate) scope: Scope,
    pub(crate) callee: CalleeBinders,
    /// The arguments of the call up to the hole of the binder, its last.
    pub(crate) arguments: Box<[Term]>,
}

impl Action for Defaulted {
    type Owner = crate::features::Forms;
}

impl<'b> Choice<Elaborating<'b>> for Defaulted {
    const STAGE: Stage = DEFAULT;
    fn hole(self, world: &Elaborating<'b>) -> Option<Hole> {
        world.term_hole(*world.defaults.get(self.0).arguments.last()?)
    }
}

impl Elaborating<'_> {
    /// That the last of `arguments`, a hole for a binder of `callee` left
    /// out at `scope`, takes its default.
    fn defaulted(&self, scope: Scope, callee: CalleeBinders, arguments: &[Term]) -> Defaulted {
        Defaulted(self.defaults.intern(Defaulting {
            terms: luminus_checker::GrownTerms,
            scope,
            callee,
            arguments: arguments.into(),
        }))
    }
}

/// That the hole of `action` is its binder's default, read at the
/// arguments before it: in the trial the engine opens, given up where the
/// hole was decided otherwise, the comparison met inside the trial.
#[waits]
pub(crate) fn default_required<'w, 'b>(
    action: Defaulted,
    _: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    let Defaulting {
        scope,
        callee,
        arguments,
        ..
    } = world.defaults.get(action.0);
    let (scope, callee) = (*scope, *callee);
    let (&hole, before) = arguments
        .split_last()
        .expect("a default's arguments end with its hole");
    let mut values = Array::new();
    for &argument in before {
        let value = value_at(checker.asked_at(scope, argument), argument, checker).await?;
        values = values.with(value, world);
    }
    let asked = checker.asked_at(scope, hole);
    let Some(default) = callee_default(asked, (callee, values), checker).await? else {
        return Err(checker.member_fault(checker.scope_member(scope), Wrong::Malformed));
    };
    let value = value_at(asked, hole, checker).await?;
    let same = (asked.context(), value, default, Comparison::Same);
    require(checker.converts(asked, same), ()).await;
    Ok(())
}
