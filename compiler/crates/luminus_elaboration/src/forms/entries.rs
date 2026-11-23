//! The entries of a call over the binders of its callee
//! (`language/syntax.md`, Application): what a call and a constructor
//! write, each argument a hole.
//!
//! - **The binders** are those of the callee's type: the form asks the
//!   checker's `Infer` of the callee where nothing runs, and reads the
//!   function type it answers with `Final` where it waits on a hole.
//! - **One order.** The entries stand in the order of the declaration and
//!   each is read by its place: one walk over the entries with a cursor
//!   over the binders (`placed`). `name = e` fills the binder of that name,
//!   which stands at or after the cursor; any other entry fills the next
//!   written binder after it. A binder is written where it has no default,
//!   and implicit where it has one. The one entry of a constructor that is
//!   the bare name of one of its fields fills that field. At a counted
//!   callee an entry by place is the bare name of its binder.
//! - **Every binder gets an argument, given or left out.** An entry is a
//!   hole for its node; `_` asks for its binder at the call, as `= _`
//!   would, and leaves it out. A binder left out is a hole that stands for it
//!   (`Stands::LeftOut`), which unification decides where it can; the
//!   checker's question of it refuses where the binder runs. A default
//!   `= e` answers only where nothing else does: an action of the last
//!   stage (`Defaulted`), which requires the hole to be `e` read at the
//!   arguments before it, in a trial that is given up where the hole was
//!   decided otherwise.
//!
//! The other ways a binder left out is found (tokens, a type's one
//! value, decided holes, the table of instances, a fact in scope, a
//! hypothesis) are stages of their own; where none of them is written, a
//! hole that only one of them would decide stays open.
//!
//! Time: O(the entries and the binders), a name found by a scan of the
//! binders; a hole for each binder, and an action for each default.

use luminus_checker::{
    CalleeType, Comparison, EntriesWrong, Scope, Wrong, builds_erased, callee_default, callee_type,
    value_at,
};
use luminus_rules::{
    Acting, Action, Array, Refusal, Stage, Value, ValueId, ask, attempt, indices, post, require,
    waits,
};
use luminus_structures::Handle;
use luminus_syntax::{Expression, Node, Statement, Token};
use luminus_terms::{Default, Kind, Term};

use crate::Elaborating;
use crate::forms::{At, left_out, part};
use crate::holes::{Reading, TypeOfHole};

/// The stage of a default: the last of the language's ways of finding
/// a binder a call leaves out (`language/syntax.md`, What is left out):
/// tokens, a type's one value, decided holes, the table of instances, a
/// fact in scope, a hypothesis, then the default.
pub(crate) const DEFAULT: Stage = Stage(7);

/// What the entries are applied to, for whether they are named.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Callee {
    /// A function that runs, is tracked or is run by the checker, or a
    /// constructor of a type not of class `ghost`: each written binder is
    /// given under its name.
    Counted,
    /// An erased function, a type former, or a constructor of a type of
    /// class `ghost`: read by place.
    Erased,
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
/// is no function type.
#[derive(Clone, Copy)]
pub(crate) struct Called {
    pub term: Term,
    pub type_: Option<CalleeType>,
}

/// `callee`, a term written for the node of `at` at its scope, with its
/// type: the checker's `Infer` of it where nothing runs.
#[waits]
pub(crate) fn called<'w, 'b>(
    at: At<'b>,
    callee: Term,
    world: &'w Elaborating<'b>,
) -> Result<Called, Refusal> {
    let checker = &world.world;
    let asked = checker.asked_at(at.scope, callee);
    let typed = ask(checker.infer(asked)).await?;
    let type_ = callee_type(asked, checker.type_found(typed), checker).await?;
    Ok(Called {
        term: callee,
        type_,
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
    Ok(match builds_erased(asked, type_, checker).await? {
        true => Callee::Erased,
        false => Callee::Counted,
    })
}

/// What a function of the kind `kind` is as a callee.
pub(crate) fn callee_of_kind(kind: Kind) -> Callee {
    match kind {
        Kind::Erased => Callee::Erased,
        Kind::Runs | Kind::Tracked | Kind::Checked => Callee::Counted,
    }
}

/// What fills a binder of a call: the node of an entry, or a term the
/// elaborator wrote, as the operands of an operator.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Given {
    Node(Node),
    Term(Term),
}

/// The application of `called` to an argument for each binder of its
/// type, written for the node of `at`: the `entries` of the node fill the
/// binders from the one at `reached` on, read as `callee` and `one` say,
/// and each binder they do not fill, the ones before `reached` among them,
/// is left out. A callee whose type is no function type takes no entry,
/// and is written alone.
#[waits]
pub(crate) fn applied<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (called, entries, reached): (Called, Array<Node>, u32),
    (callee, one): (Callee, One),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    let Some(type_) = called.type_ else {
        return match entries.is_empty() {
            true => Ok(called.term),
            false => Err(at.fault(world, Wrong::Entries(EntriesWrong::Count))),
        };
    };
    // The entry of each binder the entries reach, read before the holes
    // are made.
    let given = {
        let binders: Vec<_> = type_.binders(checker).collect();
        let signs: Vec<Sign<'_>> = binders
            .iter()
            .skip(reached as usize)
            .map(|&(binder, name)| Sign {
                name,
                implicit: binder.default != Default::Written,
            })
            .collect();
        let filled =
            placed(at, entries.read(world), &signs, (callee, one)).map_err(|(wrong, place)| {
                let wrong = Wrong::Entries(wrong);
                match place {
                    Place::Node(node) => at.fault_at(world, node, wrong),
                    Place::Name(name) => at.fault_at_token(world, name, wrong),
                }
            })?;
        let before = std::iter::repeat_n(None, reached as usize);
        Array::of(
            before.chain(filled.into_iter().map(|entry| entry.map(Given::Node))),
            world,
        )
    };
    arguments_written((at, acting), (called.term, type_, given), world).await
}

/// The application of `called` to `given`, terms the elaborator wrote for
/// the node of `at`, each with a name: each fills the binder of its name,
/// and else the next binder written, in order, as a call of the function
/// with the names of its operands is placed (`language/tokens.md`,
/// Operators); each binder they do not fill is left out.
#[waits]
pub(crate) fn applied_to<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (called, given): (Called, Array<(&'static str, Term)>),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    let Some(type_) = called.type_ else {
        return Err(at.fault(world, Wrong::Entries(EntriesWrong::Count)));
    };
    let given = {
        let binders: Vec<_> = type_.binders(checker).collect();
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
    arguments_written((at, acting), (called.term, type_, given), world).await
}

/// `callee`, of the function type `type_`, applied to an argument for each
/// of its binders, written for the node of `at`: what `given` fills each
/// with, and a binder it fills with nothing left out: the table of
/// instances gives it where its type is at a slot, in an action of the
/// fourth stage (`table.rs`), and its default `= e` where nothing else
/// does, in an action of the last stage.
#[waits]
fn arguments_written<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (callee, type_, given): (Term, CalleeType, Array<Option<Given>>),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    let defaults = Array::of(
        type_
            .binders(checker)
            .map(|(binder, _)| matches!(binder.default, Default::Given(_))),
        world,
    );
    let mut arguments: Array<Term> = Array::new();
    for index in indices(0..defaults.len()) {
        // `_` in the place of a binder asks for it at this call, as `= _`
        // would: it is left out, and takes no default.
        let argument = match given.read(world)[index] {
            Some(Given::Term(term)) => term,
            Some(Given::Node(node))
                if matches!(at.statement.expression(node), Expression::Hole) =>
            {
                let hole = left_out(
                    (at, acting),
                    (at.node, index as u32),
                    (at.scope, at.locals),
                    world,
                )
                .await?;
                let arguments = arguments.with(hole, world);
                post(world.table_item(at, type_, arguments.read(world))).await;
                hole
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
            None => {
                let hole = left_out(
                    (at, acting),
                    (at.node, index as u32),
                    (at.scope, at.locals),
                    world,
                )
                .await?;
                let arguments = arguments.with(hole, world);
                post(world.table_item(at, type_, arguments.read(world))).await;
                if defaults.read(world)[index] {
                    post(world.defaulted(at.scope, type_, arguments.read(world))).await;
                }
                hole
            }
        };
        arguments = arguments.with(argument, world);
    }
    // The callee's type is a function type: a call of one with no binder
    // is an application with no argument, not the callee.
    let written = checker.growing();
    Ok(written.application(callee, arguments.read(world)))
}

/// Where a fault of the entries stands: at a node, or at the name of an
/// entry, where the rule is of the name (`language/syntax.md`,
/// Application: a name that names no binder, a name given twice).
#[derive(Clone, Copy)]
pub(crate) enum Place {
    Node(Node),
    Name(Token),
}

/// The entry of each binder of `signs`, in their order, read as `callee`
/// and `one` say; none for a binder the list leaves out. What is wrong
/// with the entries, with the place it stands at, refuses.
pub(crate) fn placed(
    at: At<'_>,
    entries: &[Node],
    signs: &[Sign<'_>],
    (callee, one): (Callee, One),
) -> Result<Vec<Option<Node>>, (EntriesWrong, Place)> {
    let statement = at.statement;
    let find = |text: &str| signs.iter().position(|sign| sign.name == Some(text));
    let mut filled: Vec<Option<Node>> = vec![None; signs.len()];
    // One bare name of a constructor names its field.
    if let ([entry], One::Field) = (entries, one) {
        let written = statement.entry(*entry);
        if let (None, Some(name)) = (written.name, bare(statement, written.value))
            && let Some(position) = find(name)
        {
            filled[position] = Some(written.value);
            return Ok(filled);
        }
    }
    let mut cursor = 0;
    let mut by_place: Vec<(Node, usize)> = Vec::new();
    for &entry in entries {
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
        filled[position] = Some(written.value);
        cursor = position + 1;
    }
    if callee == Callee::Counted {
        // A binder with no name is given by its place alone.
        let unnamed = by_place.iter().find(|&&(value, position)| {
            signs[position]
                .name
                .is_some_and(|name| bare(statement, value) != Some(name))
        });
        if let Some(&(value, _)) = unnamed {
            return Err((EntriesWrong::WithoutName, Place::Node(value)));
        }
    }
    Ok(filled)
}

/// The name an entry's value is, where it is a bare name.
fn bare<'s>(statement: Statement<'s>, value: Node) -> Option<&'s str> {
    match statement.expression(value) {
        Expression::Name(name) => Some(statement.token_text(name)),
        _ => None,
    }
}

/// That a binder a call leaves out, whose default is `e`, is `e` where
/// nothing else decides it: an action of the last stage, which requires
/// it in a trial. It carries the scope of the call, the callee's type,
/// and the arguments of the call up to the hole of the binder, its last,
/// interned in the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Defaulted(Handle<(Scope, CalleeType, Box<[Term]>)>);

impl Value for Defaulted {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Defaulted {
        Defaulted(Handle::of(id))
    }
}

impl Action for Defaulted {
    type Owner = crate::forms::Forms;
    fn stage(self) -> Stage {
        DEFAULT
    }
}

impl Elaborating<'_> {
    /// That the last of `arguments`, a hole for a binder of `callee` left
    /// out at `scope`, takes its default.
    fn defaulted(&self, scope: Scope, callee: CalleeType, arguments: &[Term]) -> Defaulted {
        Defaulted(self.defaults.intern((scope, callee, arguments.into())))
    }
}

/// The default, required in a trial: given up where the hole was decided
/// otherwise.
#[waits]
pub(crate) fn defaulted<'w, 'b>(
    action: Defaulted,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let _ = attempt(acting, default_required(action, world)).await;
    Ok(())
}

/// That the hole of `action` is its binder's default, read at the
/// arguments before it.
#[waits]
fn default_required<'w, 'b>(action: Defaulted, world: &'w Elaborating<'b>) -> Result<(), Refusal> {
    let checker = &world.world;
    let (scope, callee, arguments) = world.defaults.get(action.0);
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
    require(checker.converts(asked, same), &[], ()).await;
    Ok(())
}
