//! Tuple types and tuples (`language/syntax.md`, Tuple types).
//!
//! - **A tuple type** is a tuple type over its binders, written as a
//!   function type's are (`binders`): a type hole for each, under the
//!   binders before it, and its default.
//! - **A tuple** is a callee whose binders are those of the tuple type it
//!   is of: a hole for each entry, then the head of its type read with
//!   `Final` through the checker's reading of what a tuple fills there
//!   (`tuple_expected`). At a tuple type its entries are placed on the
//!   binders as a call's are (`entries.rs`), each binder they leave out a
//!   hole; at any other type its entries are written in their order, and
//!   the checker refuses it. A tuple of the record a proof of an equality
//!   stands for is counted apart. A tuple where a type is written is
//!   LUS2036.
//! - **The type a tuple makes of its fields**, where it has no type to
//!   take (`own_type`): a field of the name of each entry, `name = e` or a
//!   bare local, of the type of its value, which is its hole's type hole,
//!   marked `ghost` where the value is a local whose binder is written
//!   `ghost`. In a later field's type a local an earlier field holds bare
//!   is that field: the type hole is mentioned with the local renamed to
//!   the field's binder, so what the field's value turns out to mention is
//!   read so. It reads only the source and the scope, so it is written
//!   before any type is known, and nothing reads whether one is.
//!   - Read with no type expected, as the value of a binding or a
//!     definition that writes no type or as a subject (`Reading::Inferred`,
//!     `Reading::Subject`), the tuple requires its type to be the one it
//!     makes, at once. As a subject nothing that holds it writes the type,
//!     so it is bound to it, `{ t: T = (..); t }`, and the term says it once
//!     every hole is read through.
//!   - Read where a type is expected, the type it makes is its default,
//!     required where nothing else told it, after every way of finding it
//!     but a binder's default (`roles.rs`, `OwnType`).
//!
//! Time: O(the binders, or the entries), a hole for each; the type a tuple
//! makes, O(the entries and the variables of its scope), a renaming for
//! each field.

use luminus_checker::{Comparison, TupleExpected, Wrong, tuple_expected, value_at};
use luminus_rules::{
    Acting, Array, Feature, Refusal, Rules, Within, indices, post, require, waits,
};
use luminus_syntax::{Expression, Node};
use luminus_terms::{Binder, Bound, Class, Default, Term};

use crate::Elaborating;
use crate::features::entries::{EntryHole, Leaving, Naming, One, arguments, entry_holes};
use crate::features::names::Named;
use crate::features::{At, at, binders, node_kinds, written};
use crate::holes::{Binders, Elaborate, Reading};

pub struct Tuples;
impl Feature for Tuples {}

node_kinds!(Tuples: TupleTypeForm, TupleForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Tuples, R>,
) -> Within<'w, Elaborating<'b>, Tuples, impl Rules<'w, Elaborating<'b>>> {
    feature
        .perform_for::<TupleTypeForm, _, _, _>(tuple_type)
        .perform_for::<TupleForm, _, _, _>(tuple)
}

#[waits]
pub(crate) fn tuple_type<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Expression::TupleType { binders: nodes } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let nodes = Array::of(nodes, world);
    let (binders, _, _) = binders((at, acting), nodes, (at.scope, at.locals), world).await?;
    let term = world.world.growing().tuple_type(binders.read(world));
    written(at, term, acting, world).await
}

#[waits]
pub(crate) fn tuple<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Expression::Tuple { entries } = at.statement.expression(at.node) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    // A node with no type hole stands where a type is written.
    let Some(type_hole) = at.type_ else {
        return Err(at.fault(world, Wrong::TupleWhereATypeGoes));
    };
    let entries = Array::of(entries, world);
    let holes = entry_holes((at, acting), entries, world).await?;
    let checker = &world.world;
    let type_ = at.mention(world, type_hole)?;
    let asked = at.standing(world, checker.asked_at(at.scope, type_));
    let expected = value_at(asked, type_, checker).await?;
    // Its own type: at once where no type is expected of it, else where
    // nothing else tells it, in the last stage.
    let own = own_type(at, (entries, holes), world).await;
    let alone = matches!(at.reading, Reading::Inferred | Reading::Subject);
    // Its entries are named where its type is written: the type it makes,
    // alone, else the type expected, once its class has found it; where
    // that is written nowhere, its class alone holding it, the names the
    // tuple writes are the only ones written, and its own type names its
    // fields.
    // Checked and never inferred: the type it makes is the type it is
    // found of (`holes.rs`, `found_written`).
    crate::holes::found_written(acting, (at, own.ok()), world).await?;
    let own_named = match (alone, own) {
        (true, Ok(own)) => {
            let own = value_at(checker.asked_at(at.scope, own), own, checker).await?;
            let same = (asked.context(), expected, own, Comparison::Same);
            require(checker.converts(asked, same), ()).await;
            Some(own)
        }
        (true, Err(unnamed)) => return Err(at.fault_at(world, unnamed, Wrong::Undecided)),
        (false, Ok(own)) => {
            post(world.own_type(at.scope, type_, own)).await;
            Some(value_at(checker.asked_at(at.scope, own), own, checker).await?)
        }
        (false, Err(_)) => None,
    };
    let fields = match tuple_expected(asked, expected, checker).await? {
        TupleExpected::Tuple(binders) => {
            let written = match alone {
                true => None,
                false => {
                    let read = (at.scope, expected);
                    crate::holes::binders_written(acting, read, at.place(), world).await?
                }
            };
            let binders = match (written, own_named) {
                (Some(written), _) => written,
                (None, Some(own)) => match tuple_expected(asked, own, checker).await? {
                    TupleExpected::Tuple(own) => Binders::of(own),
                    _ => Binders::of(binders),
                },
                (None, None) => Binders::of(binders),
            };
            let filling = (binders, entries, Some(holes), 0);
            let naming = (Naming::Built, One::Field, Leaving::Found);
            arguments((at, acting), filling, naming, world).await?
        }
        TupleExpected::Row => {
            let wrong = Wrong::Unwritten("a tuple of the record a proof of an equality stands for");
            return Err(at.fault(world, wrong));
        }
        // No tuple is of this type: the entries in their order, which the
        // checker refuses.
        TupleExpected::Neither => {
            let fields = holes.read(world).iter().flatten().map(|&(_, field)| field);
            Array::of(fields, world)
        }
    };
    let growing = checker.growing();
    let tuple = growing.tuple(fields.read(world));
    // As a subject, nothing that holds the tuple writes its type: it is
    // bound to it, so the term says it once every hole is read through.
    let term = match (at.reading, own) {
        (Reading::Subject, Ok(own)) => {
            let depth = world.locals(at.locals).len() as u32;
            let bound = Bound::Bind {
                type_: own,
                mark: None,
                constant: false,
                value: tuple,
            };
            let itself = growing
                .variable(depth + 1, 0)
                .map_err(|_| at.fault(world, Wrong::Malformed))?;
            growing.sequence(&[bound], &[None], itself)
        }
        _ => tuple,
    };
    written(at, term, acting, world).await
}

/// The type a tuple with no type to take makes of its fields, written for
/// the node of `at`, whose entries `entries` have the holes `holes`: a field
/// of the name of each entry, `name = e` or a bare local, of the type of
/// its value, its hole's type hole, in which a local an earlier field holds
/// bare names the first such field. The value of an entry that names no
/// field, or is `_`, refuses.
#[waits]
fn own_type<'w, 'b>(
    at: At<'b>,
    (entries, holes): (Array<Node>, Array<Option<EntryHole>>),
    world: &'w Elaborating<'b>,
) -> Result<Term, Node> {
    let statement = at.statement;
    let written = world.world.growing();
    let depth = world.locals(at.locals).len() as u32;
    let mut binders: Array<Binder> = Array::new();
    // The field that holds each local bare, by the local's level.
    let mut held: Array<(u32, u32)> = Array::new();
    for index in indices(0..entries.len()) {
        let entry = statement.entry(entries.read(world)[index]);
        let bare = match statement.expression(entry.value) {
            Expression::Name(name) => Some(statement.token_text(name)),
            _ => None,
        };
        let (Some(name), Some((cell, _))) = (
            entry.name.map(|name| statement.token_text(name)).or(bare),
            holes.read(world)[index],
        ) else {
            return Err(entry.value);
        };
        let Some(type_hole) = crate::holes::entry(cell, world).await.type_ else {
            return Err(entry.value);
        };
        let field = index as u32;
        let renaming: Vec<u32> = (0..depth)
            .map(|level| {
                let holder = held.read(world).iter().find(|&&(local, _)| local == level);
                match holder {
                    Some(&(_, holder)) => field - 1 - holder,
                    None => depth + field - 1 - level,
                }
            })
            .collect();
        let type_ = written
            .unknown(depth + field, type_hole, &renaming)
            .map_err(|_| entry.value)?;
        let local = match bare.map(|text| world.named(at, text)) {
            Some(Ok(Named::Variable(level))) => Some(level),
            _ => None,
        };
        // A field that holds a local held `ghost` is marked so.
        let mark = local
            .and_then(|level| world.world.scope_mark(at.scope, level))
            .filter(|&mark| mark == Class::Ghost);
        binders = binders.with(
            Binder {
                type_,
                name: Some(written.name(name)),
                mark,
                constant: false,
                default: Default::Written,
            },
            world,
        );
        if let Some(level) = local
            && !held.read(world).iter().any(|&(held, _)| held == level)
        {
            held = held.with((level, field), world);
        }
    }
    Ok(written.tuple_type(binders.read(world)))
}
