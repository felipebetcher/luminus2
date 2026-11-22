//! The cut and the mend of an access to a record (`language/memory.md`,
//! The shell, The cut, The mend). Only the checker writes either.
//!
//! **The cut** takes an access to a cell of a record held in a
//! constructor of `Content` and gives, in a tuple of the type its term
//! states, the access to the cell of each field in the program, at the
//! address of the field, the same part and the field's value; each
//! `tracked` field of the content, whose type the frame reads at the
//! content; and the shell. A field has a cell where it is held in the
//! program, and comes out where it is held `tracked` or its type is a
//! token: the class of its type, a question of the properties of types.
//! Below part 1 a token comes out at its part scaled by
//! `part_product(outer, inner)`, at the first binder of its former of
//! type `Part`, and one with no part is not cut. An empty access is cut
//! into empty accesses and no token. The shell is of the access's cell
//! type, address, content and part, keeps no constructor, and names in
//! `taken`, in order, each token out whose type has more than one value:
//! one that is no proposition and whose former is no token of one value
//! (`language/theory.md`, Tokens).
//!
//! **The mend** takes the shell and a piece for each field the cut of
//! the content its term states gives, and gives the access at the
//! shell's cell type, address and part. Where that content is the
//! shell's, each piece is what the cut gives; otherwise the part is the
//! whole, and each piece is what the cut of the content stated gives. A
//! token of more than one value must be the field of that content, or
//! the token the shell names where that field is the shell's.
//!
//! Each moves tokens and runs no code: the access, the shell and the
//! pieces are each placed where a binder of the type given holds them.
//!
//! Time: O(the fields of the record), one class question for each.

use crate::cells::FrameBinder;
use crate::values::Closure;
use crate::world::Context;
use luminus_rules::Root;
use luminus_rules::{Array, Feature, Refusal, ask, indices, require_that, rule};
use luminus_rules::{Chain, InRun, waits};
use luminus_terms::Term;
use luminus_terms::{Class, Declaration, Default, Form, Known, MemoryFormer, Operation};

use super::cell_stands;
use crate::World;
use crate::convert::Comparison;
use crate::evaluate::Reader;
use crate::features::answers::{At, Event, Parts, Stands, answer, event, place};
use crate::features::properties::Property;
use crate::features::properties::class::{Answer, TypeClass};
use crate::features::{Here, computed, stepped, weak_head};
use crate::questions::Infer;
use crate::values::{Environment, Node, ReadUnder, Value};
use crate::waiting::Budget;
use crate::world::{Asked, Typed, Wrong};

pub struct Cut;
impl Feature for Cut {}

/// What the cut of an access gives for one field.
#[derive(Clone, Copy, Debug)]
enum Piece {
    /// The access to the cell of the field `field`, whose binder stands
    /// at `position` of the frame, holding `value` where the access is
    /// not empty.
    Cell {
        field: u32,
        position: usize,
        value: Option<Value>,
    },
    /// A `tracked` field of the content: its type and its value, whether
    /// its type has one value, and the place of its part where it comes
    /// out scaled.
    Token {
        field: u32,
        type_: Value,
        value: Value,
        single: bool,
        scaled: Option<usize>,
    },
}

/// The cut.
#[rule]
pub(crate) fn infer_cut<'w, 'b>(question: Infer, world: &'w World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Cut { access, pieces } = world.source(asked.source).form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let refuse = move |wrong| here.refuse(wrong);
    let mut parts = Parts::default();
    let typed = ask(world.infer(here.erased(pieces, asked.context))).await?;
    let typed = parts.part(typed);
    let pieces_type = typed.type_(world);
    parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(
            here.in_run(region)
                .type_written(pieces_type, (asked.context, pieces)),
        )
    };
    let (budget, (_, stated)) = computed(asked, Budget::new(), step, world).await?;
    let access_typed = ask(world.infer(here.part(access, asked.context, None))).await?;
    let access_typed = parts.part(access_typed);
    let access_type = access_typed.type_(world);
    let reader = here.reader();
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(access_read(here.in_run(region), access_type))
    };
    let (budget, (accessed, whole, value)) = stepped(asked, budget, step, world).await?;
    let [of, at, _, part] = accessed;
    let derived = cut_pieces(asked, (of, value, whole), world).await?;
    let (mut budget, head) = weak_head(asked, budget, stated, world).await?;
    let Node::TupleType(closure) = world.store.node(head) else {
        return Err(refuse(Wrong::Cut));
    };
    if reader.binders(closure) != derived.len() + 1 {
        return Err(refuse(Wrong::Cut));
    }
    let mut values = Array::new();
    let mut named = Array::new();
    let mut context = asked.context;
    for at_piece in indices(0..derived.len()) {
        let piece = derived.read(world)[at_piece];
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(piece_needed(
                here.in_run(region),
                (context, closure, values),
                piece,
                [of, at, part],
            ))
        };
        let (binder, needed) = {
            let (spent, (binder, needed)) = stepped(asked, budget, step, world).await?;
            budget = spent;
            (binder, Array::of(needed, world))
        };
        fits_each(asked, needed, world).await?;
        let variable = world.store.variable(world.depth(context));
        context = world.bind(context, binder, None);
        values = values.with(variable, world);
        if let Piece::Token {
            type_,
            single: false,
            ..
        } = piece
        {
            named = named.with((type_, variable), world);
        }
    }
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(shell_needed(
            here.in_run(region),
            (context, closure, values),
            accessed,
            named,
        ))
    };
    let needed = {
        let (_, needed) = stepped(asked, budget, step, world).await?;
        Array::of(needed, world)
    };
    fits_each(asked, needed, world).await?;
    let parts = event(asked, (parts, Event::Moves), world).await?;
    let taken = Stands::Taken(At::item(asked, stated));
    let parts = place(asked, (parts, access_typed, taken), world).await?;
    answer(asked, (parts, stated), world).await
}

/// The questions of levels that the last binder of the pieces type, the
/// binders before it `values`, is the shell of the access `accessed`
/// naming `named` needs.
#[waits]
fn shell_needed<'w, 'b>(
    here: Here<'w, 'b>,
    (context, closure, values): (Context, Closure, Array<Value>),
    accessed: [Value; 4],
    named: Array<(Value, Value)>,
) -> Result<Vec<(Context, Value, Value)>, Refusal> {
    let world = here.world;
    let refuse = move |wrong| here.refuse(wrong);
    let shell = here
        .reader_in(context)
        .binder_type(closure, values.read(world))
        .await
        .map_err(refuse)?;
    shell_stands(here, context, shell, accessed, named.read(world)).await
}

/// The type of the next binder of the pieces type, the binders before it
/// `values`, and the questions of levels that it is `piece` needs.
#[waits]
fn piece_needed<'w, 'b>(
    here: Here<'w, 'b>,
    (context, closure, values): (Context, Closure, Array<Value>),
    piece: Piece,
    [of, at, part]: [Value; 3],
) -> Result<(Value, Vec<(Context, Value, Value)>), Refusal> {
    let world = here.world;
    let refuse = move |wrong| here.refuse(wrong);
    let binder = here
        .reader_in(context)
        .binder_type(closure, values.read(world))
        .await
        .map_err(refuse)?;
    Ok((
        binder,
        piece_stands(here, context, binder, piece, [of, at, part]).await?,
    ))
}

/// The cell type, the address, the content and the part of the access
/// `access_type`, whether the part is the whole, and the value the content
/// holds.
#[waits]
fn access_read<'w, 'b>(
    here: Here<'w, 'b>,
    access_type: Value,
) -> Result<([Value; 4], bool, Option<Value>), Refusal> {
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let accessed = access_parts(reader, access_type)
        .await
        .map_err(refuse)?
        .ok_or_else(|| {
            refuse(Wrong::Mismatch {
                found: Some(access_type),
                expected: access_type,
            })
        })?;
    let whole = is_whole(reader, access_type, accessed[3])
        .await
        .map_err(refuse)?;
    let value = content_value(reader, accessed[2])
        .await
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Cut))?;
    Ok((accessed, whole, value))
}

/// The mend.
#[rule]
pub(crate) fn infer_mend<'w, 'b>(question: Infer, world: &'w World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Mend {
        type_,
        shell,
        pieces,
    } = world.source(asked.source).form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let refuse = move |wrong| here.refuse(wrong);
    let context = asked.context;
    let mut parts = Parts::default();
    let typed = ask(world.infer(here.erased(type_, context))).await?;
    let typed = parts.part(typed);
    let access_type = typed.type_(world);
    parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    let _reader = here.reader();
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(access_stated(
            here.in_run(region),
            (access_type, context, type_),
        ))
    };
    let (budget, (access, [of, at, content, part])) =
        stepped(asked, Budget::new(), step, world).await?;
    let _mismatch = move |found| {
        refuse(Wrong::Mismatch {
            found: Some(found),
            expected: access,
        })
    };
    let shell_typed = ask(world.infer(here.part(shell, context, None))).await?;
    let shell_typed = parts.part(shell_typed);
    let shell_type = shell_typed.type_(world);
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(shell_read(
            here.in_run(region),
            shell_type,
            (access, content, part),
        ))
    };
    let (budget, (shell_read, whole, value)) = stepped(asked, budget, step, world).await?;
    let [cell, address, held, shell_part, taken, _] = shell_read;
    let needed = [
        (context, cell, of),
        (context, address, at),
        (context, shell_part, part),
    ];
    let derived = cut_pieces(asked, (of, value, whole), world).await?;
    if derived.len() != pieces.len() {
        return Err(refuse(Wrong::Mend));
    }
    // The tokens the shell names, against the fields of its content.
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(shell_names(here.in_run(region), (taken, held)))
    };
    let (mut budget, names, held_value) = {
        let (budget, (names, held_value)) = stepped(asked, budget, step, world).await?;
        let names = Array::of(names.into_iter().map(|(_, token)| token), world);
        (budget, names, held_value)
    };
    let before = match held_value {
        Some(Some(value)) => cut_pieces(asked, (of, Some(value), whole), world).await?,
        _ => Array::new(),
    };
    let known = {
        let mut names = names.read(world).iter().copied();
        let mut known = Vec::new();
        for old in before.read(world) {
            if let Piece::Token {
                field,
                value,
                single: false,
                ..
            } = *old
            {
                let name = names.next().ok_or_else(|| refuse(Wrong::Mend))?;
                known.push((field, value, name));
            }
        }
        Array::of(known, world)
    };
    fits_each(asked, Array::of(needed, world), world).await?;
    let taken = Stands::Taken(At::item(asked, access));
    parts = place(asked, (parts, shell_typed, taken), world).await?;
    parts = event(asked, (parts, Event::Moves), world).await?;
    for position in indices(0..derived.len()) {
        let expected = derived.read(world)[position];
        let term = pieces.get(position);
        let given = ask(world.infer(here.part(term, context, None))).await?;
        let given = parts.part(given);
        let given_type = given.type_(world);
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(piece_stands(
                here.in_run(region),
                context,
                given_type,
                expected,
                [of, at, part],
            ))
        };
        let needed = {
            let (spent, needed) = stepped(asked, budget, step, world).await?;
            budget = spent;
            Array::of(needed, world)
        };
        fits_each(asked, needed, world).await?;
        if let Piece::Token {
            field,
            value,
            single: false,
            ..
        } = expected
        {
            let old = known
                .read(world)
                .iter()
                .find(|(at, ..)| *at == field)
                .map(|&(_, old, name)| (old, name));
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(token_holds(
                    here.in_run(region),
                    (context, term),
                    value,
                    old,
                ))
            };
            let holds;
            (budget, holds) = computed(asked, budget, step, world).await?;
            if !holds {
                return Err(refuse(Wrong::Mend));
            }
        }
        parts = place(asked, (parts, given, taken), world).await?;
    }
    answer(asked, (parts, access), world).await
}

/// Whether the token `term`, read in `context`, is `value`, or `value`
/// is `old` and the token its name.
#[waits]
fn token_holds<'w, 'b>(
    here: Here<'w, 'b>,
    (context, term): (Context, Term),
    value: Value,
    old: Option<(Value, Value)>,
) -> Result<bool, Wrong> {
    let token = here.evaluate(context, term).await?;
    let reader = here.reader();
    let mut holds = as_it_stands(reader, token, value).await?;
    if !holds && let Some((old, name)) = old {
        holds =
            as_it_stands(reader, value, old).await? && as_it_stands(reader, token, name).await?;
    }
    Ok(holds)
}

/// The tokens the shell names in `taken`, and what the content `held`
/// holds.
#[waits]
fn shell_names<'w, 'b>(
    here: Here<'w, 'b>,
    (taken, held): (Value, Value),
) -> Result<(Vec<(Value, Value)>, Option<Option<Value>>), Refusal> {
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let names = named_pieces(reader, taken)
        .await
        .map_err(refuse)?
        .map(|names| here.freeze(&names))
        .ok_or_else(|| refuse(Wrong::Mend))?;
    let held_value = content_value(reader, held).await.map_err(refuse)?;
    Ok((names.to_vec(), held_value))
}

/// The parts of the shell `shell_type` of a mend of `access`, of
/// `content` and `part`, which keeps no constructor and holds the content
/// or is the whole; whether the part is the whole, and the value the
/// content holds.
#[waits]
fn shell_read<'w, 'b>(
    here: Here<'w, 'b>,
    shell_type: Value,
    (access, content, part): (Value, Value, Value),
) -> Result<([Value; 6], bool, Option<Value>), Refusal> {
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let mismatch = move |found| {
        refuse(Wrong::Mismatch {
            found: Some(found),
            expected: access,
        })
    };
    let shell = shell_parts(reader, shell_type)
        .await
        .map_err(refuse)?
        .ok_or_else(|| mismatch(shell_type))?;
    let [_, _, held, _, _, kept] = shell;
    if !matches!(
        constructed(reader, kept).await.map_err(refuse)?,
        Some((0, _))
    ) {
        return Err(refuse(Wrong::Mend));
    }
    let whole = is_whole(reader, access, part).await.map_err(refuse)?;
    let same = as_it_stands(reader, content, held).await.map_err(refuse)?;
    if !same && !whole {
        return Err(refuse(Wrong::Mend));
    }
    let value = content_value(reader, content)
        .await
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Cut))?;
    Ok((shell, whole, value))
}

/// The access `type_`, of type `access_type` checked to be a type, and
/// its cell type, address, content and part.
#[waits]
fn access_stated<'w, 'b>(
    here: Here<'w, 'b>,
    (access_type, context, type_): (Value, Context, Term),
) -> Result<(Value, [Value; 4]), Refusal> {
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    here.sort_level(access_type).await.map_err(refuse)?;
    let access = here.evaluate(context, type_).await.map_err(refuse)?;
    let parts = access_parts(reader, access)
        .await
        .map_err(refuse)?
        .ok_or_else(|| {
            refuse(Wrong::Mismatch {
                found: Some(access),
                expected: access,
            })
        })?;
    Ok((access, parts))
}

/// What the cut of an access to a cell of type `of`, holding `value`
/// where it is not empty, at a part the whole or not, gives for each
/// field: the class of each field's type is asked, read at the content.
#[rule]
fn cut_pieces<'w, 'b>(
    asked: Asked,
    (of, value, whole): (Value, Option<Value>, bool),
    world: &'w World<'b>,
) -> Result<Array<Piece>, Refusal> {
    let here = Here::new(world, asked);
    let _refuse = move |wrong| here.refuse(wrong);
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(frames_of(here.in_run(region), (of, value)))
    };
    // What each binder mentions before it, laid end to end, and where
    // each binder's starts.
    let (mut budget, reader, parameters, binders, mentioned, starts) = {
        let (budget, (read, parameters, binders, mentioned)) =
            stepped(asked, Budget::new(), step, world).await?;
        let reader = Reader::of(world, read);
        let starts = mentioned.iter().scan(0, |start, before: &Vec<usize>| {
            let at = *start;
            *start += before.len();
            Some((at, before.len()))
        });
        let starts = Array::of(starts, world);
        let mentioned = Array::of(mentioned.into_iter().flatten(), world);
        (
            budget,
            reader,
            parameters,
            Array::of(binders, world),
            mentioned,
            starts,
        )
    };
    let context = reader.context;
    let mut pieces = Array::new();
    for position in indices(parameters..binders.len()) {
        let binder = binders.read(world)[position];
        let field = (position - parameters) as u32;
        let class = ask(world.property(Property::Class, binder.type_, context, asked.clock))
            .await
            .map_err(|refusal| world.placed(asked, refusal))?;
        let class = TypeClass::of_word(class.0);
        let erased = matches!(binder.mark, Some(Class::Ghost | Class::Tracked));
        if !erased && class.in_program == Answer::Yes {
            let value = value.map(|_| {
                let (start, count) = starts.read(world)[position];
                let mentioned = &mentioned.read(world)[start..start + count];
                if mentioned.is_empty() {
                    binder.variable
                } else {
                    let mut given: Vec<Value> = mentioned
                        .iter()
                        .map(|&before| binders.read(world)[before].variable)
                        .collect();
                    given.push(binder.variable);
                    world.store.value(Node::Tuple(world.store.values(&given)))
                }
            });
            let cell = Piece::Cell {
                field,
                position,
                value,
            };
            pieces = pieces.with(cell, world);
            continue;
        }
        let tracked = binder.mark == Some(Class::Tracked)
            || (class.in_program == Answer::No && class.used_once == Answer::Yes);
        if !tracked || value.is_none() {
            continue;
        }
        let proposition = class.proposition;
        let step = move |root: Root<'_, 'w>| {
            let region = root.region();
            root.begin(token_piece(
                (here.in_run(region), reader.in_run(region)),
                binder.type_,
                (whole, proposition),
            ))
        };
        let (scaled, single);
        (budget, (scaled, single)) = stepped(asked, budget, step, world).await?;
        let token = Piece::Token {
            field,
            type_: binder.type_,
            value: binder.variable,
            single,
            scaled,
        };
        pieces = pieces.with(token, world);
    }
    Ok(pieces)
}

/// The place of the part of a token of `type_` that comes out below the
/// whole, and whether the token is of one value: a `proposition`, or as
/// its former declares.
#[waits]
fn token_piece<'w, 'b>(
    (here, reader): (Here<'w, 'b>, Reader<'w, 'b>),
    type_: Value,
    (whole, proposition): (bool, bool),
) -> Result<(Option<usize>, bool), Refusal> {
    let refuse = move |wrong| here.refuse(wrong);
    let scaled = if whole {
        None
    } else {
        // Below the whole only a token that has a part comes out.
        let position = part_position(reader, type_)
            .await
            .map_err(refuse)?
            .ok_or_else(|| refuse(Wrong::Cut))?;
        Some(position)
    };
    let single = proposition || token_former(reader, type_).await.map_err(refuse)?;
    Ok((scaled, single))
}

/// That each found type fits where its expected one is asked, in its
/// context.
/// The frame of the cell type `of` at `value`, read as `of` is read
/// fresh: its reader, its parameters and its binders, and what each
/// binder of the fresh frame mentions before it.
#[waits]
fn frames_of<'w, 'b>(
    here: Here<'w, 'b>,
    (of, value): (Value, Option<Value>),
) -> Result<(ReadUnder<()>, usize, Vec<FrameBinder>, Vec<Vec<usize>>), Refusal> {
    let reader = here.reader();
    let refuse = move |wrong| here.refuse(wrong);
    let (fresh_reader, fresh) = match reader.frame(of).await.map_err(refuse)? {
        Some(fresh) => (fresh.reader, here.freeze(&fresh.binders)),
        None => return Err(refuse(Wrong::Cut)),
    };
    let (frame_reader, parameters, binders) =
        match reader.frame_at(of, value).await.map_err(refuse)? {
            Some(frame) => (frame.reader, frame.parameters, here.freeze(&frame.binders)),
            None => return Err(refuse(Wrong::Cut)),
        };
    if binders.len() != fresh.len() {
        return Err(refuse(Wrong::Cut));
    }
    let mut mentioned: Chain<&[usize]> = Chain::EMPTY;
    for position in 0..fresh.len() {
        let before = crate::cells::mentioned_before(fresh_reader, fresh, position)
            .await
            .map_err(refuse)?;
        mentioned = mentioned.with(here, here.freeze(&before));
    }
    let mut mentioned: Vec<Vec<usize>> = mentioned.last_first().map(<[usize]>::to_vec).collect();
    mentioned.reverse();
    Ok((
        frame_reader.under(()),
        parameters,
        binders.to_vec(),
        mentioned,
    ))
}

#[rule]
fn fits_each<'w, 'b>(
    asked: Asked,
    needed: Array<(crate::world::Context, Value, Value)>,
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    for at in indices(0..needed.len()) {
        let (context, found, expected) = needed.read(world)[at];
        require_that(world.fits_where(asked, (context, found, expected))).await;
    }
    Ok(())
}

/// That a type stated for a piece of a cut, or found of a part a mend
/// takes, read in `context`, is the piece: of a cell, the access to the
/// cell of its field at the address, of the cell type, holding its value
/// and of the part; of a token, its type, its part scaled where it is.
/// The questions of levels it needs.
#[waits]
fn piece_stands<'w, 'b>(
    here: Here<'w, 'b>,
    context: crate::world::Context,
    stated: Value,
    piece: Piece,
    [of, at, part]: [Value; 3],
) -> Result<Vec<(crate::world::Context, Value, Value)>, Refusal> {
    let refuse = move |wrong| here.refuse(wrong);
    let reader = here.reader_in(context);
    let mut needed: &[(crate::world::Context, Value, Value)] = &[];
    match piece {
        Piece::Cell {
            field,
            position,
            value,
        } => {
            let [cell_type, address, content, held] = access_parts(reader, stated)
                .await
                .map_err(refuse)?
                .ok_or_else(|| refuse(Wrong::Cut))?;
            let (fresh_reader, binders) = match reader.frame(of).await.map_err(refuse)? {
                Some(fresh) => (fresh.reader, here.freeze(&fresh.binders)),
                None => return Err(refuse(Wrong::Cut)),
            };
            if position >= binders.len() {
                return Err(refuse(Wrong::Cut));
            }
            let binder = binders[position];
            if crate::cells::mentioned_before(fresh_reader, binders, position)
                .await
                .map_err(refuse)?
                .is_empty()
            {
                needed = here.with(needed, (context, binder.type_, cell_type));
            } else {
                for each in cell_stands(here, of, field, cell_type).await? {
                    needed = here.with(needed, each);
                }
            }
            let (address_of, number) = reader
                .field_of(address)
                .await
                .map_err(refuse)?
                .ok_or_else(|| refuse(Wrong::Cut))?;
            if number != field {
                return Err(refuse(Wrong::Cut));
            }
            needed = here.with(needed, (context, address_of, at));
            needed = here.with(needed, (context, part, held));
            match (content_value(reader, content).await.map_err(refuse)?, value) {
                (Some(None), None) => {}
                (Some(Some(stated)), Some(value)) => {
                    needed = here.with(needed, (context, value, stated));
                }
                _ => return Err(refuse(Wrong::Cut)),
            }
        }
        Piece::Token {
            type_,
            scaled: None,
            ..
        } => needed = here.with(needed, (context, type_, stated)),
        Piece::Token {
            type_,
            scaled: Some(position),
            ..
        } => {
            let own = reader.weak_head(type_).await.map_err(refuse)?;
            let given = reader.weak_head(stated).await.map_err(refuse)?;
            let (mine, theirs) = match (reader.applied(own), reader.applied(given)) {
                (Some((own, _, mine)), Some((given, _, theirs)))
                    if own == given && mine.len() == theirs.len() =>
                {
                    (here.freeze(&mine), here.freeze(&theirs))
                }
                _ => return Err(refuse(Wrong::Cut)),
            };
            for at in 0..mine.len() {
                let (mine, theirs) = (mine[at], theirs[at]);
                if at == position {
                    if !part_product(reader, theirs, part, mine)
                        .await
                        .map_err(refuse)?
                    {
                        return Err(refuse(Wrong::Cut));
                    }
                } else {
                    needed = here.with(needed, (context, mine, theirs));
                }
            }
        }
    }
    Ok(needed.to_vec())
}

/// That a type stated for the shell of a cut, read in `context`, is the
/// shell of the access: at its cell type, address, content and part,
/// keeping no constructor, and naming in `taken`, in order, each token
/// out of more than one value. The questions of levels it needs.
#[waits]
fn shell_stands<'w, 'b, 'a>(
    here: Here<'w, 'b>,
    context: crate::world::Context,
    stated: Value,
    access: [Value; 4],
    named: &'a [(Value, Value)],
) -> Result<Vec<(crate::world::Context, Value, Value)>, Refusal> {
    let refuse = move |wrong| here.refuse(wrong);
    let reader = here.reader_in(context);
    let [cell, at, content, part, taken, kept] = shell_parts(reader, stated)
        .await
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Cut))?;
    let mut needed: &[(crate::world::Context, Value, Value)] = &[];
    for (found, expected) in [cell, at, content, part].into_iter().zip(access) {
        needed = here.with(needed, (context, expected, found));
    }
    if !matches!(
        constructed(reader, kept).await.map_err(refuse)?,
        Some((0, _))
    ) {
        return Err(refuse(Wrong::Cut));
    }
    let items = named_pieces(reader, taken)
        .await
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Cut))?;
    if items.len() != named.len() {
        return Err(refuse(Wrong::Cut));
    }
    for (&(type_, token), (stated_type, stated_token)) in named.iter().zip(items) {
        needed = here.with(needed, (context, type_, stated_type));
        needed = here.with(needed, (context, token, stated_token));
    }
    Ok(needed.to_vec())
}

/// The arguments of a declared former of memory applied, where it is
/// `memory` with `N` of them.
#[waits]
fn memory_parts<'w, 'b, const N: usize>(
    reader: Reader<'w, 'b>,
    type_: Value,
    memory: MemoryFormer,
) -> Result<Option<[Value; N]>, Wrong> {
    Ok(match reader.table_former(type_).await? {
        Some((
            _,
            _,
            Known::Former {
                memory: Some(found),
                ..
            },
            arguments,
        )) if found == memory => arguments.try_into().ok(),
        _ => None,
    })
}

/// The cell type, the address, the content and the part of an access.
#[waits]
fn access_parts<'w, 'b>(reader: Reader<'w, 'b>, type_: Value) -> Result<Option<[Value; 4]>, Wrong> {
    memory_parts(reader, type_, MemoryFormer::Access).await
}

/// The cell type, the address, the content, the part, `taken` and `kept`
/// of a shell.
#[waits]
fn shell_parts<'w, 'b>(reader: Reader<'w, 'b>, type_: Value) -> Result<Option<[Value; 6]>, Wrong> {
    memory_parts(reader, type_, MemoryFormer::Shell).await
}

/// The number of the constructor a value is of, at its weak head, and its
/// arguments, parameters first; none where it is no constructor.
#[waits]
fn constructed<'w, 'b>(
    reader: Reader<'w, 'b>,
    value: Value,
) -> Result<Option<(u32, Vec<Value>)>, Wrong> {
    let value = reader.weak_head(value).await?;
    let Some((global, _, arguments)) = reader
        .rigid_parts(value)
        .map(|(global, instance, arguments)| (global, instance, reader.freeze(&arguments)))
    else {
        return Ok(None);
    };
    Ok(match reader.declaration(global).await? {
        Some((Declaration::Constructor { number, .. }, _)) => Some((number, arguments.to_vec())),
        _ => None,
    })
}

/// What a content is: `.Uninitialized` as none, `.Initialized(v)` as
/// `v`; nothing where it is no constructor.
#[waits]
fn content_value<'w, 'b>(
    reader: Reader<'w, 'b>,
    content: Value,
) -> Result<Option<Option<Value>>, Wrong> {
    Ok(match constructed(reader, content).await? {
        Some((0, _)) => Some(None),
        Some((1, fields)) => fields.last().copied().map(Some),
        _ => None,
    })
}

/// The tokens a list of `Piece` names, each its type and the token; none
/// where the list is not written out. A loop over the list.
#[waits]
fn named_pieces<'w, 'b>(
    reader: Reader<'w, 'b>,
    list: Value,
) -> Result<Option<Vec<(Value, Value)>>, Wrong> {
    let mut items: &[(Value, Value)] = &[];
    let mut at = list;
    loop {
        let next = match constructed(reader, at).await? {
            Some((0, _)) => None,
            Some((1, fields)) if fields.len() >= 2 => {
                Some((fields[fields.len() - 2], fields[fields.len() - 1]))
            }
            _ => return Ok(None),
        };
        let Some((item, rest)) = next else {
            return Ok(Some(items.to_vec()));
        };
        let (type_, token) = match constructed(reader, item).await? {
            Some((0, piece)) => match piece[..] {
                [.., type_, token] => (type_, token),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        items = reader.with(items, (type_, token));
        at = rest;
    }
}

/// Whether the part of an access is the whole: the default its former
/// gives the binder of its part.
#[waits]
fn is_whole<'w, 'b>(reader: Reader<'w, 'b>, access: Value, part: Value) -> Result<bool, Wrong> {
    let access = reader.weak_head(access).await?;
    let (source, environment, instance, default) = {
        let Some((former, instance, arguments)) = reader
            .applied(access)
            .map(|(former, instance, arguments)| (former, instance, reader.freeze(&arguments)))
        else {
            return Ok(false);
        };
        let Some((declaration, source)) = reader.declaration_whole(former).await? else {
            return Ok(false);
        };
        let Form::FunctionType { binders, .. } =
            reader.world.source(source).form(declaration.type_())
        else {
            return Ok(false);
        };
        let position = arguments.len().saturating_sub(1);
        if binders.len() != arguments.len() {
            return Ok(false);
        }
        let Default::Given(default) = binders.get(position).default else {
            return Ok(false);
        };
        let environment = reader.extended(Environment::EMPTY, &arguments[..position]);
        (source, environment, instance, default)
    };
    let whole = reader
        .evaluate(source, instance, environment, default)
        .await?;
    as_it_stands(reader, part, whole).await
}

/// Whether two values convert, with their levels aside.
#[waits]
fn as_it_stands<'w, 'b>(reader: Reader<'w, 'b>, left: Value, right: Value) -> Result<bool, Wrong> {
    reader
        .compare(reader.depth, left, right, Comparison::Same)
        .await
}

/// The place of the part among the arguments of a token type: the first
/// binder of its former of type `Part`; none where it has none.
#[waits]
fn part_position<'w, 'b>(reader: Reader<'w, 'b>, type_: Value) -> Result<Option<usize>, Wrong> {
    let type_ = reader.weak_head(type_).await?;
    let Some((former, instance, arguments)) = reader
        .applied(type_)
        .map(|(former, instance, arguments)| (former, instance, reader.freeze(&arguments)))
    else {
        return Ok(None);
    };
    let declared = reader.declared_type(former, instance).await?;
    let Node::FunctionType { closure, .. } = reader.store().node(reader.weak_head(declared).await?)
    else {
        return Ok(None);
    };
    let count = reader.binders(closure).min(arguments.len());
    for at in 0..count {
        let binder = reader.binder_type(closure, &arguments[..at]).await?;
        let binder = reader.weak_head(binder).await?;
        if let Some((global, _, _)) = reader.applied(binder)
            && reader.known(global) == Some(Known::Part)
        {
            return Ok(Some(at));
        }
    }
    Ok(None)
}

/// Whether a value is the product of two parts as written, a call of the
/// product of a fraction type at `outer` and `inner`.
#[waits]
fn part_product<'w, 'b>(
    reader: Reader<'w, 'b>,
    value: Value,
    outer: Value,
    inner: Value,
) -> Result<bool, Wrong> {
    let (first, second) = match reader.operation_of(value).await? {
        Some((Operation::Product { .. }, system, operands)) => {
            match (&operands[..], reader.known(system)) {
                ([first, second], Some(Known::Fraction { .. })) => (*first, *second),
                _ => return Ok(false),
            }
        }
        _ => return Ok(false),
    };
    Ok(as_it_stands(reader, first, outer).await? && as_it_stands(reader, second, inner).await?)
}

/// Whether a type is a token whose two values are one, as its former
/// declares (`language/theory.md`, Tokens): an `external` former of
/// `tracked Type` none of whose binders has the sort `tracked Type`.
#[waits]
fn token_former<'w, 'b>(reader: Reader<'w, 'b>, type_: Value) -> Result<bool, Wrong> {
    let type_ = reader.weak_head(type_).await?;
    let Some((former, instance, arguments)) = reader
        .applied(type_)
        .map(|(former, instance, arguments)| (former, instance, reader.freeze(&arguments)))
    else {
        return Ok(false);
    };
    if !matches!(
        reader.declaration(former).await?,
        Some((Declaration::External { .. }, _))
    ) {
        return Ok(false);
    }
    let declared = reader.declared_type(former, instance).await?;
    let mut head = reader.weak_head(declared).await?;
    if let Node::FunctionType { closure, .. } = reader.store().node(head) {
        let count = reader.binders(closure);
        let given = &arguments[..count.min(arguments.len())];
        for at in 0..given.len() {
            let binder = reader.binder_type(closure, &given[..at]).await?;
            if let Node::Sort {
                class: Some(Class::Tracked),
                ..
            } = reader.store().node(reader.weak_head(binder).await?)
            {
                return Ok(false);
            }
        }
        if given.len() != count {
            return Ok(false);
        }
        head = reader.result(closure, given).await?;
        head = reader.weak_head(head).await?;
    }
    Ok(matches!(
        reader.store().node(head),
        Node::Sort {
            class: Some(Class::Tracked),
            ..
        }
    ))
}
