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

use luminus_rules::{Feature, Refusal, ask, rule};
use luminus_terms::{Class, Declaration, Default, Form, Known, MemoryFormer, Operation, Read};

use crate::World;
use crate::convert::{Comparison, Converting};
use crate::evaluate::{Budget, Reader, Work};
use crate::features::Here;
use crate::features::actions::Acting;
use crate::features::held::Held;
use crate::features::memory::cell_stands;
use crate::features::properties::Property;
use crate::features::properties::class::{Answer, TypeClass};
use crate::features::termination::Reaching;
use crate::features::uses::{Counting, placed};
use crate::questions::Infer;
use crate::values::{Elimination, Environment, Node, Spine, Value};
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
pub(crate) fn infer_cut<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Cut { access, pieces } = world.block.form(asked.term) else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let refuse = move |wrong| here.refuse(wrong);
    let mut budget = Budget::new();
    let typed = ask(world.infer(here.erased(pieces, asked.context))).await?;
    here.sort_level(&mut budget, world.answer(typed).type_)?;
    let stated = here.evaluate(&mut budget, asked.context, pieces)?;
    let access_typed = ask(world.infer(here.part(access, asked.context, None))).await?;
    let access_type = world.answer(access_typed).type_;
    let reader = here.reader();
    let parts = access_parts(reader, &mut budget.work(), access_type)
        .map_err(refuse)?
        .ok_or_else(|| {
            refuse(Wrong::Mismatch {
                found: Some(access_type),
                expected: access_type,
            })
        })?;
    let [of, at, content, part] = parts;
    let whole = is_whole(reader, &mut budget.work(), access_type, part).map_err(refuse)?;
    let value = content_value(reader, &mut budget.work(), content)
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Cut))?;
    let derived = cut_pieces(asked, (of, value, whole), world).await?;
    let head = here.weak_head(&mut budget, stated)?;
    let Node::TupleType(closure) = world.store.node(head) else {
        return Err(refuse(Wrong::Cut));
    };
    if reader.binders(closure) != derived.len() + 1 {
        return Err(refuse(Wrong::Cut));
    }
    let mut values = Vec::with_capacity(derived.len());
    let mut named = Vec::new();
    let mut context = asked.context;
    for piece in derived {
        let binder = here
            .reader_in(context)
            .binder_type(&mut budget.work(), closure, &values)
            .map_err(refuse)?;
        let needed = piece_stands(here, &mut budget, context, binder, piece, [of, at, part])?;
        for holds in needed {
            ask(holds).await?;
        }
        let variable = world.store.variable(world.depth(context));
        context = world.bind(context, binder, None);
        values.push(variable);
        if let Piece::Token {
            type_,
            single: false,
            ..
        } = piece
        {
            named.push((type_, variable));
        }
    }
    let shell = here
        .reader_in(context)
        .binder_type(&mut budget.work(), closure, &values)
        .map_err(refuse)?;
    let needed = shell_stands(here, &mut budget, context, shell, parts, &named)?;
    for holds in needed {
        ask(holds).await?;
    }
    let counting = placed(asked, (Counting::default(), access_typed, stated), world).await?;
    let mut reaching = moved(world);
    token_taken(here, &mut reaching, access_typed)?;
    Ok(here.typed_counted(stated, reaching, Held::default(), counting.uses(world)))
}

/// The mend.
#[rule]
pub(crate) fn infer_mend<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Mend {
        type_,
        shell,
        pieces,
    } = world.block.form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let pieces: Vec<_> = pieces.iter().collect();
    let refuse = move |wrong| here.refuse(wrong);
    let context = asked.context;
    let mut budget = Budget::new();
    let typed = ask(world.infer(here.erased(type_, context))).await?;
    here.sort_level(&mut budget, world.answer(typed).type_)?;
    let access = here.evaluate(&mut budget, context, type_)?;
    let reader = here.reader();
    let mismatch = move |found| {
        refuse(Wrong::Mismatch {
            found: Some(found),
            expected: access,
        })
    };
    let [of, at, content, part] = access_parts(reader, &mut budget.work(), access)
        .map_err(refuse)?
        .ok_or_else(|| mismatch(access))?;
    let shell_typed = ask(world.infer(here.part(shell, context, None))).await?;
    let shell_type = world.answer(shell_typed).type_;
    let [cell, address, held, shell_part, taken, kept] =
        shell_parts(reader, &mut budget.work(), shell_type)
            .map_err(refuse)?
            .ok_or_else(|| mismatch(shell_type))?;
    let mut needed = Vec::new();
    needed.extend(here.fits(&mut budget, context, cell, of)?.question());
    needed.extend(here.fits(&mut budget, context, address, at)?.question());
    needed.extend(
        here.fits(&mut budget, context, shell_part, part)?
            .question(),
    );
    if !matches!(
        constructed(reader, &mut budget.work(), kept).map_err(refuse)?,
        Some((0, _))
    ) {
        return Err(refuse(Wrong::Mend));
    }
    let whole = is_whole(reader, &mut budget.work(), access, part).map_err(refuse)?;
    let same = as_it_stands(reader, &mut budget.work(), content, held).map_err(refuse)?;
    if !same && !whole {
        return Err(refuse(Wrong::Mend));
    }
    let value = content_value(reader, &mut budget.work(), content)
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Cut))?;
    let derived = cut_pieces(asked, (of, value, whole), world).await?;
    if derived.len() != pieces.len() {
        return Err(refuse(Wrong::Mend));
    }
    // The tokens the shell names, against the fields of its content.
    let names = named_pieces(reader, &mut budget.work(), taken)
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Mend))?;
    let held_value = content_value(reader, &mut budget.work(), held).map_err(refuse)?;
    let before = match held_value {
        Some(Some(value)) => cut_pieces(asked, (of, Some(value), whole), world).await?,
        _ => Vec::new(),
    };
    let mut names = names.into_iter().map(|(_, token)| token);
    let mut known = Vec::new();
    for old in &before {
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
    for holds in needed {
        ask(holds).await?;
    }
    let mut counting = placed(asked, (Counting::default(), shell_typed, access), world).await?;
    let mut reaching = moved(world);
    token_taken(here, &mut reaching, shell_typed)?;
    for (position, expected) in derived.into_iter().enumerate() {
        let term = pieces[position];
        let given = ask(world.infer(here.part(term, context, None))).await?;
        let given_type = world.answer(given).type_;
        let needed = piece_stands(
            here,
            &mut budget,
            context,
            given_type,
            expected,
            [of, at, part],
        )?;
        for holds in needed {
            ask(holds).await?;
        }
        if let Piece::Token {
            field,
            value,
            single: false,
            ..
        } = expected
        {
            let token = here.evaluate(&mut budget, context, term)?;
            let reader = here.reader();
            let mut holds =
                as_it_stands(reader, &mut budget.work(), token, value).map_err(refuse)?;
            if !holds && let Some(&(_, old, name)) = known.iter().find(|(at, ..)| *at == field) {
                holds = as_it_stands(reader, &mut budget.work(), value, old).map_err(refuse)?
                    && as_it_stands(reader, &mut budget.work(), token, name).map_err(refuse)?;
            }
            if !holds {
                return Err(refuse(Wrong::Mend));
            }
        }
        counting = placed(asked, (counting, given, access), world).await?;
        token_taken(here, &mut reaching, given)?;
    }
    Ok(here.typed_counted(access, reaching, Held::default(), counting.uses(world)))
}

/// What a move runs itself: a call that is no term, as a call of a
/// tracked function is (rule 6 of Rules).
fn moved(world: &World<'_>) -> Reaching {
    let mut reaching = Reaching::default();
    reaching.add_reached(
        world,
        world.reached_acting(Acting {
            new_value: true,
            ..Acting::NOTHING
        }),
    );
    reaching
}

/// A token a move takes: it runs nothing, as an argument of a tracked
/// function does not.
fn token_taken(here: Here<'_, '_>, reaching: &mut Reaching, typed: Typed) -> Result<(), Refusal> {
    let world = here.world;
    let reached = world.standing(typed);
    here.runs_nothing(reached)?;
    reaching.add_reached(world, world.erased(reached));
    Ok(())
}

/// What the cut of an access to a cell of type `of`, holding `value`
/// where it is not empty, at a part the whole or not, gives for each
/// field: the class of each field's type is asked, read at the content.
#[rule]
fn cut_pieces<'b>(
    asked: Asked,
    (of, value, whole): (Value, Option<Value>, bool),
    world: &World<'b>,
) -> Result<Vec<Piece>, Refusal> {
    let here = Here::new(world, asked);
    let refuse = move |wrong| here.refuse(wrong);
    let mut budget = Budget::new();
    let (reader, parameters, binders, mentioned) = {
        let reader = here.reader();
        let fresh = reader
            .frame(&mut budget.work(), of)
            .map_err(refuse)?
            .ok_or_else(|| refuse(Wrong::Cut))?;
        let frame = reader
            .frame_at(&mut budget.work(), of, value)
            .map_err(refuse)?
            .ok_or_else(|| refuse(Wrong::Cut))?;
        if frame.binders.len() != fresh.binders.len() {
            return Err(refuse(Wrong::Cut));
        }
        let mut mentioned = Vec::with_capacity(fresh.binders.len());
        for position in 0..fresh.binders.len() {
            mentioned.push(
                fresh
                    .mentioned_before(&mut budget.work(), position)
                    .map_err(refuse)?,
            );
        }
        (frame.reader, frame.parameters, frame.binders, mentioned)
    };
    let context = reader.context;
    let mut pieces = Vec::new();
    for position in parameters..binders.len() {
        let binder = binders[position];
        let field = (position - parameters) as u32;
        let class = ask(world.property(Property::Class, binder.type_, context, asked.clock))
            .await
            .map_err(|refusal| world.placed(asked, refusal))?;
        let class = TypeClass::of_word(class.0);
        let erased = matches!(binder.mark, Some(Class::Ghost | Class::Tracked));
        if !erased && class.in_program == Answer::Yes {
            let value = value.map(|_| {
                if mentioned[position].is_empty() {
                    binder.variable
                } else {
                    let mut given: Vec<Value> = mentioned[position]
                        .iter()
                        .map(|&before| binders[before].variable)
                        .collect();
                    given.push(binder.variable);
                    world.store.value(Node::Tuple(world.store.values(&given)))
                }
            });
            pieces.push(Piece::Cell {
                field,
                position,
                value,
            });
            continue;
        }
        let tracked = binder.mark == Some(Class::Tracked)
            || (class.in_program == Answer::No && class.used_once == Answer::Yes);
        if !tracked || value.is_none() {
            continue;
        }
        let scaled = if whole {
            None
        } else {
            // Below the whole only a token that has a part comes out.
            let position = part_position(reader, &mut budget.work(), binder.type_)
                .map_err(refuse)?
                .ok_or_else(|| refuse(Wrong::Cut))?;
            Some(position)
        };
        let single = class.proposition
            || token_former(reader, &mut budget.work(), binder.type_).map_err(refuse)?;
        pieces.push(Piece::Token {
            field,
            type_: binder.type_,
            value: binder.variable,
            single,
            scaled,
        });
    }
    Ok(pieces)
}

/// That a type stated for a piece of a cut, or found of a part a mend
/// takes, read in `context`, is the piece: of a cell, the access to the
/// cell of its field at the address, of the cell type, holding its value
/// and of the part; of a token, its type, its part scaled where it is.
/// The questions of levels it needs.
fn piece_stands(
    here: Here<'_, '_>,
    budget: &mut Budget,
    context: crate::world::Context,
    stated: Value,
    piece: Piece,
    [of, at, part]: [Value; 3],
) -> Result<Vec<crate::features::levels::Holds>, Refusal> {
    let refuse = move |wrong| here.refuse(wrong);
    let reader = here.reader_in(context);
    let mut needed = Vec::new();
    match piece {
        Piece::Cell {
            field,
            position,
            value,
        } => {
            let [cell_type, address, content, held] =
                access_parts(reader, &mut budget.work(), stated)
                    .map_err(refuse)?
                    .ok_or_else(|| refuse(Wrong::Cut))?;
            let fresh = reader
                .frame(&mut budget.work(), of)
                .map_err(refuse)?
                .ok_or_else(|| refuse(Wrong::Cut))?;
            let binder = *fresh
                .binders
                .get(position)
                .ok_or_else(|| refuse(Wrong::Cut))?;
            if fresh
                .mentioned_before(&mut budget.work(), position)
                .map_err(refuse)?
                .is_empty()
            {
                needed.extend(
                    here.fits(budget, context, binder.type_, cell_type)?
                        .question(),
                );
            } else {
                needed.extend(cell_stands(here, budget, of, field, cell_type)?);
            }
            let (address_of, number) = field_of(reader, &mut budget.work(), address)
                .map_err(refuse)?
                .ok_or_else(|| refuse(Wrong::Cut))?;
            if number != field {
                return Err(refuse(Wrong::Cut));
            }
            needed.extend(here.fits(budget, context, address_of, at)?.question());
            needed.extend(here.fits(budget, context, part, held)?.question());
            match (
                content_value(reader, &mut budget.work(), content).map_err(refuse)?,
                value,
            ) {
                (Some(None), None) => {}
                (Some(Some(stated)), Some(value)) => {
                    needed.extend(here.fits(budget, context, value, stated)?.question());
                }
                _ => return Err(refuse(Wrong::Cut)),
            }
        }
        Piece::Token {
            type_,
            scaled: None,
            ..
        } => needed.extend(here.fits(budget, context, type_, stated)?.question()),
        Piece::Token {
            type_,
            scaled: Some(position),
            ..
        } => {
            let own = reader
                .weak_head(&mut budget.work(), type_)
                .map_err(refuse)?;
            let given = reader
                .weak_head(&mut budget.work(), stated)
                .map_err(refuse)?;
            let (Some((own, _, mine)), Some((given, _, theirs))) =
                (reader.applied(own), reader.applied(given))
            else {
                return Err(refuse(Wrong::Cut));
            };
            if own != given || mine.len() != theirs.len() {
                return Err(refuse(Wrong::Cut));
            }
            for (at, (mine, theirs)) in mine.into_iter().zip(theirs).enumerate() {
                if at == position {
                    if !part_product(reader, &mut budget.work(), theirs, part, mine)
                        .map_err(refuse)?
                    {
                        return Err(refuse(Wrong::Cut));
                    }
                } else {
                    needed.extend(here.fits(budget, context, mine, theirs)?.question());
                }
            }
        }
    }
    Ok(needed)
}

/// That a type stated for the shell of a cut, read in `context`, is the
/// shell of the access: at its cell type, address, content and part,
/// keeping no constructor, and naming in `taken`, in order, each token
/// out of more than one value. The questions of levels it needs.
fn shell_stands(
    here: Here<'_, '_>,
    budget: &mut Budget,
    context: crate::world::Context,
    stated: Value,
    access: [Value; 4],
    named: &[(Value, Value)],
) -> Result<Vec<crate::features::levels::Holds>, Refusal> {
    let refuse = move |wrong| here.refuse(wrong);
    let reader = here.reader_in(context);
    let [cell, at, content, part, taken, kept] = shell_parts(reader, &mut budget.work(), stated)
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Cut))?;
    let mut needed = Vec::new();
    for (found, expected) in [cell, at, content, part].into_iter().zip(access) {
        needed.extend(here.fits(budget, context, expected, found)?.question());
    }
    if !matches!(
        constructed(reader, &mut budget.work(), kept).map_err(refuse)?,
        Some((0, _))
    ) {
        return Err(refuse(Wrong::Cut));
    }
    let items = named_pieces(reader, &mut budget.work(), taken)
        .map_err(refuse)?
        .ok_or_else(|| refuse(Wrong::Cut))?;
    if items.len() != named.len() {
        return Err(refuse(Wrong::Cut));
    }
    for (&(type_, token), (stated_type, stated_token)) in named.iter().zip(items) {
        needed.extend(here.fits(budget, context, type_, stated_type)?.question());
        needed.extend(here.fits(budget, context, token, stated_token)?.question());
    }
    Ok(needed)
}

/// The arguments of a declared former of memory applied, where it is
/// `memory` with `N` of them.
fn memory_parts<const N: usize>(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    type_: Value,
    memory: MemoryFormer,
) -> Result<Option<[Value; N]>, Wrong> {
    Ok(match reader.table_former(work, type_)? {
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
fn access_parts(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    type_: Value,
) -> Result<Option<[Value; 4]>, Wrong> {
    memory_parts(reader, work, type_, MemoryFormer::Access)
}

/// The cell type, the address, the content, the part, `taken` and `kept`
/// of a shell.
fn shell_parts(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    type_: Value,
) -> Result<Option<[Value; 6]>, Wrong> {
    memory_parts(reader, work, type_, MemoryFormer::Shell)
}

/// The number of the constructor a value is of, at its weak head, and its
/// arguments, parameters first; none where it is no constructor.
fn constructed(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    value: Value,
) -> Result<Option<(u32, Vec<Value>)>, Wrong> {
    let value = reader.weak_head(work, value)?;
    let Some((global, _, arguments)) = reader.rigid_parts(value) else {
        return Ok(None);
    };
    Ok(match reader.declaration(global) {
        Some(Declaration::Constructor { number, .. }) => Some((number, arguments)),
        _ => None,
    })
}

/// What a content is: `.Uninitialized` as none, `.Initialized(v)` as
/// `v`; nothing where it is no constructor.
fn content_value(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    content: Value,
) -> Result<Option<Option<Value>>, Wrong> {
    Ok(match constructed(reader, work, content)? {
        Some((0, _)) => Some(None),
        Some((1, fields)) => fields.last().copied().map(Some),
        _ => None,
    })
}

/// The tokens a list of `Piece` names, each its type and the token; none
/// where the list is not written out. A loop over the list.
fn named_pieces(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    list: Value,
) -> Result<Option<Vec<(Value, Value)>>, Wrong> {
    let mut items = Vec::new();
    let mut at = list;
    loop {
        match constructed(reader, work, at)? {
            Some((0, _)) => return Ok(Some(items)),
            Some((1, fields)) if fields.len() >= 2 => {
                let (item, rest) = (fields[fields.len() - 2], fields[fields.len() - 1]);
                let Some((0, piece)) = constructed(reader, work, item)? else {
                    return Ok(None);
                };
                let [.., type_, token] = piece[..] else {
                    return Ok(None);
                };
                items.push((type_, token));
                at = rest;
            }
            _ => return Ok(None),
        }
    }
}

/// Whether the part of an access is the whole: the default its former
/// gives the binder of its part.
fn is_whole(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    access: Value,
    part: Value,
) -> Result<bool, Wrong> {
    let access = reader.weak_head(work, access)?;
    let Some((former, instance, arguments)) = reader.applied(access) else {
        return Ok(false);
    };
    let block = reader.world.source(former.source);
    let Some(declaration) = block.declaration(former.member) else {
        return Ok(false);
    };
    let Form::FunctionType { binders, .. } = block.form(declaration.type_()) else {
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
    let whole = reader.evaluate(work, former.source, instance, environment, default)?;
    as_it_stands(reader, work, part, whole)
}

/// Whether two values convert, with their levels aside.
fn as_it_stands(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    left: Value,
    right: Value,
) -> Result<bool, Wrong> {
    Converting::levels_aside(reader).compare(work, reader.depth, left, right, Comparison::Same)
}

/// The address a field address is of, and the number of its field; none
/// for any other value.
fn field_of(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    address: Value,
) -> Result<Option<(Value, u32)>, Wrong> {
    let store = reader.store();
    let address = reader.weak_head(work, address)?;
    let Node::Waits { head, spine } = store.node(address) else {
        return Ok(None);
    };
    let mut eliminations = store.eliminations(spine);
    let Some(Elimination::Field { field, .. }) = eliminations.pop() else {
        return Ok(None);
    };
    let spine = eliminations
        .into_iter()
        .fold(Spine::NONE, |spine, elimination| {
            store.extend(spine, elimination)
        });
    Ok(Some((store.value(Node::Waits { head, spine }), field)))
}

/// The place of the part among the arguments of a token type: the first
/// binder of its former of type `Part`; none where it has none.
fn part_position(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    type_: Value,
) -> Result<Option<usize>, Wrong> {
    let type_ = reader.weak_head(work, type_)?;
    let Some((former, instance, arguments)) = reader.applied(type_) else {
        return Ok(None);
    };
    let declared = reader.declared_type(work, former, instance)?;
    let Node::FunctionType { closure, .. } = reader.store().node(reader.weak_head(work, declared)?)
    else {
        return Ok(None);
    };
    let count = reader.binders(closure).min(arguments.len());
    for at in 0..count {
        let binder = reader.binder_type(work, closure, &arguments[..at])?;
        let binder = reader.weak_head(work, binder)?;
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
fn part_product(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    value: Value,
    outer: Value,
    inner: Value,
) -> Result<bool, Wrong> {
    let Some((Operation::Product { .. }, system, operands)) = reader.operation_of(value) else {
        return Ok(false);
    };
    let ([first, second], Some(Known::Fraction { .. })) = (&operands[..], reader.known(system))
    else {
        return Ok(false);
    };
    Ok(as_it_stands(reader, work, *first, outer)? && as_it_stands(reader, work, *second, inner)?)
}

/// Whether a type is a token whose two values are one, as its former
/// declares (`language/theory.md`, Tokens): an `external` former of
/// `tracked Type` none of whose binders has the sort `tracked Type`.
fn token_former(reader: Reader<'_, '_>, work: &mut Work<'_>, type_: Value) -> Result<bool, Wrong> {
    let type_ = reader.weak_head(work, type_)?;
    let Some((former, instance, arguments)) = reader.applied(type_) else {
        return Ok(false);
    };
    if !matches!(
        reader.declaration(former),
        Some(Declaration::External { .. })
    ) {
        return Ok(false);
    }
    let declared = reader.declared_type(work, former, instance)?;
    let mut head = reader.weak_head(work, declared)?;
    let mut given = arguments;
    if let Node::FunctionType { closure, .. } = reader.store().node(head) {
        let count = reader.binders(closure);
        given.truncate(count);
        for at in 0..given.len() {
            let binder = reader.binder_type(work, closure, &given[..at])?;
            if let Node::Sort {
                class: Some(Class::Tracked),
                ..
            } = reader.store().node(reader.weak_head(work, binder)?)
            {
                return Ok(false);
            }
        }
        if given.len() != count {
            return Ok(false);
        }
        head = reader.result(work, closure, &given)?;
        head = reader.weak_head(work, head)?;
    }
    Ok(matches!(
        reader.store().node(head),
        Node::Sort {
            class: Some(Class::Tracked),
            ..
        }
    ))
}
