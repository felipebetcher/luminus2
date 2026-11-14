//! The cut and the mend of an access to a record by field
//! (`language/memory.md`, A record in a cell; `language/tokens.md`,
//! Cutting and mending), as the search writes them.
//!
//! Each is a statement in front of the one in work, as any move is
//! (`tokens.rs`, `moved`): the cut takes an access and is opened into the
//! access to the cell of each field in the program, each `tracked` field
//! of the content and the shell; the mend takes the shell and those
//! pieces and gives the access back. What each gives is the kernel's
//! (`luminus_kernel`, `cells.rs`, `cut_pieces`): the type the form states
//! is written from it here, through the rules, and the kernel's rule
//! derives it again and compares.
//!
//! Time: O(the fields of the record) a cut or a mend, each piece one
//! value written back.

use luminus_kernel::{BinderPart, DefaultPart, Fresh, Piece, Shape, Typed, Value};
use luminus_syntax::Node;
use luminus_terms::Unknown;

use crate::elaboration::{Ck, Elab, Stop};
use crate::library::Name;
use crate::tokens::{Held, held_local, memory_value, no_room, token_walked};

/// A member of the library by name, imported, at its arguments.
fn library_at(
    check: &mut Ck<'_>,
    name: Name,
    arguments: &[Value<Unknown>],
) -> Elab<Value<Unknown>> {
    let now = check.run().statement_index;
    let found =
        check
            .run_mut()
            .library_member_of(crate::names::LibraryModule::Memory, name, Some(now));
    let Some((block, member)) = found else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let target = check.run_mut().import(block, member);
    Ok(check.member_at(target, arguments)?)
}

/// The constructor `number` of a `type` of the library, at its
/// arguments, parameters first.
fn constructor_at(
    check: &mut Ck<'_>,
    name: Name,
    number: usize,
    arguments: &[Value<Unknown>],
) -> Elab<Value<Unknown>> {
    let now = check.run().statement_index;
    let found =
        check
            .run_mut()
            .library_member_of(crate::names::LibraryModule::Memory, name, Some(now));
    let Some((block, member)) = found else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let Some(constructor) = check
        .run()
        .constructors(Some(block), member)
        .and_then(|constructors| constructors.get(number))
        .map(|constructor| constructor.member)
    else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let target = check.run_mut().import(block, constructor);
    Ok(check.member_at(target, arguments)?)
}

/// The content of a cell of type `of`: `.Uninitialized`, or
/// `.Initialized(value)`.
pub(crate) fn content(
    check: &mut Ck<'_>,
    of: Value<Unknown>,
    value: Option<Value<Unknown>>,
) -> Elab<Value<Unknown>> {
    match value {
        None => constructor_at(check, Name::Content, 0, &[of]),
        Some(value) => constructor_at(check, Name::Content, 1, &[of, value]),
    }
}

/// The address of a field of the record at `at`, as a value, written
/// through the kernel's rule where nothing is counted.
pub(crate) fn field_address(
    check: &mut Ck<'_>,
    at: Value<Unknown>,
    field: u32,
    cell: Value<Unknown>,
) -> Elab<Value<Unknown>> {
    let pointer =
        memory_value(check, Name::Pointer, &[cell])?.ok_or(luminus_kernel::Wrong::Malformed)?;
    let typed = check.computed(|check| {
        let at = check.written_typed(at)?;
        check.field_address(Fresh::NEW, at, field, |check| {
            Ok::<_, Stop>(check.written_typed(pointer)?)
        })
    })?;
    Ok(check.value(&typed.part())?)
}

/// The type of a piece of a cut of the access at `at` of the part
/// `part`.
fn piece_type(
    check: &mut Ck<'_>,
    of: Value<Unknown>,
    at: Value<Unknown>,
    part: Value<Unknown>,
    piece: Piece<Unknown>,
) -> Elab<Value<Unknown>> {
    match piece {
        Piece::Cell { field, cell, value } => {
            let cell = crate::cells::cell_type(check, of, field, cell)?;
            let address = field_address(check, at, field, cell)?;
            let content = content(check, cell, value)?;
            library_at(check, Name::Access, &[cell, address, content, part])
        }
        Piece::Token { type_, .. } => Ok(type_),
    }
}

/// The shell of a cut of an access of cell type, address, content and
/// part `access`, naming each token of `named`, its type and the token,
/// and keeping no constructor.
fn shell_type(
    check: &mut Ck<'_>,
    access: [Value<Unknown>; 4],
    named: &[(Value<Unknown>, Value<Unknown>)],
) -> Elab<Value<Unknown>> {
    let piece = library_at(check, Name::NamedPiece, &[])?;
    let mut taken = constructor_at(check, Name::List, 0, &[piece])?;
    for &(type_, token) in named.iter().rev() {
        let item = constructor_at(check, Name::NamedPiece, 0, &[type_, token])?;
        taken = constructor_at(check, Name::List, 1, &[piece, item, taken])?;
    }
    let natural = crate::contents::library_value(check, Name::Natural, &[])?
        .ok_or(luminus_kernel::Wrong::Malformed)?;
    let kept = constructor_at(check, Name::Option, 0, &[natural])?;
    let [of, at, held, part] = access;
    library_at(check, Name::Shell, &[of, at, held, part, taken, kept])
}

/// The tuple type of the pieces of a cut, written through the rule of a
/// tuple type: each piece, then the shell, which names each token that
/// is not single by the variable of its binder.
fn pieces_type(
    check: &mut Ck<'_>,
    access: [Value<Unknown>; 4],
    pieces: &[Piece<Unknown>],
) -> Elab<Typed<Unknown>> {
    let [of, at, _, part] = access;
    let bound = std::sync::Mutex::new(Vec::with_capacity(pieces.len()));
    let count = pieces.len() + 1;
    let depth = check.run().scope.len();
    let typed = check.tuple_type(
        Fresh::NEW,
        count,
        |check, position, _| {
            let type_ = match pieces.get(position) {
                Some(&piece) => piece_type(check, of, at, part, piece)?,
                None => {
                    let variables = bound.lock().map_err(|_| luminus_kernel::Wrong::Malformed)?;
                    let named: Vec<(Value<Unknown>, Value<Unknown>)> = pieces
                        .iter()
                        .zip(variables.iter())
                        .filter_map(|(piece, &variable)| match *piece {
                            Piece::Token {
                                type_,
                                single: false,
                                ..
                            } => Some((type_, variable)),
                            _ => None,
                        })
                        .collect();
                    drop(variables);
                    shell_type(check, access, &named)?
                }
            };
            Ok::<_, Stop>(BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check.written_typed(type_)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, variable| {
            // Each piece is in scope for the shell, which names it.
            check.run_mut().enter_marked(None, variable, None);
            if let Ok(mut variables) = bound.lock() {
                variables.push(variable);
            }
        },
    );
    check.run_mut().leave(depth);
    typed
}

/// A cut of a token, written in front of the statement in work: the
/// pieces the kernel says it gives, each with the token it is opened
/// into; the shell comes into scope with no name.
pub(crate) fn cut(
    check: &mut Ck<'_>,
    node: Node,
    held: &Held,
) -> Elab<Vec<(Piece<Unknown>, Held)>> {
    let Some(access) = check.access_parts(held.type_)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let [of, _, held_content, part] = access;
    // A record whose constructor the module may not write is not cut
    // (`language/memory.md`, A record in a cell).
    if let Some(record) = check.cell_record(of)?
        && crate::unify::private_constructor(check, record)?
    {
        return Err(check.run_mut().error(
            luminus_diagnostics::Code::TokensOpenedOutsideModule,
            crate::elaboration::node(node),
            luminus_diagnostics::Message::new(
                "the cell holds a record whose constructor only its module writes: only that module reaches its fields",
            ),
        ));
    }
    let whole = check.is_whole(held.type_, part)?;
    let pieces = check.cut_pieces(of, held_content, whole)?;
    let Some(statement) = crate::front::statement_began(check) else {
        return Err(no_room(check, node));
    };
    let count = pieces.len() + 1;
    let token = token_walked(check, held)?;
    let made = check.in_front(statement, token, |check, token| {
        let began = check.began();
        let cut = check.cut(
            Fresh::NEW,
            |check| pieces_type(check, access, &pieces),
            |_| Ok(token.part()),
        )?;
        crate::front::opened(check, node, &began, cut, count)
    })?;
    let Some(locals) = made.filter(|locals| locals.len() == count) else {
        return Err(no_room(check, node));
    };
    let mut out = Vec::with_capacity(pieces.len());
    for (&piece, &local) in pieces.iter().zip(&locals) {
        out.push((piece, held_local(check, local)?));
    }
    Ok(out)
}

/// A mend, written in front of the statement in work: the shell and a
/// token for each piece the cut of `content` gives, in order, into the
/// access holding `content`.
pub(crate) fn mend(
    check: &mut Ck<'_>,
    node: Node,
    shell: &Held,
    content: Value<Unknown>,
    pieces: Vec<Held>,
) -> Elab<Held> {
    let Some([of, at, _, part, _, _]) = check.shell_parts(shell.type_)? else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    let access = library_at(check, Name::Access, &[of, at, content, part])?;
    let Some(statement) = crate::front::statement_began(check) else {
        return Err(no_room(check, node));
    };
    let count = pieces.len();
    let shell = token_walked(check, shell)?;
    let mut walked = Vec::with_capacity(count);
    for piece in &pieces {
        walked.push(Some(token_walked(check, piece)?));
    }
    let made = check.in_front(statement, (shell, walked), |check, (shell, mut walked)| {
        let began = check.began();
        let mend = check.mend(
            Fresh::NEW,
            |check| Ok::<_, Stop>(check.written_typed(access)?),
            |_| Ok(shell.part()),
            count,
            |check, position| {
                let _ = check;
                walked[position]
                    .take()
                    .map(luminus_kernel::Walked::part)
                    .ok_or_else(|| Stop::from(luminus_kernel::Wrong::Malformed))
            },
        )?;
        crate::front::opened(check, node, &began, mend, 1)
    })?;
    match made.as_deref() {
        Some(&[local]) => held_local(check, local),
        _ => Err(no_room(check, node)),
    }
}

/// The value of a record of the cell type `of` whose fields are the
/// values given, the erased ones and the parameters a some-type leaves
/// out read off `before`, a value of the same type: what the second mend
/// gives where no content is asked (`language/memory.md`, The mend).
pub(crate) fn record_of(
    check: &mut Ck<'_>,
    of: Value<Unknown>,
    before: Value<Unknown>,
    fields: &[(u32, Value<Unknown>)],
) -> Elab<Option<Value<Unknown>>> {
    let Some(record) = check.cell_record(of)? else {
        return Ok(None);
    };
    // The value of the record within `before`: `before` itself, or the
    // last field of a some-type.
    let outer = match check.weak_head(of)? {
        Value::TupleType(_) if !check.converts_as_it_stands(record, of)? => {
            let count = crate::some::fields(check, of)?.unwrap_or(0);
            Some(count)
        }
        _ => None,
    };
    let inner_before = match outer {
        Some(count) if count > 0 => check.field_of(before, count as u32 - 1)?,
        _ => before,
    };
    let Some((record_fields, _)) = crate::expression::field_signs(check, record)? else {
        return Ok(None);
    };
    let mut values = Vec::with_capacity(record_fields.count);
    for field in 0..record_fields.count as u32 {
        values.push(match fields.iter().find(|(at, _)| *at == field) {
            Some(&(_, value)) => value,
            None => check.field_of(inner_before, field)?,
        });
    }
    let built = match check.weak_head(record)? {
        Value::TupleType(_) => check.tuple_value(&values),
        weak => {
            let (Shape::Rigid(mentioned, arguments), _) = check.shape(weak)? else {
                return Ok(None);
            };
            let Some(constructor) = check
                .run()
                .constructors(mentioned.block, mentioned.member)
                .and_then(|constructors| constructors.first())
                .map(|constructor| constructor.member)
            else {
                return Ok(None);
            };
            let Some(block) = mentioned.block else {
                return Ok(None);
            };
            let target = check.run_mut().import(block, constructor);
            let mut all = Vec::new();
            if let Some(arguments) = arguments {
                for position in 0..arguments.count() {
                    all.push(check.argument_at(arguments, position)?);
                }
            }
            all.extend(values);
            check.member_at(target, &all)?
        }
    };
    Ok(Some(match outer {
        Some(count) if count > 0 => {
            let mut packed = Vec::with_capacity(count);
            for field in 0..count as u32 - 1 {
                packed.push(check.field_of(before, field)?);
            }
            packed.push(built);
            check.tuple_value(&packed)
        }
        _ => built,
    }))
}
