//! The cut and the mend of an access to a record by field
//! (`language/memory.md`, A record in a cell; `language/tokens.md`,
//! Cutting and mending), as the search writes them, and of a token of
//! another former that holds the content of its cell, through its
//! instance of `Shelled`.
//!
//! Each is of a family, the token as a function of its cell's type,
//! address, content and part: an access's is the default `Shell` gives
//! its last binder (`access_family`), another's the one of its instance.
//! A piece of a cell is the family at the field, the shell names the
//! family, and the mend gives the family at what it mends.
//!
//! Each is a statement in front of the one in work, as any move is
//! (`luminus_checker_tokens`, `moved`): the cut takes an access and is opened into the
//! access to the cell of each field in the program, each `tracked` field
//! of the content and the shell; the mend takes the shell and those
//! pieces and gives the access back. What each gives is the rules'
//! (`luminus_rules_typing`, `cut_and_mend.rs`, `cut_pieces`): the type the form states
//! is written from it here, through the rules, and the rule
//! derives it again and compares.
//!
//! What a cut gives is bound by its statement before the one in work
//! takes any of it apart. The content a mend gives is the one the
//! statement asks; where none is asked, the shell's where no piece
//! changed, else the record of what the pieces hold (`record_of`): a
//! field no piece gave, and an erased one whose type is as it was, is
//! the shell's, and any other erased field is decided at the new fields.
//!
//! Not written yet: a mend that waits. A mend whose content asked holds an
//! unknown (`.Initialized(v)` with one in `v`) and whose fields are all in
//! the program waits, where the first mend fails, for the statement that
//! asks it, which fixes the erased fields the mend leaves open from what
//! the statement asks of the record. A mend at the end of a scope does not
//! wait.
//!
//! Time: O(the fields of the record) a cut or a mend, each piece one
//! value written back.

use luminus_abstract_syntax::Node;
use luminus_checker_goals::view::HoldsSearching;
use luminus_checker_state::checker::Checker;
use luminus_checker_unification::view::Asking;
use luminus_checker_unification::view::HoldsAsking;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ValueForm;
use luminus_rules::enumerations::{ContentForm, ListForm, OptionForm};
use luminus_rules::{
    BinderPart, CutPart, CutThroughPart, DefaultPart, Fresh, MendPart, Piece, Typed, Value, Wrong,
};

use crate::moves::held_local;
use crate::moves::token_walked;
use crate::search::errors::no_room;
use crate::view::Tokens;
use luminus_checker_state::checker::node as at_node;
use luminus_checker_state::checker::{Stop, Stopping};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::roles::Played;
use luminus_checker_unification::token_requests::Held;
use luminus_names::role_table::Role;

/// What a cut of a token reads of the library: the shell, its pieces,
/// the list of them and the constructor it keeps (LUS1004 at the cut
/// where the run plays one not).
const CUT: &str = "a cut of a token";

/// A role a cut of a token needs, at the cut.
fn cut_needs<'s>(check: &mut Checker<'s>, node: Node, role: Role) -> Stopping<Played<'s>> {
    check.needed(role, at_node(node), CUT)
}

/// The constructor `number` of the `type` that plays a role, at its
/// arguments, parameters first.
pub(crate) fn constructor_at<'s>(
    check: &mut Asking<'_, 's>,
    played: Played<'s>,
    number: luminus_rules::terms::ConstructorNumber,
    arguments: &[Value],
) -> Stopping<Value> {
    let Some(constructor) = played
        .constructors(&check.checker.members)
        .and_then(|constructors| number.item(constructors))
        .map(|constructor| constructor.member)
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let target = played.of_its_block(check.checker, constructor);
    Ok(luminus_checker_unification::unify::applied(
        check,
        luminus_rules::Callee::Member(target),
        arguments,
    )?
    .0)
}

/// The content of a cell of type `of`: `.Uninitialized`, or
/// `.Initialized(value)`; LUS1004 at `node` where the run plays no
/// `Content`.
pub fn content(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    node: Node,
    of: Value,
    value: Option<Value>,
) -> Stopping<Value> {
    let content = check
        .checker
        .needed(Role::Content, at_node(node), "the content of a cell")?;
    match value {
        None => constructor_at(
            &mut check.asking(),
            content,
            ContentForm::Uninitialized.number(),
            &[of],
        ),
        Some(value) => constructor_at(
            &mut check.asking(),
            content,
            ContentForm::Initialized.number(),
            &[of, value],
        ),
    }
}

/// The address of a field of the record at `at`, as a value, written
/// through the rule where nothing is counted.
pub(crate) fn field_address(
    check: &mut Tokens<'_, '_>,
    at: Value,
    field: luminus_rules::FieldAt,
    cell: Value,
) -> Stopping<Value> {
    // The address of a record in hand is a `Pointer`.
    let pointer = check.checker.members.proved(Role::Pointer, Role::Pointer)?;
    let pointer =
        luminus_checker_unification::library::applied(&mut check.asking(), pointer, &[cell])?;
    check.computed_value(|check| {
        let at = check.checker.rules.writing().written_typed(at)?;
        let step = check.typing().field_address(Fresh::NEW, at, field)?;
        luminus_checker_unification::parts::driven(check, step, |check, _, _| {
            Ok(check.checker.rules.writing().written_typed(pointer)?)
        })
    })
}

/// The address of the cell of a some-type `some` at `at` viewed at
/// `values`, as a value, written through the rule where nothing
/// is counted (`luminus_rules_typing`, `views.rs`).
pub(crate) fn view_address(
    check: &mut Tokens<'_, '_>,
    at: Value,
    some: Value,
    values: &[Value],
) -> Stopping<Value> {
    let value_type = check.typing().view_binder(some, values)?;
    // The address of a value in hand is a `Pointer`.
    let pointer = check.checker.members.proved(Role::Pointer, Role::Pointer)?;
    let pointer =
        luminus_checker_unification::library::applied(&mut check.asking(), pointer, &[value_type])?;
    check.computed_value(|check| {
        let at = check.checker.rules.writing().written_typed(at)?;
        let step = check.typing().view(Fresh::NEW, at, values.len())?;
        luminus_checker_unification::parts::driven(check, step, |check, part, _| match part {
            luminus_rules::ViewPart::Value(position) => {
                let value = *values.get(position).ok_or(Wrong::malformed())?;
                Ok(check.checker.rules.writing().written_typed(value)?)
            }
            luminus_rules::ViewPart::Type => {
                Ok(check.checker.rules.writing().written_typed(pointer)?)
            }
        })
    })
}

/// The family of an access, the default `Shell` gives its last binder,
/// read where it is given the arguments of a shell of the access
/// `access`, none taken and none kept. O(the binders of `Shell`).
fn access_family(check: &mut Asking<'_, '_>, node: Node, access: [Value; 4]) -> Stopping<Value> {
    let shell = cut_needs(check.checker, node, Role::Shell)?;
    let piece = cut_needs(check.checker, node, Role::NamedPiece)?;
    let piece = luminus_checker_unification::library::applied(check, piece, &[])?;
    let list = cut_needs(check.checker, node, Role::List)?;
    let taken = constructor_at(check, list, ListForm::Nil.number(), &[piece])?;
    let natural = cut_needs(check.checker, node, Role::Natural)?;
    let natural = luminus_checker_unification::library::applied(check, natural, &[])?;
    let option = cut_needs(check.checker, node, Role::Option)?;
    let kept = constructor_at(check, option, OptionForm::None.number(), &[natural])?;
    let declared = sited_type(check, shell)?;
    let mut telescope = check.checker.rules.converting().telescope(declared)?;
    let [of, at, content, part] = access;
    for value in [of, at, content, part, taken, kept] {
        luminus_checker_unification::unify::give_fitted(check, &mut telescope, value)?;
    }
    match check.typing().binder_shape(&telescope)?.default {
        luminus_rules::DefaultShape::Given(family) => Ok(family),
        luminus_rules::DefaultShape::Written | luminus_rules::DefaultShape::Found => {
            Err(luminus_rules::Wrong::malformed().into())
        }
    }
}

/// The type of a member of the library, mentioned at a site of its own,
/// so that the levels its type reads are those of a mention in the block.
fn sited_type<'s>(check: &mut Asking<'_, 's>, played: Played<'s>) -> Stopping<Value> {
    Ok(luminus_checker_unification::library::applied_typed(check, played, &[])?.1)
}

/// The token of `family` at the cell type, address, content and part
/// given: what a piece of a cell and a mend give. The family is a
/// function whose type is not on its head: it is applied at the type of
/// the parameter of `Shelled`, which is the family's of a shell too.
pub(crate) fn family_at(
    check: &mut Asking<'_, '_>,
    node: Node,
    family: Value,
    arguments: [Value; 4],
) -> Stopping<Value> {
    let shelled = cut_needs(check.checker, node, Role::Shelled)?;
    let declared = sited_type(check, shelled)?;
    let telescope = check.checker.rules.converting().telescope(declared)?;
    let type_ = check.checker.rules.converting().parameter(&telescope)?;
    let callee = luminus_rules::Callee::Typed(family, type_);
    Ok(luminus_checker_unification::unify::applied(check, callee, &arguments)?.0)
}

/// The type of a piece of a cut of the token of `family` at `at` of the
/// part `part`.
fn piece_type(
    check: &mut Tokens<'_, '_>,
    node: Node,
    (of, at, part): (Value, Value, Value),
    family: Value,
    piece: Piece,
) -> Stopping<Value> {
    match piece {
        Piece::Cell { field, cell, value } => {
            let cell = crate::moves::mend::pieces::cell_type(check, of, field, cell)?;
            let address = field_address(check, at, field, cell)?;
            let content = content(&mut check.asking(), node, cell, value)?;
            family_at(
                &mut check.asking(),
                node,
                family,
                [cell, address, content, part],
            )
        }
        Piece::Token { type_, scaled, .. } => {
            token_type(&mut check.asking(), node, type_, scaled, part)
        }
    }
}

/// The type a `tracked` field comes out of a cut at: its own, or below
/// the whole, its part scaled by the part of the access `outer`.
pub(crate) fn token_type(
    check: &mut Asking<'_, '_>,
    node: Node,
    type_: Value,
    scaled: Option<u32>,
    outer: Value,
) -> Stopping<Value> {
    let Some(position) = scaled else {
        return Ok(type_);
    };
    // The part is the argument at `position` of its last call, of a
    // declared former or of a spine as `A.Owned` (`luminus_rules_conversion`,
    // `known.rs`, `token_call`).
    let path = [
        luminus_rules::Step::Unfold,
        luminus_rules::Step::Argument(position),
    ];
    let inner = check.typing().at_path(type_, &path)?;
    let product = check.checker.needed(
        Role::PartProduct,
        at_node(node),
        "a cut of a `tracked` field",
    )?;
    let product = luminus_checker_unification::library::applied(check, product, &[outer, inner])?;
    Ok(check.typing().replaced(type_, &path, product)?)
}

/// The shell of a cut of a token of `family` of cell type, address,
/// content and part `access`, naming each token of `named`, its type and
/// the token, and keeping the constructor `kept` where it starts one.
fn shell_type(
    check: &mut Asking<'_, '_>,
    node: Node,
    (access, family): ([Value; 4], Value),
    named: &[(Value, Value)],
    kept: Option<luminus_rules::terms::ConstructorNumber>,
) -> Stopping<Value> {
    let named_piece = cut_needs(check.checker, node, Role::NamedPiece)?;
    let piece = luminus_checker_unification::library::applied(check, named_piece, &[])?;
    let list = cut_needs(check.checker, node, Role::List)?;
    let mut taken = constructor_at(check, list, ListForm::Nil.number(), &[piece])?;
    for &(type_, token) in named.iter().rev() {
        let item = constructor_at(
            check,
            named_piece,
            luminus_rules::terms::ConstructorNumber::ONLY,
            &[type_, token],
        )?;
        taken = constructor_at(
            check,
            list,
            ListForm::Prepend.number(),
            &[piece, item, taken],
        )?;
    }
    let natural = cut_needs(check.checker, node, Role::Natural)?;
    let natural = luminus_checker_unification::library::applied(check, natural, &[])?;
    let option = cut_needs(check.checker, node, Role::Option)?;
    let kept = match kept {
        None => constructor_at(check, option, OptionForm::None.number(), &[natural])?,
        Some(number) => {
            let words = number.natural();
            let number = luminus_checker_unification::library::natural_value(check, node, &words)?;
            constructor_at(check, option, OptionForm::Some.number(), &[natural, number])?
        }
    };
    let [of, at, held, part] = access;
    let shell = cut_needs(check.checker, node, Role::Shell)?;
    luminus_checker_unification::library::applied(
        check,
        shell,
        &[of, at, held, part, taken, kept, family],
    )
}

/// The tuple type of the pieces of a cut, written through the rule of a
/// tuple type: each piece, then the shell, which names each token that
/// is not single by the variable of its binder, at the type of its piece,
/// which a cut below the whole scales.
fn pieces_type(
    check: &mut Tokens<'_, '_>,
    node: Node,
    (access, family): ([Value; 4], Value),
    pieces: &[Piece],
    kept: Option<luminus_rules::terms::ConstructorNumber>,
) -> Stopping<Typed> {
    let [of, at, _, part] = access;
    let bound = std::cell::RefCell::new(Vec::with_capacity(pieces.len()));
    let types = std::cell::RefCell::new(Vec::with_capacity(pieces.len()));
    let count = pieces.len() + 1;
    luminus_checker_unification::function_drivers::tuple_type_driven(
        check,
        count,
        |check, position, _| {
            let type_ = match pieces.get(position) {
                Some(&piece) => {
                    let type_ = piece_type(check, node, (of, at, part), family, piece)?;
                    types.borrow_mut().push(type_);
                    type_
                }
                None => {
                    let (variables, written) = (bound.borrow(), types.borrow());
                    let named: Vec<(Value, Value)> = pieces
                        .iter()
                        .zip(variables.iter().zip(written.iter()))
                        .filter_map(|(piece, (&variable, &type_))| match *piece {
                            Piece::Token { single: false, .. } => Some((type_, variable)),
                            Piece::Cell { .. } | Piece::Token { .. } => None,
                        })
                        .collect();
                    drop((variables, written));
                    shell_type(&mut check.asking(), node, (access, family), &named, kept)?
                }
            };
            Ok::<_, Stop>(BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check.checker.rules.writing().written_typed(type_)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, variable| {
            // Each piece is in scope for the shell, which names it.
            check.checker.scope.enter_marked(None, variable, None);
            bound.borrow_mut().push(Value::from(variable));
        },
    )
}

/// A cut of a token, written in front of the statement in work: the
/// pieces the rules say it gives, each with the token it is opened
/// into; the shell comes into scope with no name.
pub(crate) fn cut(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: &Held,
) -> Stopping<Vec<(Piece, Held)>> {
    cut_at(check, node, held, None).map(|(pieces, _)| pieces)
}

/// A cut of a token, its shell keeping the constructor `kept` where it
/// is the start of one: of the whole access to an empty cell, into an
/// empty access to each field of that constructor (`language/memory.md`,
/// A variant in a cell). The pieces, and the local of the shell.
pub fn cut_at(
    check: &mut Tokens<'_, '_>,
    node: Node,
    held: &Held,
    kept: Option<luminus_rules::terms::ConstructorNumber>,
) -> Stopping<(Vec<(Piece, Held)>, luminus_rules::Local)> {
    let Some(access) = check.typing().access_parts(held.type_)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let family = access_family(&mut check.asking(), node, access)?;
    cut_of(check, node, held, (family, None), kept)
}

/// The instance a cut is through, written where the rule asks it.
type Through<'a, 's> = &'a dyn Fn(&mut Tokens<'_, 's>) -> Stopping<Typed>;

/// A cut of a token of a former that holds the content of its cell,
/// through its instance of `Shelled`, whose family is `family` and which
/// `instance` writes: as an access's, its pieces and its shell of the
/// family.
pub(crate) fn cut_shelled<'s>(
    check: &mut Tokens<'_, 's>,
    node: Node,
    held: &Held,
    family: Value,
    instance: Through<'_, 's>,
) -> Stopping<Vec<(Piece, Held)>> {
    cut_of(check, node, held, (family, Some(instance)), None).map(|(pieces, _)| pieces)
}

/// A cut of a token of `family`, through the instance where one is given:
/// the pieces, and the local of the shell.
// tidy(decides write_in_front): the cut of an access, or of a token through its former's instance
// of `Shelled`, a move of the search written in front as any move is
fn cut_of<'s>(
    check: &mut Tokens<'_, 's>,
    node: Node,
    held: &Held,
    (family, instance): (Value, Option<Through<'_, 's>>),
    kept: Option<luminus_rules::terms::ConstructorNumber>,
) -> Stopping<(Vec<(Piece, Held)>, luminus_rules::Local)> {
    let Some(access) = check.typing().family_parts(family, held.type_)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let [of, _, held_content, part] = access;
    // A record whose constructor the module may not write is not cut
    // (`language/memory.md`, A record in a cell).
    if let Some(record) = check.typing().cell_record(of)?
        && luminus_checker_unification::unify::private_constructor(&mut check.asking(), record)?
    {
        return Err(check.checker.error_found_by(
            luminus_diagnostics::Code::TokensOpenedOutsideModule,
            "memory.md#the-cut",
            luminus_checker_state::checker::node(node),
            luminus_diagnostics::Message::new(
                "the cell holds a record whose constructor only its module writes: only that module reaches its fields",
            ),
        ));
    }
    // The pieces are read off the content where the cut stands.
    let whole =
        luminus_checker_unification::heads::is_whole(&mut check.asking(), held.type_, part)?;
    let pieces = match luminus_checker_unification::heads::cut_pieces(
        &mut check.asking(),
        of,
        held_content,
        kept,
        whole,
    )? {
        Ok(pieces) => pieces,
        // Below the whole a content that holds a token with no part is
        // not cut (`language/memory.md`, The cut).
        Err(refused)
            if !whole
                && matches!(
                    refused.refusal(),
                    luminus_rules::Refusal::Wrong(luminus_rules::Wrong::Cut)
                ) =>
        {
            return Err(check.checker.error_found_by(
                luminus_diagnostics::Code::AccessNotWhole,
                "memory.md",
                luminus_checker_state::checker::node(node),
                luminus_diagnostics::Message::new(
                    "the cell holds a token whose former has no instance of `Fractional`, so its record is cut at part 1 only",
                ),
            ));
        }
        Err(refusal) => return Err(refusal.into()),
    };
    let Some(statement) = crate::in_front::statement_began(check.tokens) else {
        return Err(no_room(check.checker, node));
    };
    let count = pieces.len() + 1;
    let token = token_walked(check, held)?;
    let made = crate::in_front::write_in_front(check, statement, token, |check, token| {
        let began = check.checker.rules.counting().began();
        let mut token = Some(token);
        let cut =
            match &instance {
                None => {
                    let step = check.typing().cut::<luminus_rules::Alone>(Fresh::NEW);
                    luminus_checker_unification::parts::driven(check, step, |check, part, _| {
                        match part {
                            CutPart::Pieces => {
                                pieces_type(check, node, (access, family), &pieces, kept)
                            }
                            CutPart::Access => Ok(token.take().ok_or(Wrong::malformed())?),
                        }
                    })?
                }
                Some(instance) => {
                    let step = check.typing().cut::<luminus_rules::Through>(Fresh::NEW);
                    luminus_checker_unification::parts::driven(check, step, |check, part, _| {
                        match part {
                            CutThroughPart::Pieces => {
                                pieces_type(check, node, (access, family), &pieces, kept)
                            }
                            CutThroughPart::Instance => instance(check),
                            CutThroughPart::Access => Ok(token.take().ok_or(Wrong::malformed())?),
                        }
                    })?
                }
            };
        crate::in_front::opened(check, node, began, cut, count)
    })?;
    let Some(locals) = made.filter(|locals| locals.len() == count) else {
        return Err(no_room(check.checker, node));
    };
    let mut out = Vec::with_capacity(pieces.len());
    for (&piece, &local) in pieces.iter().zip(&locals) {
        out.push((piece, held_local(&mut check.checker.rules, local)?));
    }
    // The shell comes after the pieces.
    let shell = *locals.last().ok_or(Wrong::malformed())?;
    Ok((out, shell))
}

/// A mend, written in front of the statement in work: the shell and a
/// token for each piece the cut of `content` gives, into the token of the
/// shell's family holding `content`. The pieces are those the rules'
/// mend derives, at the constructor the shell keeps or its content is at,
/// in its order, and `piece_of` gives the token of each by the piece,
/// which names its field (`Piece::field`): so the order the rules read
/// is made here alone, and no caller holds a list that must agree with
/// it by place.
// tidy(decides write_in_front): the mend of an access, a move of the search written in front as any
// move is
pub(crate) fn mend<'s, L: crate::view::HoldsTokens<'s>>(
    check: &mut L,
    node: Node,
    shell: &Held,
    content: Value,
    mut piece_of: impl FnMut(&mut L, luminus_rules::Piece) -> Stopping<Held>,
) -> Stopping<Held> {
    let Some([of, at, held, part, _, kept, family]) =
        check.tokens().typing().shell_parts(shell.type_)?
    else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let access = family_at(&mut check.asking(), node, family, [of, at, content, part])?;
    let whole = luminus_checker_unification::heads::is_whole(&mut check.asking(), access, part)?;
    let constructor =
        match luminus_checker_unification::heads::kept_constructor(&mut check.asking(), kept)? {
            Some(kept) => Some(kept),
            None => luminus_checker_unification::heads::content_constructor(
                &mut check.asking(),
                of,
                held,
            )?,
        };
    let derived = luminus_checker_unification::heads::cut_pieces(
        &mut check.asking(),
        of,
        content,
        constructor,
        whole,
    )??;
    let mut pieces = Vec::with_capacity(derived.len());
    for piece in derived {
        pieces.push(piece_of(check, piece)?);
    }
    let Some(statement) = crate::in_front::statement_began(check.tokens().tokens) else {
        return Err(no_room(check.tokens().checker, node));
    };
    let count = pieces.len();
    let shell = token_walked(&mut check.tokens(), shell)?;
    let mut walked = Vec::with_capacity(count);
    for piece in &pieces {
        walked.push(Some(token_walked(&mut check.tokens(), piece)?));
    }
    let made = crate::in_front::write_in_front(
        check,
        statement,
        (shell, walked),
        |check, (shell, mut walked)| {
            let began = check.checker().rules.counting().began();
            let mut shell = Some(shell);
            let step = check
                .tokens()
                .typing()
                .mend::<luminus_rules::Alone>(Fresh::NEW, count);
            let mend =
                luminus_checker_unification::parts::driven(check, step, |check, part, _| {
                    let walked = match part {
                        MendPart::Type => {
                            return Ok(check.checker().rules.writing().written_typed(access)?);
                        }
                        MendPart::Shell => shell.take(),
                        MendPart::Piece(position) => {
                            walked.get_mut(position).and_then(Option::take)
                        }
                    };
                    Ok(walked.ok_or(Wrong::malformed())?)
                })?;
            crate::in_front::opened(&mut check.tokens(), node, began, mend, 1)
        },
    )?;
    match made.as_deref() {
        Some(&[local]) => held_local(&mut check.tokens().checker.rules, local),
        _ => Err(no_room(check.tokens().checker, node)),
    }
}

/// What a field no write gave is in a record built of its fields as
/// they are (`language/memory.md`, Records, The mend).
pub enum Unwritten {
    /// The field as it was: one in the program, or an erased one whose
    /// type is what it was.
    AsItWas,
    /// An erased field whose type changed, or that had none: it is
    /// decided at the new fields, so dependent fields are replaced one
    /// after another.
    Decided,
}

/// What a field no write gave is, of its mark and its type at the fields
/// as they are, `was` its type at the fields as they were. O(one
/// comparison).
pub fn unwritten(
    check: &mut Asking<'_, '_>,
    mark: Option<luminus_rules::terms::Class>,
    now: Value,
    was: Option<Value>,
) -> Stopping<Unwritten> {
    let class = check.checker.rules.converting().class_of(now)?;
    let erased = mark == Some(luminus_rules::terms::Class::Ghost)
        || class.proposition
        || (mark != Some(luminus_rules::terms::Class::Tracked)
            && class.in_program == luminus_rules::Answer::No
            && class.used_once == luminus_rules::Answer::No);
    if !erased {
        return Ok(Unwritten::AsItWas);
    }
    if let Some(was) = was
        && check.converts_where_it_stands(now, was)?
    {
        return Ok(Unwritten::AsItWas);
    }
    Ok(Unwritten::Decided)
}

/// A record mended of its fields as they are, and the token found for
/// each field whose named token was gone, by field.
type Mended = (Value, Vec<(u32, Held)>);

/// The value of a record of the cell type `of` whose fields are the
/// values given, what the second mend gives where no content is asked
/// (`language/memory.md`, The mend). The parameters a some-type leaves
/// out are those `asks` fixes, the value the statement asks of the cell
/// where it is open in part, each where it holds nothing open; the rest,
/// the fields not given and the `tracked` ones are those of `before`,
/// the content the shell holds; an erased field whose type is
/// what it was is the shell's too where nothing else fixes it, and any
/// other is decided at the new fields, where it is a proposition. A
/// `tracked` field of `in_field`, whose token the shell names is gone, is
/// the token in scope that answers its type at the fields before it, as
/// a request does, each erased field before it then open until that
/// token fixes it: the record and those tokens. Where the shell holds no
/// value, every field in the program must be given, and each erased one
/// is decided.
pub(crate) fn record_of(
    check: &mut Tokens<'_, '_>,
    node: Node,
    of: Value,
    (before, asks, kept): (
        Option<Value>,
        Option<Value>,
        Option<luminus_rules::terms::ConstructorNumber>,
    ),
    (fields, in_field): (&[(u32, Value)], &[u32]),
) -> Stopping<Option<Mended>> {
    // A packed record is the record read through `unpack`, its fields
    // too, and the record built is packed again.
    let Some(inner) = check.typing().unaligned_of(of)? else {
        return record_of_cell(check, node, of, (before, asks, kept), (fields, in_field));
    };
    let unpack = |check: &mut Tokens<'_, '_>, type_, item| -> Stopping<Value> {
        check
            .typing()
            .packed_value(of, false, type_, item)?
            .ok_or_else(|| luminus_rules::Wrong::malformed().into())
    };
    let before = match before {
        Some(before) => Some(unpack(check, inner, before)?),
        None => None,
    };
    let asks = match asks {
        Some(asks) => Some(unpack(check, inner, asks)?),
        None => None,
    };
    let Some((record, _)) = luminus_checker_report::printer::field_signs(check.checker, inner)?
    else {
        return Ok(None);
    };
    let Some(mut telescope) = record.telescope else {
        return Ok(None);
    };
    let mut types = Vec::with_capacity(record.count);
    for _ in 0..record.count {
        types.push(check.checker.rules.converting().parameter(&telescope)?);
        check.checker.rules.converting().bind(&mut telescope)?;
    }
    let mut unpacked = Vec::with_capacity(fields.len());
    for &(field, value) in fields {
        let Some(&type_) = types.get(field as usize) else {
            return Ok(None);
        };
        unpacked.push((field, unpack(check, type_, value)?));
    }
    match record_of_cell(
        check,
        node,
        inner,
        (before, asks, kept),
        (&unpacked, in_field),
    )? {
        Some((built, tokens)) => Ok(check
            .typing()
            .packed_value(of, true, inner, built)?
            .map(|packed| (packed, tokens))),
        None => Ok(None),
    }
}

/// Whether `fields` gives every field of the constructor `constructor` of
/// the record a cell of type `of` holds: the record is then the
/// constructor applied to them, and reads nothing of the content the cell
/// held before (`language/memory.md`, The mend). Not for a cell of a
/// some-type, whose parameters that content packs. O(the fields).
pub(crate) fn every_field_given(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    of: Value,
    constructor: Option<luminus_rules::terms::ConstructorNumber>,
    fields: &[(u32, Value)],
) -> Stopping<bool> {
    let record = check.typing().unaligned_of(of)?.unwrap_or(of);
    let (Some(constructor), None) = (
        constructor,
        crate::moves::mend::pieces::fields(check.checker(), record)?,
    ) else {
        return Ok(false);
    };
    let Some((signs, _)) =
        luminus_checker_report::printer::constructor_field_signs_at(check, record, constructor)?
    else {
        return Ok(false);
    };
    Ok((0..signs.count as u32).all(|field| fields.iter().any(|&(at, _)| at == field)))
}

/// Whether `asks`, the value a statement asks of a cell of the cell type
/// `of` where it is open in part, fixes a parameter of its some-type
/// other than the one `before`, the shell's content, packs: the record is
/// then mended at other parameters than the shell's, and no field of it
/// holds what the shell's content has there as it stands. O(the
/// parameters) comparisons.
pub(crate) fn packs_other_parameters(
    check: &mut Asking<'_, '_>,
    of: Value,
    before: Value,
    asks: Value,
) -> Stopping<bool> {
    let Some(count) = crate::moves::mend::pieces::fields(check.checker(), of)? else {
        return Ok(false);
    };
    for field in 0..count as u32 - 1 {
        let asked = check.typing().field_of(asks, field)?;
        if luminus_checker_unification::token_requests::is_open(check, asked)? {
            continue;
        }
        let had = check.typing().field_of(before, field)?;
        if !check.converts_where_it_stands(asked, had)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The record a cell of the some-type `of`, of `count` fields, holds, and
/// the parameters it is at: those `asks` fixes, each where it holds
/// nothing open, and otherwise those `before` packs. O(the parameters).
fn record_in_cell(
    check: &mut Asking<'_, '_>,
    of: Value,
    (count, before): (usize, Value),
    asks: Option<Value>,
) -> Stopping<(Value, Vec<Value>)> {
    let weak = check.checker.rules.converting().weak_head(of)?;
    let mut telescope = check.typing().open(weak)?;
    let mut parameters = Vec::with_capacity(count - 1);
    for field in 0..count as u32 - 1 {
        let asked = match asks {
            Some(asks) => Some(check.typing().field_of(asks, field)?),
            None => None,
        };
        let given = match asked {
            Some(asked) if !luminus_checker_unification::token_requests::is_open(check, asked)? => {
                asked
            }
            Some(_) | None => check.typing().field_of(before, field)?,
        };
        luminus_checker_unification::unify::give_fitted(check, &mut telescope, given)?;
        parameters.push(given);
    }
    Ok((
        check.checker.rules.converting().parameter(&telescope)?,
        parameters,
    ))
}

/// The record of the fields given, in a cell of type `of` that is not
/// packed.
// tidy(as_it_stands): unlisted before `Value` was closed
fn record_of_cell(
    check: &mut Tokens<'_, '_>,
    node: Node,
    of: Value,
    (before, asks, kept): (
        Option<Value>,
        Option<Value>,
        Option<luminus_rules::terms::ConstructorNumber>,
    ),
    (fields, in_field): (&[(u32, Value)], &[u32]),
) -> Stopping<Option<Mended>> {
    // The record within the cell type: the type itself, or the value of
    // a some-type at the parameters the statement asks, where it fixes
    // them, and otherwise at those `before` packs.
    let outer = crate::moves::mend::pieces::fields(check.checker(), of)?;
    let ((record, packed_at), was) = match (outer, before) {
        (Some(count), Some(before)) => (
            record_in_cell(&mut check.asking(), of, (count, before), asks)?,
            record_in_cell(&mut check.asking(), of, (count, before), None)?.0,
        ),
        (Some(_), None) => return Ok(None),
        (None, _) => ((of, Vec::new()), of),
    };
    let inner_before = match (outer, before) {
        (Some(count), Some(before)) => Some(check.typing().field_of(before, count as u32 - 1)?),
        (_, before) => before,
    };
    // The types of the fields as the shell's content has them, at the
    // parameters it packs.
    let mut old_types = Vec::new();
    if let Some(inner_before) = inner_before
        && let Some((old, _)) = luminus_checker_report::printer::constructor_field_signs(
            check.checker,
            was,
            Some(inner_before),
        )?
        && let Some(mut telescope) = old.telescope
    {
        for field in 0..old.count as u32 {
            old_types.push(check.checker.rules.converting().parameter(&telescope)?);
            let given = check.typing().field_of(inner_before, field)?;
            luminus_checker_unification::unify::give_fitted(
                &mut check.asking(),
                &mut telescope,
                given,
            )?;
        }
    }
    // The constructor the shell was cut at: a variant is mended to that
    // one and no other (`language/memory.md`, A variant in a cell).
    let found = match (inner_before, kept) {
        (None, Some(kept)) => luminus_checker_report::printer::constructor_field_signs_at(
            check.checker,
            record,
            kept,
        )?,
        _ => luminus_checker_report::printer::constructor_field_signs(
            check.checker,
            record,
            inner_before,
        )?,
    };
    let Some((record_fields, signs)) = found else {
        return Ok(None);
    };
    let Some(mut telescope) = record_fields.telescope else {
        return Ok(None);
    };
    // The constructor takes the parameters of its type, never an index.
    let parameters = telescope.given() as usize;
    let mut values = Vec::with_capacity(record_fields.count);
    let mut tokens = Vec::with_capacity(in_field.len());
    // The erased fields left open for a token found after them to fix,
    // each with what the shell's content has there.
    let mut open = Vec::new();
    for field in 0..record_fields.count as u32 {
        let type_ = check.checker.rules.converting().parameter(&telescope)?;
        let value = match fields.iter().find(|(at, _)| *at == field) {
            Some(&(_, value)) => value,
            // The token in scope that answers the field's type, at the
            // fields before it: what it holds fixes the erased fields
            // left open before it.
            None if in_field.contains(&field) => {
                let Some(held) = crate::moves::mend::token_in_field(check, node, type_)? else {
                    return Err(crate::search::errors::missing(
                        &mut check.asking(),
                        node,
                        None,
                        None,
                    ));
                };
                let value = crate::moves::mend::held_value(&mut check.asking(), &held)?;
                tokens.push((field, held));
                value
            }
            None => {
                let mark = signs.get(field as usize).and_then(|sign| sign.mark);
                let was = old_types.get(field as usize).copied();
                match (
                    unwritten(&mut check.asking(), mark, type_, was)?,
                    inner_before,
                ) {
                    // Decided where it is a proposition, as a proposition
                    // a call leaves out (`language/syntax.md`, A
                    // proposition left out; `called.rs`, `left_out`):
                    // where its type holds no unknown, where it stands,
                    // so what reads the record reads it decided; otherwise
                    // by the deciders where the statement ends, which wait
                    // on what it reads (`owed_proof`).
                    (Unwritten::Decided, _) => {
                        let proof = crate::search::owed_proof(
                            &mut check.searching(),
                            node,
                            type_,
                            (
                                luminus_diagnostics::Code::ArithmeticHoleFails,
                                "proofs.md#decided-arithmetic",
                                luminus_diagnostics::Message::new(
                                    "a record is mended from the fields as they are, and a fact of it does not hold of them",
                                ),
                            ),
                        )?;
                        if check
                            .checker
                            .rules
                            .converting()
                            .unknown_read(type_, &[])?
                            .is_none()
                            && let Some(hole) = check.checker.rules.converting().waits_on(proof)?
                        {
                            crate::waits::stages::answered_where_it_stands(check, hole)?;
                        }
                        proof
                    }
                    // Open where a token found after it may fix it.
                    (Unwritten::AsItWas, Some(inner_before))
                        if was.is_some()
                            && mark == Some(luminus_rules::terms::Class::Ghost)
                            && in_field.iter().any(|&at| at > field) =>
                    {
                        let shell = check.typing().field_of(inner_before, field)?;
                        let expected = check.typing().as_type(type_)?;
                        let (_, hole) = luminus_checker_unification::unify::unknown_at(
                            check.checker(),
                            expected,
                            luminus_checker_state::checker::node(node),
                            luminus_checker_state::unknowns::Purpose::Made,
                        )?;
                        let value = check.typing().value(&hole)?;
                        check.typing().given_up(hole);
                        open.push((value, shell));
                        value
                    }
                    (Unwritten::AsItWas, Some(inner_before)) if was.is_some() => {
                        check.typing().field_of(inner_before, field)?
                    }
                    _ => return Ok(None),
                }
            }
        };
        // The constructor is applied to the fields as they are: a field
        // not of its type at the fields before it is a mismatch there, as
        // a field of a constructor written so (`language/memory.md`, The
        // mend), a cell of a some-type packed at other values among them.
        match luminus_checker_unification::unify::give_fitted(
            &mut check.asking(),
            &mut telescope,
            value,
        ) {
            Ok(()) => {}
            Err(luminus_rules::Refusal::Differs(luminus_rules::Wrong::Unfitted, differ)) => {
                return Err(luminus_checker_report::blame::mismatch(
                    check.checker,
                    differ.found,
                    differ.expected,
                    luminus_checker_state::checker::node(node),
                ));
            }
            Err(refusal) => return Err(refusal.into()),
        }
        values.push(value);
    }
    // What no token fixed is the shell's (`language/memory.md`, The mend).
    for (value, shell) in open {
        if check.checker.rules.converting().waits_on(value)?.is_some() {
            luminus_checker_unification::unify::converted(&mut check.asking(), value, shell)?;
        }
    }
    let built = match check
        .checker
        .rules
        .converting()
        .weak_head(record)?
        .as_it_stands()
    {
        ValueForm::TupleType(_) => {
            luminus_checker_unification::unify::tuple_at(&mut check.asking(), record, &values)?
        }
        weak @ (ValueForm::Sort(..)
        | ValueForm::FunctionType(_)
        | ValueForm::Function(_)
        | ValueForm::Rigid(_)
        | ValueForm::Tuple(_)
        | ValueForm::Constructed(_)
        | ValueForm::Local(_)
        | ValueForm::Unknown(_)
        | ValueForm::Neutral(_)
        | ValueForm::Suspended(_)
        | ValueForm::Over(_)
        | ValueForm::Literal(_)) => {
            let Some((mentioned, arguments)) = luminus_checker_unification::shapes::called(
                &mut check.asking(),
                luminus_checker_unification::shapes::Stands::WhereTheStepStands,
                Value::from(weak),
            )?
            else {
                return Ok(None);
            };
            let Some(constructor) = check
                .checker
                .members
                .constructors(mentioned.block, mentioned.member)
                .and_then(|constructors| record_fields.constructor.item(constructors))
                .map(|constructor| constructor.member)
            else {
                return Ok(None);
            };
            let Some(block) = mentioned.block else {
                return Ok(None);
            };
            let target = check.checker.rules.import(block, constructor);
            let mut all = Vec::new();
            if let Some(arguments) = arguments {
                for position in 0..arguments.count().min(parameters as u32) {
                    all.push(
                        check
                            .checker
                            .rules
                            .converting()
                            .argument_at(arguments, position)?,
                    );
                }
            }
            all.extend(values);
            luminus_checker_unification::unify::applied(
                &mut check.asking(),
                luminus_rules::Callee::Member(target),
                &all,
            )?
            .0
        }
    };
    Ok(Some((
        match (outer, before) {
            // Packed at the parameters the record was built at.
            (Some(count), Some(before)) => {
                let mut packed = Vec::with_capacity(count);
                packed.extend(packed_at);
                packed.push(built);
                let before_type = check
                    .typing()
                    .type_of_value(before)?
                    .ok_or(luminus_rules::Wrong::malformed())?;
                luminus_checker_unification::unify::tuple_at(
                    &mut check.asking(),
                    before_type,
                    &packed,
                )?
            }
            _ => built,
        },
        tokens,
    )))
}

/// The cell type of a field of the record of the frame of the cell type
/// `of`: its type where it mentions nothing, and otherwise the some-type
/// of what it mentions, each erased, then the field, written through the
/// rule of a tuple type (`luminus_rules_typing`, `fields.rs`).
pub fn cell_type(
    check: &mut Tokens<'_, '_>,
    of: Value,
    field: luminus_rules::FieldAt,
    cell: luminus_rules::FieldCell,
) -> Stopping<Value> {
    let luminus_rules::FieldCell::Mentions = cell else {
        return match cell {
            luminus_rules::FieldCell::Type(type_) => Ok(type_),
            luminus_rules::FieldCell::None | luminus_rules::FieldCell::Mentions => {
                Err(luminus_rules::Wrong::malformed().into())
            }
        };
    };
    let count = check.typing().cell_binder_types(of, field, &[])?.len();
    let bound = std::cell::RefCell::new(Vec::with_capacity(count));
    let typed = luminus_checker_unification::function_drivers::tuple_type_driven(
        check,
        count,
        |check, position, _| {
            let given = bound.borrow().clone();
            let types = check.typing().cell_binder_types(of, field, &given)?;
            let type_ = *types
                .get(position)
                .ok_or(luminus_rules::Wrong::malformed())?;
            let last = position + 1 == count;
            let mark = (!last).then_some(luminus_rules::terms::Class::Ghost);
            // The value of a some-type is named `self` (`luminus_checker`, `some.rs`).
            let name = last.then(|| check.checker.rules.name("self"));
            Ok::<_, Stop>(luminus_rules::BinderPart {
                name,
                mark,
                constant: false,
                type_: check.checker.rules.writing().written_typed(type_)?,
            })
        },
        |_, _, _, _| Ok(luminus_rules::DefaultPart::Written),
        |check, position, variable| {
            // Each binder is in scope for the types of those after it.
            let mark = (position + 1 < count).then_some(luminus_rules::terms::Class::Ghost);
            check.checker.scope.enter_marked(None, variable, mark);
            bound.borrow_mut().push(Value::from(variable));
        },
    );
    Ok(check.typing().value(&typed?)?)
}

/// How many fields a type has where it is a some-type, read by the
/// rules' one reader of its shape (`Check::some_type`).
pub fn fields(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    type_: Value,
) -> Stopping<Option<usize>> {
    Ok(check.typing().some_type(type_)?.map(|count| count as usize))
}
