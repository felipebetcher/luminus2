//! The rule of a statement that binds a value to a name, or to none: the
//! one way a statement of the block in work is bound (`bind_with`), and
//! each binding the checker writes through it.
//!
//! A statement whose value fails stands for what follows as a value of
//! the type it declares (`language/errors.md`, What a run reports): its
//! walk is taken back but what it said (`luminus_checker_state`,
//! `failing`), and its value is an unknown nothing fills
//! (`Purpose::Failed`), so the statements after it are checked against
//! its type, and what reads more of it waits on it to the end of the
//! definition, which fails with nothing more said (`ends.rs`, `finish`).
//! This is Lean's `exceptionToSorry`, the error logged and a synthetic
//! `sorry` of the type expected in place of the part, and rustc's
//! `ty::Error`, which nothing reports again; the unknown that waits is
//! the walk's own way to keep what cannot go on.
//!
//! Time: O(1) for each binding beside the walk of its value; a value that
//! fails, what giving its walk up takes back.

use crate::blocks::block::statement_begins;
use crate::construction::constructors::marked_type;
use crate::statement_end::ends::ended;
use crate::walk::entries::{check_against, infer, written_type};
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Name, Node};
use luminus_checker_asking::unify::unknown_at;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_report::blame::blame;
use luminus_checker_state::checker::{Stop, Stopping, name as at_name, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_state::unknowns::Purpose;
use luminus_checker_tokens::call::checked::stand_at;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_names::marks::{Marking, marking};
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::ReadsCountKept;
use luminus_rules::{Expected, Fresh, Typed, Value};

/// How many statements of a block whose value is walked were opened, a
/// part of the walk's root. A numbering no answer reads as made by an
/// attempt, so it is not marked: an attempt given up leaves a number
/// unused, and none is used twice.
#[derive(Default)]
pub(crate) struct StatementsOpened {
    opened: u32,
}

impl StatementsOpened {
    /// Opens a statement: its number.
    fn open(&mut self) -> u32 {
        self.opened += 1;
        self.opened
    }
}

/// The type a statement that binds one name declares.
#[derive(Clone, Copy)]
pub(crate) enum Declared {
    /// As the source writes it.
    Written(Node),
    /// The type of the local a write hides, and whether that local is a
    /// constant, which the write keeps.
    Of(Value, bool),
    /// No type, and the class the value is held at where its class alone
    /// would not hold it so: a name a row of a `match` gives a place
    /// (`rows.rs`, `bind_place`).
    Held(luminus_rules::terms::Class),
}

/// A statement of the block in work that binds a value the source writes
/// to no name, of a type: the value of an exit of a loop, which runs as a
/// statement does whatever its type (`writes.rs`, `exit`). The answer is
/// the name.
/// In a sequence lent to a block with no statement of its own, the value
/// is a part of the statement in work, and is bound in front of it.
pub(crate) fn bind_unnamed(
    check: &mut Walking<'_>,
    value: Node,
    type_: Option<Value>,
) -> Stopping<luminus_rules::Local> {
    let begun = check.checker.rules.counting().statement_depth();
    statement_begins(&mut check.tokens, begun, true);
    let declared = type_.map(|type_| Declared::Of(type_, false));
    bind(check, None, declared, value).map(|(_, binding)| binding)
}

/// The statement of a write, `mutable name = value;`: a new local of the
/// name, of the type of the local it hides (`writes.rs`, `write`). Blocks
/// asks that the value be of that type (`language/syntax.md`, Blocks),
/// and a mismatch said at the value names it (`CheckAsked`).
pub(crate) fn bind_written(
    check: &mut Walking<'_>,
    name: Name,
    (type_, constant): (Value, bool),
    value: Node,
) -> Stopping<luminus_rules::Local> {
    let place = check.checker.here.place(at_node(value));
    let asked = luminus_checker_state::checker::CheckAsked(Some((place, "syntax.md#blocks")));
    luminus_structures::setting::with(check, asked, |check| {
        bind(
            check,
            Some(name),
            Some(Declared::Of(type_, constant)),
            value,
        )
    })
    .map(|(_, local)| local)
}

/// What gives the value of a statement the checker writes, in place of
/// the walk of its node.
type Walk<'a, 's> = &'a mut dyn FnMut(&mut Walking<'s>) -> Stopping<Typed>;

pub(super) fn bind<'s>(
    check: &mut Walking<'s>,
    name: Option<Name>,
    declared: Option<Declared>,
    value: Node,
) -> Stopping<(u32, luminus_rules::Local)> {
    bind_with(check, name, declared, value, None)
}

/// A statement that binds a value with no name, which `walk` gives: a
/// part the checker writes where the source writes another form, as a
/// write of a cell (`writes.rs`, `write`). `node` is where it is blamed.
pub(crate) fn bind_walked<'s>(
    check: &mut Walking<'s>,
    node: Node,
    walk: Walk<'_, 's>,
) -> Stopping<()> {
    bind_with(check, None, None, node, Some(walk)).map(|_| ())
}

/// As `bind_walked`, and the value of the binding.
pub(crate) fn bind_walked_value<'s>(
    check: &mut Walking<'s>,
    node: Node,
    walk: Walk<'_, 's>,
) -> Stopping<luminus_rules::Local> {
    bind_with(check, None, None, node, Some(walk)).map(|(_, binding)| binding)
}

/// A binding by name whose whole value is a call of `alloca` where code
/// runs, `buffer = alloca(T = u8, count = n);`: the name is the local
/// with an address the call is (`cells.rs`, `frame_array`). Answers
/// whether the binding was one.
pub(super) fn frame_array_bound<'s>(
    check: &mut Walking<'s>,
    item: Node,
    name: Name,
    value: Node,
) -> Stopping<bool> {
    let Some((block, member, entries)) =
        crate::places::cells::called_frame_array(&mut check.checker, value)?
    else {
        return Ok(false);
    };
    let written = check.checker.here.statement().text(name);
    let walk = crate::places::cells::frame_array_call(block, member, entries, value, None);
    crate::places::cells::frame_array(check, item, Some(written), walk)?;
    Ok(true)
}

/// A statement of the block in work that opens a local of a record or a
/// tuple into a name for each field, as `names` writes them, a field with
/// none written given none: the locals.
pub(crate) fn opened_statement<'s>(
    check: &mut Walking<'s>,
    whole: luminus_rules::Local,
    names: &[Option<&'s str>],
) -> Stopping<Vec<luminus_rules::Local>> {
    let count = names.len();
    let interned: Vec<Option<luminus_rules::terms::Name>> = names
        .iter()
        .map(|name| name.map(|name| check.checker.rules.name(name)))
        .collect();
    crate::patterns::rows::in_block(check, |check, writing| {
        writing.new_statement();
        writing.reserve(&mut check.tokens(), count);
        let mut bindings = Vec::with_capacity(count);
        let opened = (|| {
            let subject = check.checker.rules.counting().subject();
            let part = check.typing().variable(Fresh::NEW, whole)?;
            let part = luminus_checker_tokens::call::checked::inferred_here(
                &mut check.tokens().checker.rules,
                part,
            )?;
            bindings =
                check
                    .typing()
                    .open_statement(&mut writing.sequence, part, &subject, &interned)?;
            Ok::<_, Stop>(())
        })();
        let mut locals = Vec::with_capacity(count);
        for (binding, name) in bindings.into_iter().zip(names) {
            writing.entered(&mut check.tokens(), *name, binding);
            locals.push(binding);
        }
        opened?;
        Ok(locals)
    })
}

/// The rule of a statement that binds a value to a name, or to none:
/// the one way a name is bound to a value, whether the source writes
/// `name = e;`, a definition, or a row of a `match` that names a place
/// (`rows.rs`, `bind_place`). `walk` gives the value where the checker
/// walked it already, or writes it in place of the walk of `value`, the
/// node where it stands. The value is checked against the declared type,
/// or its type found is written back. The sequence is that of the front,
/// which stays one while the value is walked, so that a part of the value
/// is bound in front of the statement. The answer is the level of the
/// name, and the binding.
pub(crate) fn bind_with<'s>(
    check: &mut Walking<'s>,
    name: Option<Name>,
    declared: Option<Declared>,
    value: Node,
    walk: Option<Walk<'_, 's>>,
) -> Stopping<(u32, luminus_rules::Local)> {
    let (mark, constant, declared) = match declared {
        Some(Declared::Written(declared_type)) => {
            let (mark, constant, type_node) = marked_type(check, declared_type);
            (mark, constant, Some(Declared::Written(type_node)))
        }
        Some(Declared::Of(type_, constant)) => {
            (None, constant, Some(Declared::Of(type_, constant)))
        }
        Some(Declared::Held(mark)) => (Some(mark), false, None),
        None => (None, false, None),
    };
    // `name = constant e;` binds a constant as `name: constant T = e;`
    // does, where `e` is no type (`Typing::computes_no_type`).
    let (constant, computed, value) = match marking(check.checker.here.statement(), value) {
        Marking::Constant(operand) => (true, Some(value), operand),
        Marking::Plain
        | Marking::Sort(..)
        | Marking::Kind(..)
        | Marking::Type(..)
        | Marking::Holding { .. } => (constant, None, value),
    };
    // Where nothing runs, `constant` changes nothing.
    let constant = constant && check.checker.rules.count_kept().position_here().in_code();
    // The declared type is filled as at the end of a statement before
    // the value is read against it, as a signature is.
    let binding = ended(check, |check| {
        let declaring = check.typing().bind_type(Fresh::NEW, mark, constant);
        let written = match declared {
            Some(Declared::Written(type_node)) => Some(written_type(check, type_node)?),
            Some(Declared::Of(type_, _)) => {
                Some(check.checker.rules.writing().written_typed(type_)?)
            }
            Some(Declared::Held(_)) | None => None,
        };
        Ok(declaring.answer(&mut check.typing(), written)?)
    })?;
    let open = luminus_checker_tokens::in_front::OpenStatement(check.statements_opened.open());
    // A part that jumps out of itself, with the rest of its sequence
    // after it, is the entry of a label in front of the statement.
    // A value that fails is taken back but what it said, and stands as
    // a value of the type declared (`failed`).
    let expected = binding.expected();
    let walked = luminus_checker_state::checker::failing(check, |check| {
        let (_, typed) =
            luminus_checker_tokens::view::framed(check, open, |check| match expected {
                _ if let Some(walk) = walk => walk(check),
                _ if crate::paths::labels::jumps_out(check, value) => {
                    crate::paths::labels::label(check, value, expected)
                }
                Some(expected) => Ok(check_against(check, value, expected)?),
                None => Ok(infer(check, value)?),
            })?;
        typed.map_err(|stop| blame(&mut check.checker, stop, at_node(value)))
    })?;
    let typed = match walked {
        Ok(typed) => {
            if let Some(computed) = computed {
                stand_at(check.tokens().checker, at_node(computed));
                check.typing().computes_no_type(typed.type_())?;
            }
            typed
        }
        Err(walk_failed) => failed(check.checker(), expected, value, walk_failed)?,
    };
    // The name is blamed where it is written.
    stand_at(check.tokens().checker, name.map_or(at_node(value), at_name));
    let (level, binding) = crate::patterns::rows::in_block(check, |check, writing| {
        writing.in_statement.clear();
        writing.reserve(&mut check.tokens(), 1);
        writing
            .written(&mut check.tokens(), name)
            .and_then(|written| {
                let name = written.map(|written| check.checker.rules.name(written));
                let binding = match check.statement_walk.take_read_after(value) {
                    Some(read) => binding.read_after(&mut check.typing(), read)?,
                    None => binding,
                };
                let valued = binding.answer(&mut check.typing(), typed)?;
                let valued = luminus_checker_asking::unify::next(&mut check.asking(), valued)?;
                let binding = valued.bound(&mut check.typing(), &mut writing.sequence, name)?;
                Ok((
                    writing.entered(&mut check.tokens(), written, binding),
                    binding,
                ))
            })
    })?;
    luminus_checker_tokens::in_front::decided_late(&mut check.asking(), binding)?;
    Ok((level, binding))
}

/// What stands for the value of a statement whose walk failed
/// (`language/errors.md`, What a run reports): an unknown nothing fills,
/// of the type the statement declares, or of a type that is another
/// where it declares none (`Purpose::Failed`). The statements after it
/// are checked against that type, and what reads more of it waits on it
/// to the end, which says nothing of it.
fn failed(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    expected: Option<Expected>,
    value: Node,
    failed: luminus_checker_state::checker::Failed,
) -> Stopping<Typed> {
    let expected = match expected {
        Some(expected) => expected,
        None => {
            let (unknown, type_) = check.typing().type_hole()?;
            let place = check.here.place(at_node(value));
            let entry = luminus_checker_state::checker::unknowns(check).entry_mut(unknown);
            (entry.role, entry.place) = (Purpose::Failed(failed), place);
            check.typing().as_expected(&type_)?
        }
    };
    let (_, typed) = unknown_at(
        check.checker(),
        expected,
        at_node(value),
        Purpose::Failed(failed),
    )?;
    Ok(typed)
}
