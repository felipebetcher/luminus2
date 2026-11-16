//! A tuple type and a tuple value (`language/syntax.md`, Tuple types).
//!
//! A tuple with no type to take, where several fields hold one local that
//! a later type names, names the first of them (`tuple_of_its_fields`).
//!
//! Time: O(the fields), each walked once.

use luminus_diagnostics::{Code, Message};

use luminus_kernel::{Asked, BinderPart, DefaultPart, Expected, Fresh, Shape, Sign, Typed, Value};
use luminus_syntax::{Expression, Node};
use luminus_terms::{Class, Unknown};

use crate::call::{Entries, One, argument, read_entries};
use crate::elaboration::{Ck, Elab, Stop, node as at_node};
use crate::expression::{builds, checked, escaped, infer, left_out_of};
use crate::front::named;
use crate::signatures::{SourceBinders, as_written, of_signature};
use luminus_kernel::{QuoteTarget, quote_naming};

/// The rule of a tuple type over the binders of the source: the type
/// typed. Where it is the result of a function, a `_` in the place of an
/// argument is a field with no name. The scope is left as it was found.
pub(crate) fn tuple_type(check: &mut Ck<'_>, binders: &[Node]) -> Elab<Typed<Unknown>> {
    let depth = check.run().scope.len();
    let binders = &if check.run().scoped.result_parameters().is_some() {
        of_signature(check, binders)
    } else {
        as_written(binders)
    };
    let source = SourceBinders::new(check, binders);
    // The result parameters are those of this tuple alone: no binder
    // walked here is a result.
    let outside = crate::scoped::Scoped::RESULT_PARAMETERS.to(None);
    let typed = crate::scoped::holes_within(check, |check| {
        crate::scoped::during(check, outside, |check| {
            check.tuple_type(
                Fresh::NEW,
                binders.len(),
                |check, position, _| source.binder(check, position),
                |check, position, _, asked| source.default(check, position, asked),
                |check, position, local| source.bound(check, position, local),
            )
        })
    });
    check.run_mut().leave(depth);
    typed
}

/// The rule of a tuple over the entries of the source, against the tuple
/// type expected.
pub(crate) fn tuple<'s>(
    check: &mut Ck<'s>,
    node: Node,
    entries: impl Iterator<Item = Node>,
    expected: Expected<Unknown>,
) -> Elab<Typed<Unknown>> {
    let weak = check.weak_head(expected.type_())?;
    let mut opened = None;
    let signs = match check.shape(weak)? {
        (Shape::TupleType, weak) => {
            let telescope = check.open(weak)?;
            opened = Some(telescope);
            check.signature(&telescope)?
        }
        (Shape::Unknown { .. }, _) => {
            let typed = tuple_of_its_fields(check, node, entries)?;
            return checked(check, node, typed, expected);
        }
        // A proof of an equality that stands for a tuple of proofs: its
        // fields have the names of the fields compared, and each is
        // written.
        _ => match check.proof_fields(weak)? {
            Some(telescope) => check
                .signature(&telescope)?
                .into_iter()
                .skip(telescope.given() as usize)
                .map(|sign| Sign {
                    mark: None,
                    asked: Asked::Written,
                    ..sign
                })
                .collect(),
            None => return Err(luminus_kernel::Wrong::TupleUnexpected.into()),
        },
    };
    let callee = builds(check, expected.type_())?;
    let fields = read_entries(
        check,
        node,
        entries,
        &signs,
        callee,
        Entries::Values,
        One::Field,
    )?;
    let count = signs.len();
    let fill = |check: &mut Ck<'_>| {
        check.tuple(Fresh::NEW, expected, count, |check, parameter| {
            let position = parameter.position;
            argument(check, node, fields[position], parameter, &signs[position])
        })
    };
    match opened {
        Some(telescope) => {
            let left_out = left_out_of(check, &fields);
            crate::tokens::calling(check, &telescope, &left_out, fill)
        }
        None => fill(check),
    }
}

/// A tuple with no type to take: it makes its own from its fields, each
/// `name = e` or a bare local. A field's type is the type of its value,
/// and where that type names a local an earlier field holds bare, it
/// names that field. Where several fields hold the local, it names the
/// first (`language/syntax.md`, Tuple types). O(the fields and the types
/// written).
pub(crate) fn tuple_of_its_fields<'s>(
    check: &mut Ck<'s>,
    node: Node,
    entries: impl Iterator<Item = Node>,
) -> Elab<Typed<Unknown>> {
    let statement = check.run().statement;
    let mut fields: Vec<TupleField<'s>> = Vec::new();
    for entry in entries {
        let form = statement.entry(entry);
        let bare = match statement.expression(form.value) {
            Expression::Name(name) => Some(name),
            _ => None,
        };
        let Some(name) = form.name.or(bare) else {
            return Err(check.run_mut().error(
                Code::CannotInfer,
                at_node(form.value),
                Message::new(
                    "a field of a tuple with no type to take is `name = e` or a bare local: declare the type",
                ),
            ));
        };
        let began = check.began();
        // The field stands in the tuple once its type is made: what its
        // walk uses is counted there.
        let walked = check.walked_apart(|check| infer(check, form.value))?;
        let typed = named(check, form.value, &began, walked.part())?;
        let value = check.value(&typed)?;
        let held = match (bare, check.force(value)?) {
            (Some(_), Value::Local(local)) => Some(local),
            _ => None,
        };
        fields.push(TupleField {
            name: statement.token_text(name),
            type_: typed.type_(),
            part: Some(FieldPart::Walked(
                typed
                    .walked()
                    .map_err(|_| luminus_kernel::Wrong::Malformed)?,
            )),
            held,
        });
    }
    tuple_of(check, node, fields, false)
}

/// A field of a tuple that makes its own type: its name, the field, its
/// type, and the local it holds bare.
pub(crate) struct TupleField<'s> {
    pub(crate) name: &'s str,
    pub(crate) part: Option<FieldPart>,
    pub(crate) type_: Value<Unknown>,
    pub(crate) held: Option<luminus_kernel::Local<Unknown>>,
}

/// What a field of a tuple that makes its own type holds: a part walked
/// apart. A field with none is the place a pattern bound, used where the
/// field stands.
pub(crate) enum FieldPart {
    Walked(luminus_kernel::Walked<Unknown>),
}

/// The tuple of these fields, with the type it makes of them. `uses`
/// says that no walk said yet that a field holds its local: the tuple
/// says it where the field stands.
pub(crate) fn tuple_of<'s>(
    check: &mut Ck<'s>,
    node: Node,
    mut fields: Vec<TupleField<'s>>,
    uses: bool,
) -> Elab<Typed<Unknown>> {
    // A local that several fields hold is named, in the types of the
    // fields after, by the first that holds it: a program that wants the
    // others equal to it declares the type (`language/syntax.md`, Tuple
    // types).
    let depth = check.run().scope.len();
    let mut named = Vec::new();
    // The type of each field of the type written so far; its variable is
    // the entry of the scope its binder made.
    let mut types: Vec<Value<Unknown>> = Vec::new();
    let tuple_type = check.tuple_type(
        Fresh::NEW,
        fields.len(),
        |check, position, _| {
            let (name, type_) = (fields[position].name, fields[position].type_);
            // Each local a field before holds names the binder of the
            // first field that holds it.
            let mut naming: Vec<(luminus_kernel::Local<Unknown>, u32)> = Vec::new();
            for (before, field) in fields[..position].iter().enumerate() {
                if let Some(held) = field.held
                    && !naming.iter().any(|(named, _)| *named == held)
                {
                    naming.push((held, (depth + before) as u32));
                }
            }
            let term = quote_naming(check, type_, QuoteTarget::Here, &naming, &mut named)
                .map_err(escaped)?;
            let environment = check.run().writer.environment_now();
            let typed = check.infer(term, environment)?;
            let type_value = check.value(&typed)?;
            types.push(type_value);
            // A field whose value is a local held `ghost` is marked so,
            // where its type does not already say it.
            let run = check.run();
            let held_ghost = fields[position]
                .held
                .and_then(|local| run.locals.get(&local))
                .is_some_and(|binder| run.binders[*binder as usize].mark == Some(Class::Ghost));
            let mark = (held_ghost
                && !matches!(
                    check.held(None, type_value, luminus_kernel::Held::Linear),
                    Ok(luminus_kernel::Held::Ghost)
                ))
            .then_some(Class::Ghost);
            let name = Some(check.run_mut().writer.name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark,
                constant: false,
                type_: typed,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.run_mut().enter(None, local),
    );
    check.run_mut().leave(depth);
    let expected = check.as_expected(&tuple_type?)?;
    let count = fields.len();
    check.tuple(Fresh::NEW, expected, count, |check, parameter| {
        let field = &mut fields[parameter.position];
        let (part, held) = (field.part.take(), field.held);
        // A field a pattern bound is its place, used where it stands.
        let typed = match (part, uses, held) {
            (Some(FieldPart::Walked(walked)), _, _) => walked.part(),
            (None, true, Some(local)) => check.variable(Fresh::NEW, local)?,
            _ => return Err(luminus_kernel::Wrong::Malformed.into()),
        };
        checked(check, node, typed, parameter.expected)
    })
}
