//! A tuple type and a tuple value (`language/syntax.md`, Tuple types).
//!
//! A tuple with no type to take, where several fields hold one local that
//! a later type names, names the first of them (`tuple_of_its_fields`).
//!
//! Time: O(the fields), each walked once.

use luminus_checker_state::checker::{Answered as _, Reading as _};
use luminus_diagnostics::{Code, Message};

use luminus_reduced::{Expression, Node};
use luminus_rules::terms::Class;
use luminus_rules::{
    Asked, BinderPart, DefaultPart, Expected, Fresh, QuoteTarget, Shape, Sign, Typed, Value,
    quote_naming,
};

use crate::call::{Entries, One, argument, read_entries};
use crate::expression::{builds, infer};
use crate::front::named;
use crate::layer::Walking;
use crate::signatures::{SourceBinders, as_written};
use luminus_checker_asking::function_drivers::of_signature;
use luminus_checker_state::checker::{Stop, Stopping, escaped, node as at_node};
use luminus_checker_tokens::checked::checked;

/// The rule of a tuple type over the binders of the source: the type
/// typed. Where it is the result of a function, a `_` in the place of an
/// argument is a field with no name. The scope is left as it was found.
pub(crate) fn tuple_type(check: &mut Walking<'_>, binders: &[Node]) -> Stopping<Typed> {
    let holes = check.statement_walk.signature_holes.len();
    let binders = &if check.statement_walk.result_parameters().is_some() {
        of_signature(check, binders)
    } else {
        as_written(binders)
    };
    let source = SourceBinders::new(check, binders);
    let typed = luminus_checker_asking::function_drivers::tuple_type_driven(
        check,
        binders.len(),
        |check, position, _| source.binder(check, position),
        |check, position, _, asked| source.default(check, position, asked),
        |check, position, local| source.bound(check, position, local),
    );
    check.statement_walk.signature_holes.truncate(holes);
    typed
}

/// The rule of a tuple over the entries of the source, against the tuple
/// type expected.
pub(crate) fn tuple<'s>(
    check: &mut Walking<'s>,
    node: Node,
    entries: impl Iterator<Item = Node>,
    expected: Expected,
) -> Stopping<Typed> {
    let weak = check.weak_head(expected.type_())?;
    let mut opened = None;
    let signs = match check.shape(weak)? {
        (Shape::TupleType, weak) => {
            let telescope = check.open(weak)?;
            let signs = check.signature(&telescope)?;
            opened = Some(telescope);
            signs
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
            None => return Err(luminus_rules::Wrong::TupleUnexpected.into()),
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
    luminus_checker_tokens::called::fill_and_tuple(
        check,
        node,
        expected,
        (opened, &signs),
        &fields,
        &mut |check, call, entry, parameter, sign| {
            argument(check, call, Some(entry), parameter, sign)
        },
    )
}

/// A tuple with no type to take: it makes its own from its fields, each
/// `name = e` or a bare local. A field's type is the type of its value,
/// and where that type names a local an earlier field holds bare, it
/// names that field. Where several fields hold the local, it names the
/// first (`language/syntax.md`, Tuple types). O(the fields and the types
/// written).
pub(crate) fn tuple_of_its_fields<'s>(
    check: &mut Walking<'s>,
    node: Node,
    entries: impl Iterator<Item = Node>,
) -> Stopping<Typed> {
    let statement = check.state.statement();
    let mut fields: Vec<TupleField<'s>> = Vec::new();
    for entry in entries {
        let form = statement.entry(entry);
        let bare = match statement.expression(form.value) {
            Expression::Name(name) => Some(name),
            Expression::Literal { .. }
            | Expression::Hole
            | Expression::Sort
            | Expression::SelfValue
            | Expression::SelfType
            | Expression::Constructor { .. }
            | Expression::Marked { .. }
            | Expression::Operand { .. }
            | Expression::TupleType { .. }
            | Expression::Tuple { .. }
            | Expression::List { .. }
            | Expression::Array { .. }
            | Expression::Block { .. }
            | Expression::Type { .. }
            | Expression::Function { .. }
            | Expression::FunctionType { .. }
            | Expression::Lambda { .. }
            | Expression::Match { .. }
            | Expression::Loop { .. }
            | Expression::Operation { .. }
            | Expression::Error => None,
        };
        let Some(name) = form.name.or(bare) else {
            return Err(check.state.error_found_by(
                Code::CannotInfer,
                "syntax.md#tuple-types",
                at_node(form.value),
                Message::new(
                    "a field of a tuple with no type to take is `name = e` or a bare local: declare the type",
                ),
            ));
        };
        let began = check.began();
        // The field stands in the tuple once its type is made: what its
        // walk uses is counted there.
        let walked = luminus_rules::Typing::part_apart(check, |check| infer(check, form.value))?;
        let typed = named(check, form.value, began, walked)?;
        let value = check.value(&typed)?;
        let held = match (bare, check.force(value)?) {
            (Some(_), Value::Local(local)) => Some(local),
            _ => None,
        };
        fields.push(TupleField {
            name: statement.text(name),
            type_: typed.type_(),
            part: Some(FieldPart::Walked(
                typed
                    .standing_anywhere()
                    .answer()
                    .ok_or(luminus_rules::Wrong::malformed())?,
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
    pub(crate) type_: Value,
    pub(crate) held: Option<luminus_rules::Local>,
}

/// What a field of a tuple that makes its own type holds: a part walked
/// apart. A field with none is the place a pattern bound, used where the
/// field stands.
pub(crate) enum FieldPart {
    Walked(Typed),
}

/// The tuple of these fields, with the type it makes of them. `uses`
/// says that no walk said yet that a field holds its local: the tuple
/// says it where the field stands.
pub(crate) fn tuple_of<'s>(
    check: &mut Walking<'s>,
    node: Node,
    mut fields: Vec<TupleField<'s>>,
    uses: bool,
) -> Stopping<Typed> {
    // A local that several fields hold is named, in the types of the
    // fields after, by the first that holds it: a program that wants the
    // others equal to it declares the type (`language/syntax.md`, Tuple
    // types).
    let depth = luminus_rules::terms::Depth::OUTERMOST.deeper(check.state.scope().len() as u32);
    let mut named = Vec::new();
    // The type of each field of the type written so far; its variable is
    // the entry of the scope its binder made.
    let mut types: Vec<Value> = Vec::new();
    let tuple_type = luminus_checker_asking::function_drivers::tuple_type_driven(
        check,
        fields.len(),
        |check, position, _| {
            let (name, type_) = (fields[position].name, fields[position].type_);
            // Each local a field before holds names the binder of the
            // first field that holds it.
            let mut naming: Vec<(luminus_rules::Local, luminus_rules::terms::BinderLevel)> =
                Vec::new();
            for (before, field) in fields[..position].iter().enumerate() {
                if let Some(held) = field.held
                    && !naming.iter().any(|(named, _)| *named == held)
                {
                    naming.push((held, depth.deeper(before as u32).next_binder()));
                }
            }
            let term = quote_naming(check, type_, QuoteTarget::Here, &naming, &mut named)
                .map_err(escaped)?;
            let environment = check.writer().environment_now();
            let typed = check.infer_written(term, environment)?;
            let type_value = check.value(&typed)?;
            types.push(type_value);
            // A field whose value is a local held `ghost` is marked so,
            // where its type does not already say it.
            let run = &check.below.state;
            let held_ghost = fields[position]
                .held
                .and_then(|local| run.locals().get(&local))
                .is_some_and(|binder| run.binders()[*binder as usize].mark == Some(Class::Ghost));
            let mark = (held_ghost
                && !matches!(
                    check
                        .held(None, type_value, luminus_rules::Held::Linear)
                        .refused_as_none()?,
                    Some(luminus_rules::Held::Ghost)
                ))
            .then_some(Class::Ghost);
            let name = Some(check.rules.name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark,
                constant: false,
                type_: typed,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.state.enter(None, local),
    );
    let expected = check.as_expected(&tuple_type?)?;
    let count = fields.len();
    luminus_checker_tokens::checked::tupled(check, expected, count, |check, parameter| {
        let field = &mut fields[parameter.position];
        let (part, held) = (field.part.take(), field.held);
        // A field a pattern bound is its place, used where it stands.
        let typed = match (part, uses, held) {
            (Some(FieldPart::Walked(walked)), _, _) => walked,
            (None, true, Some(local)) => check.variable(Fresh::NEW, local)?,
            _ => return Err(luminus_rules::Wrong::malformed().into()),
        };
        checked(check, node, typed, parameter.expected)
    })
}
