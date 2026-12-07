//! A tuple type and a tuple value (`language/syntax.md`, Tuple types).
//!
//! A tuple with no type to take, where several fields hold one local that
//! a later type names, names the first of them (`tuple_of_its_fields`).
//!
//! Time: O(the fields), each walked once.

use crate::calls::call::builds;
use crate::calls::entries::{Entries, One, argument, read_entries};
use crate::front::bound_in_front::named;
use crate::functions::signatures::{SourceBinders, as_written};
use crate::walk::entries::infer;
use crate::walk::root::Walking;
use luminus_abstract_syntax::Node;
use luminus_checker_state::checker::{
    Answered as _, Reading as _, Stop, Stopping, node as at_node,
};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::call::checked::checked;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_unification::function_drivers::of_signature;
use luminus_diagnostics::{Code, Message};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::terms::Class;
use luminus_rules::{
    Asked, BinderPart, DefaultPart, Expected, Fresh, QuoteTarget, Shape, Sign, Typed, Value,
    quote_naming,
};

/// The rule of a tuple type over the binders of the source: the type
/// typed. Where it is the result of a function, a `_` in the place of an
/// argument is a field with no name. The scope is left as it was found.
pub(crate) fn tuple_type(check: &mut Walking<'_>, binders: &[Node]) -> Stopping<Typed> {
    let holes = check.statement_walk.signature_holes().len();
    let binders = &if check.statement_walk.result_parameters().is_some() {
        of_signature(&check.checker, binders)
    } else {
        as_written(binders)
    };
    let source = SourceBinders::new(check, binders);
    let typed = luminus_checker_unification::function_drivers::tuple_type_driven(
        check,
        binders.len(),
        |check, position, _| source.binder(check, position),
        |check, position, _, asked| source.default(check, position, asked),
        |check, position, local| source.bound(check, position, local),
    );
    check.statement_walk.drop_signature_holes(holes);
    typed
}

/// The rule of a tuple over the entries of the source, against the tuple
/// type expected.
// tidy(decides shape): a tuple at an unknown type makes its own
pub(crate) fn tuple<'s>(
    check: &mut Walking<'s>,
    node: Node,
    entries: impl Iterator<Item = Node>,
    expected: Expected,
) -> Stopping<Typed> {
    let weak = check
        .checker
        .rules
        .converting()
        .weak_head(expected.type_())?;
    let mut opened = None;
    let signs = match check.typing().shape(weak)? {
        (Shape::TupleType, weak) => {
            let telescope = check.typing().open(weak)?;
            let signs = check.checker.rules.converting().signature(&telescope)?;
            opened = Some(telescope);
            signs
        }
        (Shape::Unknown { .. }, _) => {
            let typed = tuple_of_its_fields(check, node, entries)?;
            return checked(&mut check.tokens(), node, typed, expected);
        }
        // A proof of an equality that stands for a tuple of proofs: its
        // fields have the names of the fields compared, and each is
        // written.
        _ => match check.checker.rules.converting().proof_fields(weak)? {
            Some(telescope) => check
                .checker
                .rules
                .converting()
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
    let callee = builds(check.checker(), expected.type_())?;
    let fields = read_entries(
        &mut check.checker,
        node,
        entries,
        &signs,
        callee,
        Entries::Values,
        One::Field,
    )?;
    luminus_checker_tokens::call::called::fill_and_tuple(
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
// tidy(as_it_stands): the local a bare name in a field holds, forced: a value that is no local, an
// unknown among them, holds none
pub(crate) fn tuple_of_its_fields<'s>(
    check: &mut Walking<'s>,
    node: Node,
    entries: impl Iterator<Item = Node>,
) -> Stopping<Typed> {
    let statement = check.checker.here.statement();
    let mut fields: Vec<TupleField<'s>> = Vec::new();
    for entry in entries {
        let form = statement.entry(entry);
        let bare = statement.expression(form.value).name();
        let Some(name) = form.name.or(bare) else {
            return Err(check.checker.error_found_by(
                Code::CannotInfer,
                "syntax.md#tuple-types",
                at_node(form.value),
                Message::new(
                    "a field of a tuple with no type to take is `name = e` or a bare local: declare the type",
                ),
            ));
        };
        let began = check.checker.rules.counting().began();
        // The field stands in the tuple once its type is made: what its
        // walk uses is counted there.
        let walked = luminus_rules::Typing::part_apart(check, |check| infer(check, form.value))?;
        let typed = named(check, form.value, began, walked)?;
        let value = check.typing().value(&typed)?;
        // A bare name holds the local it is, as it stands.
        let held = bare.and(
            check
                .checker
                .rules
                .converting()
                .force(value)?
                .as_it_stands()
                .local(),
        );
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
struct TupleField<'s> {
    name: &'s str,
    part: Option<FieldPart>,
    type_: Value,
    held: Option<luminus_rules::Local>,
}

/// What a field of a tuple that makes its own type holds: a part walked
/// apart. A field with none is the place a pattern bound, used where the
/// field stands.
enum FieldPart {
    Walked(Typed),
}

/// The tuple of these fields, with the type it makes of them. `uses`
/// says that no walk said yet that a field holds its local: the tuple
/// says it where the field stands.
fn tuple_of<'s>(
    check: &mut Walking<'s>,
    node: Node,
    mut fields: Vec<TupleField<'s>>,
    uses: bool,
) -> Stopping<Typed> {
    // A local that several fields hold is named, in the types of the
    // fields after, by the first that holds it: a program that wants the
    // others equal to it declares the type (`language/syntax.md`, Tuple
    // types).
    let depth =
        luminus_rules::terms::Depth::OUTERMOST.deeper(check.checker.scope.entries().len() as u32);
    let mut named = Vec::new();
    // The type of each field of the type written so far; its variable is
    // the entry of the scope its binder made.
    let mut types: Vec<Value> = Vec::new();
    let tuple_type = luminus_checker_unification::function_drivers::tuple_type_driven(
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
            let term = quote_naming(
                &mut check.typing(),
                type_,
                QuoteTarget::Here,
                &naming,
                &mut named,
            )
            .map_err(Stop::from)?;
            let environment = check.checker.rules.writer().environment_now();
            let typed = check.typing().infer_written(term, environment)?;
            let type_value = check.typing().value(&typed)?;
            types.push(type_value);
            // A field whose value is a local held `ghost` is marked so,
            // where its type does not already say it.
            let held_ghost = fields[position]
                .held
                .and_then(|local| check.checker.scope.locals().get(&local))
                .is_some_and(|binder| {
                    check.checker.scope.binders()[*binder as usize].mark == Some(Class::Ghost)
                });
            let mark = (held_ghost
                && !matches!(
                    check
                        .checker
                        .rules
                        .converting()
                        .held(None, type_value, luminus_rules::Held::Linear)
                        .refused_as_none()?,
                    Some(luminus_rules::Held::Ghost)
                ))
            .then_some(Class::Ghost);
            let name = Some(check.checker.rules.name(name));
            Ok::<_, Stop>(BinderPart {
                name,
                mark,
                constant: false,
                type_: typed,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.checker.scope.enter(None, local),
    );
    let expected = check.typing().as_expected(&tuple_type?)?;
    let count = fields.len();
    luminus_checker_tokens::call::checked::tupled(check, expected, count, |check, parameter| {
        let field = &mut fields[parameter.position];
        let (part, held) = (field.part.take(), field.held);
        // A field a pattern bound is its place, used where it stands.
        let typed = match (part, uses, held) {
            (Some(FieldPart::Walked(walked)), _, _) => walked,
            (None, true, Some(local)) => check.typing().variable(Fresh::NEW, local)?,
            _ => return Err(luminus_rules::Wrong::malformed().into()),
        };
        checked(&mut check.tokens(), node, typed, parameter.expected)
    })
}
