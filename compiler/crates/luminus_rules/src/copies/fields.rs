//! The fields of a value of the program and the types they stand at
//! (`language/compilation.md`, Layout): of a tuple, or of a constructor of
//! a `type`, each with how it is held, given the values of the fields
//! before it where they are known. A part found through a path of fields
//! of a binder whose type is known, or among the fields of a value the
//! checker computed, stands at the type its constructor or its tuple
//! gives it there: the type a function written in a body is laid out at,
//! since its form writes no result type.
//!
//! Each is a function over the view of typing, which holds those of
//! counting and of conversion, the machine and the writer: it names
//! nothing of the check, so the walk of copies calls it and it calls
//! nothing of the walk back.
//!
//! Time: the fields read and those before each, a telescope step each.
//! Space: the types of those fields.

use crate::value::{Arguments, Value};
use luminus_rules_block_in_work::layer::ReadsWork;
use luminus_rules_block_in_work::run::{Refusal, Rule};
use luminus_rules_conversion::class::Held;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::ConstructorsForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::rules_only::WorkForRules;
use luminus_rules_conversion::weak_head::SettledHead;
use luminus_rules_typing::layer::Typing;
use luminus_rules_use_count::layer::HoldsCounting;
use luminus_rules_use_count::log::Given;
use luminus_rules_use_count::rules_only::CompiledForRules;

/// How each field of a value is held in the program, none where it is
/// erased, with its type.
pub(super) type FieldsHeld = Vec<(Option<Held>, Value)>;

/// How each of the first `count` fields of a value of `type_` is held in
/// the program, none where it is erased, with its type: of a tuple, or of
/// the constructor of that number, or of the one constructor of a `type`
/// where none is given. The fields are given their values where they are
/// known, new variables where not. None where the type is of no such
/// form.
pub(super) fn fields_held(
    check: &mut Typing<'_, '_>,
    type_: Value,
    constructor: Option<luminus_terms::ConstructorNumber>,
    values: Option<&[Value]>,
    count: usize,
) -> Rule<Option<FieldsHeld>> {
    let settled = check.converting().settled_head(type_)?;
    let mut telescope = match (settled.head(), constructor) {
        (SettledHead::TupleType(closure), None) => check.converting().telescope_of(closure)?,
        _ => {
            let Some(former) = settled.member_applied(check.state().region()) else {
                return Ok(None);
            };
            let mentions = check
                .state()
                .constructor_mentions(check.work(), former.mention());
            let mention = match (constructor, &mentions[..]) {
                (Some(number), _) => number.item(&mentions).copied(),
                (None, [one]) => Some(*one),
                (None, _) => None,
            };
            let Some(mention) = mention else {
                return Ok(None);
            };
            let (Some(telescope), _) = check.converting().fields_of(former, mention)? else {
                return Ok(None);
            };
            telescope
        }
    };
    let mut fields = Vec::with_capacity(count);
    for field in 0..count {
        if telescope.given() >= telescope.count() {
            return Ok(None);
        }
        let mark = check.converting().next_binder(&telescope)?.mark;
        let type_ = check.converting().parameter(&telescope)?;
        let held = check
            .counting()
            .held_where_given(Held::Linear, type_, mark, Given::field())?;
        fields.push((held, type_));
        match values.and_then(|values| values.get(field)) {
            Some(&value) => check.converting().give(&mut telescope, value)?,
            None => {
                check.converting().bind(&mut telescope)?;
            }
        }
    }
    Ok(Some(fields))
}

/// The type of each field of a value of `type_`, of the constructor
/// `constructor` or a tuple, at the fields' values (`fields_held`); each
/// none where the type is not known.
pub(super) fn field_types(
    check: &mut Typing<'_, '_>,
    type_: Option<Value>,
    constructor: Option<luminus_terms::ConstructorNumber>,
    values: &[Value],
) -> Result<Vec<Option<Value>>, Refusal> {
    let held = match type_ {
        Some(type_) => fields_held(check, type_, constructor, Some(values), values.len())?,
        None => None,
    };
    Ok(match held {
        Some(held) => held.into_iter().map(|(_, type_)| Some(type_)).collect(),
        None => vec![None; values.len()],
    })
}

/// The type of what a value known is read as through its fields, `fields`
/// the innermost last: the value's own type where the walk knows it, else
/// read off its head, then each field's of the constructor or the tuple
/// it is taken from, at the fields before it (`fields_held`). None where
/// a type on the way is not known. O(the fields, and the fields before
/// each).
pub(super) fn type_through(
    check: &mut Typing<'_, '_>,
    (mut value, known): (Value, Option<Value>),
    fields: &[u32],
) -> Result<Option<Value>, Refusal> {
    let mut type_ = match known {
        Some(type_) => type_,
        None => match check.type_of_value(value)? {
            Some(type_) => type_,
            None => return Ok(None),
        },
    };
    for &field in fields.iter().rev() {
        let form = check
            .converting()
            .weak_head(value)?
            .as_it_stands_or_fault()?;
        let (constructor, values) = match form.tuple() {
            Some(tuple) => (None, check.state().region()[tuple].fields()),
            None => {
                let mut converting = check.converting();
                let (writer, machine) = converting.work_and_state();
                match machine.taken(writer, Value::from(form))? {
                    Some((number, values)) => (Some(number), values),
                    None => return Ok(None),
                }
            }
        };
        let values = arguments_of(check, values);
        let count = field as usize + 1;
        let Some(held) = fields_held(check, type_, constructor, Some(&values), count)? else {
            return Ok(None);
        };
        let (Some(&(_, field_type)), Some(&field_value)) =
            (held.last(), values.get(field as usize))
        else {
            return Ok(None);
        };
        (type_, value) = (field_type, field_value);
    }
    Ok(Some(type_))
}

/// The values of a run, in order.
pub(super) fn arguments_of<'s>(check: &impl ReadsWork<'s>, run: Arguments) -> Vec<Value> {
    (0..run.count())
        .filter_map(|position| check.state().region().argument(run, position))
        .collect()
}
