//! The constructor each part with no tag of a value holds, where a copy
//! writes it to memory (`language/compilation.md`, Layout): a type of
//! several constructors whose indices leave one at each instance is laid
//! out with no tag, so the copy says which one, as a path through a field
//! reads it (`fields_by_constructor`): the constructor at the value's
//! head, else the one its type leaves by its indices.
//!
//! The parts are walked in the order a write stores them: a record's
//! fields in order, each at the type the fields before it give it, and a
//! part with no tag as the record of its constructor. The walk does not
//! go into an array or a variant with a tag, whose parts it does not
//! name, and it stops at an `Unaligned` part and at the first part whose
//! constructor nothing tells, so each answer is of the part a write meets
//! at that place, and a write that meets a part past the answers waits.
//!
//! tidy(raw_constructor_number): the copies name a constructor by its number in its type, as
//! data that holds no term of the rules
//!
//! Time: each part of the layout the walk reaches once, a telescope step
//! for each field. Space: the parts waiting, the fields of the records
//! open on the way.

use super::fields::arguments_of;
use crate::value::Value;
use luminus_copies::{Layout, Layouts};
use luminus_rules_block_in_work::layer::ReadsWork;
use luminus_rules_block_in_work::run::Refusal;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_conversion::rules_only::WorkForRules;
use luminus_rules_typing::layer::Typing;
use luminus_structures::Id;

/// The constructor of each part with no tag of `value`, of the type
/// `type_` laid out at `layout`, in the order a write stores the parts,
/// up to the first one nothing tells.
// tidy(ends): each part of the layout is pushed once, by the record that holds it, and a layout
// holds only layouts written before it
pub(super) fn held_constructors(
    check: &mut Typing<'_, '_>,
    layouts: &Layouts,
    (layout, type_, value): (Id<Layout>, Value, Value),
) -> Result<Vec<u32>, Refusal> {
    let mut held = Vec::new();
    let mut waiting = vec![(layout, type_, Some(value))];
    while let Some((layout, type_, value)) = waiting.pop() {
        let record = match layouts.layout(layout) {
            Layout::Record { .. } => layout,
            Layout::Untagged { records, .. } => {
                let Some(fields) = check.fields_by_constructor(type_, value)? else {
                    return Ok(held);
                };
                let constructor = fields.constructor.raw();
                let Some(&record) = layouts.records(records).get(constructor as usize) else {
                    return Ok(held);
                };
                held.push(constructor);
                record
            }
            Layout::Unaligned { .. } => return Ok(held),
            Layout::Scalar { .. }
            | Layout::Array { .. }
            | Layout::Tagged { .. }
            | Layout::Niche { .. } => continue,
        };
        let Layout::Record { fields: at, .. } = layouts.layout(record) else {
            return Ok(held);
        };
        let Some(fields) = check.fields_by_constructor(type_, value)? else {
            return Ok(held);
        };
        let values = match value {
            Some(value) => known_fields(check, value)?,
            None => None,
        };
        let mut parts = Vec::with_capacity(fields.count);
        if let Some(mut telescope) = fields.telescope {
            for field in 0..fields.count {
                if telescope.given() >= telescope.count() {
                    return Ok(held);
                }
                let field_type = check.converting().parameter(&telescope)?;
                let field_value = values
                    .as_ref()
                    .and_then(|values| values.get(field).copied());
                if let Some(Some(place)) = layouts.fields(at).get(field) {
                    parts.push((place.layout, field_type, field_value));
                }
                match field_value {
                    Some(given) => check.converting().give(&mut telescope, given)?,
                    None => {
                        check.converting().bind(&mut telescope)?;
                    }
                }
            }
        }
        waiting.extend(parts.into_iter().rev());
    }
    Ok(held)
}

/// The fields of a value written with them, a tuple or a constructor
/// applied; none for any other.
fn known_fields(check: &mut Typing<'_, '_>, value: Value) -> Result<Option<Vec<Value>>, Refusal> {
    let form = check
        .converting()
        .weak_head(value)?
        .as_it_stands_or_fault()?;
    let run = match form.tuple() {
        Some(tuple) => check.state().region()[tuple].fields(),
        None => {
            let mut converting = check.converting();
            let (writer, machine) = converting.work_and_state();
            match machine.taken(writer, Value::from(form))? {
                Some((_, run)) => run,
                None => return Ok(None),
            }
        }
    };
    Ok(Some(arguments_of(check, run)))
}
