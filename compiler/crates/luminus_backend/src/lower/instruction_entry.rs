//! An instruction used as a value: the function that holds it
//! (`language/compilation.md`, Declared functions: "an instruction as
//! the function that holds it"). It is an entry C calls through its code
//! address, at the C type of the instruction's prototype, as every
//! function used as a value is, and its body is the instruction over its
//! parameters, lowered as a call of it in place is (`rows.rs`).
//!
//! Time: O(the parameters of the prototype). Space: one function for
//! each instruction used as a value.

use crate::code::declarations::Function;
use crate::code::{
    Convention, Declared, FunctionBuilder, FunctionFacts, Program, ScalarFacts, define,
};
use crate::lower::built::given_leaves;
use crate::lower::calls::crossing;
use crate::lower::laid::Laids;
use crate::lower::memory::Access;
use crate::lower::not_lowered::{Form, NotLowered};
use crate::lower::rows;
use crate::lower::runs::Runs;
use luminus_copies::Copies;
use luminus_structures::Id;

/// The function that holds the instruction a declared function runs as,
/// declared and written, by the name given. An instruction that reads
/// memory, or takes a key, is not held yet.
///
/// # Errors
///
/// A form not lowered yet: an instruction of memory, of a key, or of no
/// instruction, or whose C type passes other than one leaf for each
/// operand and its result; or what the verifier refuses.
pub(super) fn entry(
    (program, copies, laids): (&mut Program, &Copies, &mut Laids),
    declared: Id<luminus_copies::Declared>,
    runs: &Runs,
    name: String,
) -> Result<Id<Function>, NotLowered> {
    let not_held = NotLowered::Waits {
        form: Form::FunctionValue,
        declared: Some(declared),
    };
    let Runs::Instruction {
        row,
        prototype,
        keys,
        ..
    } = runs
    else {
        return Err(not_held);
    };
    if !keys.is_empty() || Access::of(*row).is_some() {
        return Err(not_held);
    }
    let c_type = program.c_type(prototype.clone());
    let signature = program.c_signature(c_type).ok_or(not_held.clone())?;
    let layout = copies.declared(declared).result;
    let result = prototype
        .result()
        .map(|_| crossing((copies, laids), layout))
        .transpose()?;
    let result_leaves = result.map_or(&[][..], |laid| &laids.get(laid).leaves[..]);
    if signature.parameters().len() != prototype.parameters().len()
        || signature.results() != result_leaves
        || result.is_some_and(|laid| laids.held(laid).is_some())
    {
        return Err(not_held);
    }
    let entry = program.declare(Declared {
        name,
        parameters: signature
            .parameters()
            .iter()
            .map(|&machine_type| (machine_type, ScalarFacts::default()))
            .collect(),
        results: signature.results().to_vec(),
        convention: Convention::C,
        facts: FunctionFacts::default(),
        c_type: Some(c_type),
    });
    let (mut builder, start) =
        FunctionBuilder::new(program, entry).ok_or(NotLowered::Fault("no entry"))?;
    let mut writer = builder.open(start);
    let operands: Vec<_> = writer.parameters().iter().collect();
    let given = rows::instruction(&mut writer, *row, prototype, &operands, &[])
        .map_err(NotLowered::Fault)?;
    let leaves = given_leaves(&mut writer, laids, result, given).map_err(NotLowered::Fault)?;
    writer.give(&leaves);
    let body = builder.finish()?;
    define(program, entry, body).map_err(NotLowered::Refused)?;
    Ok(entry)
}
