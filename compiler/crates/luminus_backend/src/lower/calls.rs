//! The calls a body makes (`body.rs`): of a declared function, its row,
//! its C symbol, or the calls of C that run a thread (`threads.rs`); of
//! a copy; and of a function value, through its code address at the C
//! type of its prototype. Each pushes the work of its
//! arguments, each expected at the shape of the parameter it fills, and
//! the work that makes the call once they are made.
//!
//! A copy used as a value is called by C through its entry
//! (`language/compilation.md`, Values: "Every function used as a value
//! follows the C convention of the target"), so a function value is the
//! entry's code address and its call is a C call at the prototype the
//! copies keep for it.
//!
//! Time: O(the arguments of the call). Space: the work pushed.

use crate::code::declarations::Function;
use crate::code::declarations::Symbol;
use crate::code::function::Value;
use crate::code::{BlockWriter, CFunctionType, MachineType, NoWrap, Width};
use crate::lower::held;
use crate::lower::image::constant;
use crate::lower::laid::{Laid, Laids};
use crate::lower::memory::{self, Access};
use crate::lower::not_lowered::{Form, NotLowered};
use crate::lower::rows::key_values;
use crate::lower::runs::{Runs, text_bytes};
use crate::lower::work::{Around, Callee, Exit, Expect, Work};
use luminus_copies::{Copy, Layout, Node, Prototype, Row, Slot};
use luminus_structures::Id;

/// A call of a declared function: its row, or its C symbol, given
/// its arguments in the program; or the bytes of a text or a
/// constant and their alignment, whose address it is.
pub(super) fn call(
    (around, laids, work): (&Around<'_>, &mut Laids, &mut Vec<Work>),
    declared: Id<luminus_copies::Declared>,
    arguments: &[Id<Node>],
    expect: Expect,
) -> Result<Option<(Vec<u8>, u64)>, NotLowered> {
    let copies = around.copies;
    let refused = |form| NotLowered::Waits {
        form,
        declared: Some(declared),
    };
    let given: Vec<Id<Node>> = arguments
        .iter()
        .copied()
        .filter(|&argument| copies.read(argument) != Node::Erased)
        .collect();
    // The argument each parameter of the prototype is, by its binder.
    let operands = copies
        .declared(declared)
        .crossing
        .iter()
        .flat_map(|crossing| &crossing.binders)
        .map(|&binder| arguments.get(binder as usize).copied())
        .collect::<Option<Vec<Id<Node>>>>()
        .ok_or(NotLowered::Fault(
            "a C call with no argument at a binder of its prototype",
        ));
    let mut written = None;
    let (prototype, operands) = match around.runs.get(declared.index()) {
        Some(Runs::Row(Row::TextAddress)) => {
            let [text] = given[..] else {
                return Err(NotLowered::Fault("a text address of other than one text"));
            };
            return text_bytes(copies, text).map(|bytes| Some((bytes, 1)));
        }
        Some(&Runs::Constant(layout)) => {
            let [value] = given[..] else {
                return Err(NotLowered::Fault(
                    "a constant address of other than one value",
                ));
            };
            return constant(copies, laids, layout, value).map(Some);
        }
        Some(Runs::Exit(symbol)) => {
            let [status] = given[..] else {
                return Err(NotLowered::Fault("an exit of other than one status"));
            };
            work.push(Work::End { symbol: *symbol });
            let word = laids.scalar(MachineType::Integer(Width::Bits64));
            work.push(Work::Lower(status, Expect::Laid(word), Exit::Push));
            return Ok(None);
        }
        Some(Runs::Instruction {
            row,
            prototype,
            types,
            symbol,
            ..
        }) if let Some(access) = Access::of(*row) => {
            let cell = memory::cell(copies, laids, types)?;
            let laid = match expect {
                Expect::Laid(laid) => Some(laid),
                Expect::Own | Expect::Nothing => {
                    declared_result(copies, laids, declared, prototype.result())?
                }
            };
            written = access.writes().then_some(cell.element);
            let operands = operands?;
            work.push(Work::Memory {
                access,
                cell,
                arguments: operands.len(),
                laid,
                symbol: *symbol,
            });
            (prototype, operands)
        }
        Some(Runs::Instruction {
            prototype, keys, ..
        }) => {
            let operands = operands?;
            let keys = key_values(copies, arguments, keys)?;
            let laid = declared_result(copies, laids, declared, prototype.result())?;
            work.push(Work::Instruction {
                declared: declared.index(),
                arguments: operands.len(),
                keys,
                laid,
            });
            (prototype, operands)
        }
        Some(Runs::Row(_)) => return Err(NotLowered::Fault("a row as no call")),
        Some(Runs::Call {
            symbol,
            prototype,
            kept,
        }) => {
            let operands = operands?;
            // What C gives and the program drops, as `puts` gives its
            // `int`, is no value of the program, and has no shape.
            let laid = if *kept {
                declared_result(copies, laids, declared, prototype.result())?
            } else {
                None
            };
            work.push(Work::Call {
                callee: Callee::Symbol(*symbol),
                arguments: operands.len(),
                kept: *kept,
                laid,
            });
            (prototype, operands)
        }
        Some(Runs::Thread(_)) => {
            let operands = operands?;
            let prototype = &copies
                .declared(declared)
                .crossing
                .as_ref()
                .ok_or(NotLowered::Fault(
                    "a call of a declared function whose prototype the copies do not keep",
                ))?
                .prototype;
            let laid = declared_result(copies, laids, declared, prototype.result())?;
            work.push(Work::Thread {
                declared: declared.index(),
                arguments: operands.len(),
                laid,
            });
            (prototype, operands)
        }
        Some(Runs::NoPrototype) => {
            return Err(NotLowered::Fault(
                "a call of a declared function whose prototype the copies do not keep",
            ));
        }
        Some(Runs::NoRow) | None => return Err(refused(Form::NoRow)),
    };
    if operands.len() != prototype.parameters().len() {
        return Err(NotLowered::Fault(
            "a C call whose arguments are not one for each parameter of its prototype",
        ));
    }
    // The value a row of memory writes is of the cell's type; a function
    // value is a code address, its own entry's; any other is laid by its
    // layout at the instance.
    let count = prototype.parameters().len();
    let called = copies.declared(declared);
    let binders = called
        .crossing
        .as_ref()
        .map_or(&[][..], |crossing| &crossing.binders[..]);
    let mut expected = Vec::with_capacity(count);
    for place in 0..count {
        let valued = binders
            .get(place)
            .is_some_and(|&binder| called.values.iter().any(|value| value.binder == binder));
        expected.push(match written {
            Some(element) if place + 1 == count => Expect::Laid(element),
            _ if valued => Expect::Own,
            _ => Expect::Laid(crossing(
                (copies, laids),
                called.parameters.get(place).copied().flatten(),
            )?),
        });
    }
    for (&argument, expect) in operands.iter().zip(expected).rev() {
        work.push(Work::Lower(argument, expect, Exit::Push));
    }
    Ok(None)
}

/// The shape of the result of a declared function, of its layout at the
/// instance: none where its prototype has no result.
fn declared_result(
    copies: &luminus_copies::Copies,
    laids: &mut Laids,
    declared: Id<luminus_copies::Declared>,
    result: Option<&luminus_copies::CType>,
) -> Result<Option<Id<Laid>>, NotLowered> {
    let layout = copies.declared(declared).result;
    result
        .map(|_| crossing((copies, laids), layout))
        .transpose()
}

/// The shape of a value that crosses to C or back, of the layout the
/// copies keep for it. Its C type says how its bytes cross and never its
/// shape: the niche shape and a variant of no tag are one C union.
pub(super) fn crossing(
    (copies, laids): (&luminus_copies::Copies, &mut Laids),
    layout: Option<Id<Layout>>,
) -> Result<Id<Laid>, NotLowered> {
    let layout = layout.ok_or(NotLowered::Fault(
        "a value that crosses to C whose layout the copies do not keep",
    ))?;
    laids.of_layout(copies.layouts(), layout)
}

/// A call of a copy: its arguments in the program, each the shape of
/// the callee's binder it fills. The block of a held result is chosen
/// first, the block it goes into or a slot, so that an argument given
/// back in place is made in its place there, or copied there, and the
/// call passes no leaf of it (`held::in_place`).
pub(super) fn call_copy(
    (around, laids, work): (&Around<'_>, &mut Laids, &mut Vec<Work>),
    (callee, arguments): (Id<Copy>, &[Id<Node>]),
    (writer, into): (&mut BlockWriter<'_, '_>, Option<Id<Value>>),
) -> Result<(), NotLowered> {
    let copies = around.copies;
    let function = *around
        .functions
        .get(&callee)
        .ok_or(NotLowered::Fault("a call of a copy with no function"))?;
    let called = copies.copy(callee);
    let given: Vec<Id<Node>> = arguments
        .iter()
        .copied()
        .filter(|&argument| copies.read(argument) != Node::Erased)
        .collect();
    if given.len() != called.parameters() as usize {
        return Err(NotLowered::Fault(
            "a call of other arguments than the callee's binders",
        ));
    }
    let frame = copies.frame(callee);
    let mut expected = Vec::with_capacity(given.len());
    for place in 0..given.len() {
        expected.push(match frame.get(place).copied().flatten() {
            Some(layout) => Expect::Laid(laids.of_layout(copies.layouts(), layout)?),
            None => Expect::Nothing,
        });
    }
    let laid = called
        .result()
        .map(|layout| laids.of_layout(copies.layouts(), layout))
        .transpose()?;
    let (_, block) = held::with_result(writer, Vec::new(), laids.block(laid)?, into);
    let in_place = match block {
        Some(_) => held::in_place(copies, laids, callee)?,
        None => Vec::new(),
    };
    work.push(Work::Call {
        callee: Callee::Copy(function, block),
        arguments: given.len(),
        kept: true,
        laid,
    });
    for (place, (&argument, expect)) in given.iter().zip(expected).enumerate().rev() {
        let slot = u32::try_from(place).map(Slot);
        if let (Some(&(_, offset)), Some(block), Expect::Laid(laid)) = (
            in_place.iter().find(|(given, _)| Ok(*given) == slot),
            block,
            expect,
        ) {
            let at = writer.offset(block, offset);
            work.push(Work::Into {
                at,
                laid,
                kept: false,
            });
        }
        work.push(Work::Lower(argument, expect, Exit::Push));
    }
    Ok(())
}

/// The entry C calls of a copy used as a value.
pub(super) fn entry(around: &Around<'_>, copy: Id<Copy>) -> Result<Id<Function>, NotLowered> {
    around
        .entries
        .get(&copy)
        .copied()
        .ok_or(NotLowered::Fault("a copy used as a value with no entry"))
}

/// A call of a function value: the value, then its arguments in the
/// program, one for each parameter of the C prototype the copies keep
/// for the call, each of that parameter's shape.
pub(super) fn call_value(
    (around, laids, work): (&Around<'_>, &mut Laids, &mut Vec<Work>),
    (function, arguments): (Id<Node>, &[Id<Node>]),
    (prototype, c_type): (Id<Prototype>, Id<CFunctionType>),
) -> Result<(), NotLowered> {
    let copies = around.copies;
    let layouts = copies.prototype_layouts(prototype);
    let prototype = copies.prototype(prototype);
    let given: Vec<Id<Node>> = arguments
        .iter()
        .copied()
        .filter(|&argument| copies.read(argument) != Node::Erased)
        .collect();
    if given.len() != prototype.parameters().len() {
        return Err(NotLowered::Fault(
            "a call of a function value whose arguments are not one for each parameter of its prototype",
        ));
    }
    let laid = prototype
        .result()
        .map(|_| crossing((copies, laids), layouts.result))
        .transpose()?;
    work.push(Work::Call {
        callee: Callee::Code(c_type),
        arguments: given.len(),
        kept: true,
        laid,
    });
    let mut expected = Vec::with_capacity(given.len());
    for place in 0..given.len() {
        let layout = layouts.parameters.get(place).copied().flatten();
        expected.push(Expect::Laid(crossing((copies, laids), layout)?));
    }
    for (&argument, expect) in given.iter().zip(expected).rev() {
        work.push(Work::Lower(argument, expect, Exit::Push));
    }
    work.push(Work::Lower(function, Expect::Own, Exit::Push));
    Ok(())
}

/// The end of the process: `exit` of the status, which C converts to its
/// `int`, its low 32 bits.
pub(super) fn end(
    mut writer: BlockWriter<'_, '_>,
    symbol: Id<Symbol>,
    status: &[Id<Value>],
) -> Result<(), NotLowered> {
    let &[status] = status else {
        return Err(NotLowered::Fault("a status of other than one word"));
    };
    let status = writer.convert(status, Width::Bits32, false, NoWrap::default());
    writer.call_symbol(symbol, &[status]);
    writer.unreachable();
    Ok(())
}
