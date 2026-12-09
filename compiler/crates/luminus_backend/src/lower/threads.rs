//! `spawn` and `join` of `threads.lus` (`language/compilation.md`,
//! Declared functions): "`spawn` and `join` call `pthread_create` and
//! `pthread_join`, with one block from `malloc` for each thread, which
//! `join` frees. Where `malloc` or `pthread_create` fails, `spawn` gives
//! the state back."
//!
//! The block of a thread holds its `pthread_t` at offset 0, the code
//! address of `run` at 8, and from 16 the state, which the thread reads
//! first, then the result, which it writes over the state where it ends;
//! each at the first offset past 16 its alignment divides. A handle,
//! `Thread(R)`, is the address of the block: one word.
//!
//! Each instance of `spawn` has an entry C calls on the new thread, of
//! C's `void *(void *)`: it loads `run` and the state from the block,
//! calls `run` at the prototype the copies keep for it
//! (`Declared::values`), stores the result in the block, and gives the
//! null address. A held state is not loaded: `run` reads it in the
//! block. A held result is given in a slot of the entry, since C's `sret`
//! is no argument's place, then copied over the state; `join` copies it
//! out of the block before it frees it.
//!
//! A block is from `malloc`, aligned to 16 on both targets, so a state or
//! a result aligned past 16 waits.
//!
//! Time: O(the leaves of the state and of the result), and a copy of
//! each held one. Space: the same.

use crate::code::c_layout::c_layout;
use crate::code::declarations::{CFunctionType, Function, Symbol};
use crate::code::function::Value;
use crate::code::{
    Comparison, Convention, Declared, FunctionBuilder, FunctionFacts, MachineType, Paused, Program,
    ScalarFacts, Width, define,
};
use crate::lower::built::{Built, Given};
use crate::lower::held;
use crate::lower::laid::Laids;
use crate::lower::memory::{self, Place};
use crate::lower::not_lowered::{Form, NotLowered, waits};
use luminus_copies::{CType, Prototype};
use luminus_structures::Id;

/// The bytes of a `pthread_t` and of a code address.
// tidy(constant): the bytes of a word of the target, which `pthread_t` and a code address are
const WORD_BYTES: u64 = 8;
/// Where the code address of `run` is in a block: past the `pthread_t`.
const CODE_AT: u64 = WORD_BYTES;
/// Where the state and the result may start: past the code address.
const HEADER: u64 = CODE_AT + WORD_BYTES;
/// The alignment of a block from `malloc`.
// tidy(constant): what `malloc` aligns a block to, on both targets
const BLOCK_ALIGN: u64 = 16;

const WORD: CType = CType::Number {
    bytes: 8,
    signed: false,
};
const INT: CType = CType::Number {
    bytes: 4,
    signed: true,
};

/// The C functions a thread calls.
#[derive(Clone, Copy)]
pub(super) struct Symbols {
    malloc: Id<Symbol>,
    free: Id<Symbol>,
    create: Id<Symbol>,
    join: Id<Symbol>,
}

impl Symbols {
    pub(super) fn declare(program: &mut Program) -> Self {
        let address = CType::Address;
        Self {
            malloc: program.symbol(
                b"malloc",
                Prototype::new(vec![WORD], None, Some(address.clone())),
            ),
            free: program.symbol(b"free", Prototype::new(vec![address.clone()], None, None)),
            create: program.symbol(
                b"pthread_create",
                Prototype::new(vec![address.clone(); 4], None, Some(INT)),
            ),
            // `pthread_t` is one word on both targets: a pointer on
            // arm64-apple, an `unsigned long` on x86_64-linux, each passed
            // in an integer register.
            join: program.symbol(
                b"pthread_join",
                Prototype::new(vec![WORD, address], None, Some(INT)),
            ),
        }
    }
}

/// A row of `threads.lus` at one instance.
pub(super) enum Thread {
    /// `spawn`: the C type of its state and of the result of `run`, the
    /// C type `run` is called at, and the entry of its threads.
    Spawn {
        state: CType,
        result: CType,
        entry: Id<Function>,
        symbols: Symbols,
    },
    /// `join`: the C type of the result it gives.
    Join { result: CType, symbols: Symbols },
}

/// The offset of a part of a block past the header, at its alignment,
/// and its alignment.
fn placed(c_type: &CType) -> Result<(u64, u64, u64), NotLowered> {
    let layout = c_layout(c_type).ok_or(waits(Form::Record))?;
    if layout.align > BLOCK_ALIGN {
        return Err(NotLowered::Fault(
            "a state or a result of a thread aligned past the 16 bytes no type passes",
        ));
    }
    Ok((
        HEADER.next_multiple_of(layout.align),
        layout.align,
        layout.size,
    ))
}

/// The thread of an instance of `spawn`, its entry declared and
/// defined: `run` is called at `run`, whose one parameter is the state.
pub(super) fn spawned(
    program: &mut Program,
    laids: &mut Laids,
    (name, run): (String, &Prototype),
    symbols: Symbols,
) -> Result<Thread, NotLowered> {
    // A state or a result of no byte is no part of the prototype: it is
    // the empty record, which takes no byte of the block.
    let none = CType::Record(Vec::new());
    let state = match run.parameters() {
        [] => &none,
        [state] => state,
        _ => {
            return Err(NotLowered::Fault(
                "a run of a thread of more than one state",
            ));
        }
    };
    let result = run.result().unwrap_or(&none);
    let called = program.c_type(run.clone());
    let pointer = program.c_type(Prototype::new(
        vec![CType::Address],
        None,
        Some(CType::Address),
    ));
    let entry = program.declare(Declared {
        name,
        parameters: vec![(MachineType::Address, ScalarFacts::default())],
        results: vec![MachineType::Address],
        convention: Convention::C,
        facts: FunctionFacts::default(),
        c_type: Some(pointer),
    });
    define_entry(program, laids, entry, (state, result, called))?;
    Ok(Thread::Spawn {
        state: state.clone(),
        result: result.clone(),
        entry,
        symbols,
    })
}

/// The body of the entry of a thread: `run` of the state in the block,
/// its result stored over it.
fn define_entry(
    program: &mut Program,
    laids: &mut Laids,
    entry: Id<Function>,
    (state, result, run): (&CType, &CType, Id<CFunctionType>),
) -> Result<(), NotLowered> {
    let (state_at, state_align, _) = placed(state)?;
    let (result_at, result_align, _) = placed(result)?;
    let state_laid = laids.of_c(state)?;
    let result_laid = laids.of_c(result)?;
    let (mut builder, start) =
        FunctionBuilder::new(program, entry).ok_or(NotLowered::Fault("no entry"))?;
    let mut writer = builder.open(start);
    let block = writer
        .parameters()
        .get(0)
        .ok_or(NotLowered::Fault("an entry of a thread with no block"))?;
    let code_at = writer.offset(block, CODE_AT);
    let code = writer.load(code_at, MachineType::Code, 8);
    let address = writer.offset(block, state_at);
    // A held state is read in its place, which nothing writes until `run`
    // ends; a held result is given in a slot, since C's `sret` is no
    // argument's place, and copied over the state.
    let (mut writer, given) = if laids.held(state_laid).is_some() {
        (writer, vec![address])
    } else {
        let paused = writer.pause();
        let place = Place {
            address,
            align: state_align,
            volatile: false,
        };
        let (paused, given) = memory::load(&mut builder, paused, (laids, state_laid), place)?;
        (builder.resume(paused), given)
    };
    let result_block = laids.block(Some(result_laid))?;
    let (given, slot) = held::with_result(&mut writer, given, result_block, None);
    let made = writer.call_code(code, run, &given);
    let results: Vec<Id<Value>> = match slot {
        Some(slot) => vec![slot],
        None => made.iter().collect(),
    };
    let address = writer.offset(block, result_at);
    let paused = writer.pause();
    let place = Place {
        address,
        align: result_align,
        volatile: false,
    };
    let paused = memory::store(
        &mut builder,
        paused,
        laids,
        (result_laid, &mut [].iter()),
        place,
        &results,
    )?;
    let mut writer = builder.resume(paused);
    let null = writer.constant(MachineType::Address, 0);
    writer.give(&[null]);
    let body = builder.finish()?;
    define(program, entry, body).map_err(NotLowered::Refused)
}

/// A call of `spawn` or `join`, given the leaves of its operands: of
/// `spawn` the state's then `run`'s code address, of `join` the handle.
/// What it gives: `.Ok` of the handle or `.Error` of the state back, in
/// the record of `spawn`'s result; the result of `join`.
pub(super) fn call(
    builder: &mut FunctionBuilder<'_>,
    paused: Paused,
    laids: &mut Laids,
    thread: &Thread,
    given: &[Id<Value>],
) -> Result<(Paused, Given), NotLowered> {
    let short = NotLowered::Fault("a call of a thread short of an operand");
    match thread {
        Thread::Spawn {
            state,
            result,
            entry,
            symbols,
        } => {
            let (&code, state_leaves) = given.split_last().ok_or(short)?;
            let (state_at, state_align, state_size) = placed(state)?;
            let (result_at, _, result_size) = placed(result)?;
            let size = (state_at + state_size).max(result_at + result_size);
            let state_laid = laids.of_c(state)?;
            let mut writer = builder.resume(paused);
            let word = MachineType::Integer(Width::Bits64);
            let bytes = writer.constant(word, size);
            let block = writer
                .call_symbol(symbols.malloc, &[bytes])
                .get(0)
                .ok_or(NotLowered::Fault("a malloc of no result"))?;
            let null = writer.constant(MachineType::Address, 0);
            let made = writer.compare(Comparison::NotEqual, block, null);
            let create = writer.reserve(&[]);
            let merge = writer.reserve(&[MachineType::Address]);
            let joined = merge.block();
            writer.branch(made, (create.block(), &[]), (joined, &[null]));
            let mut writer = builder.open(create);
            let code_at = writer.offset(block, CODE_AT);
            writer.store(code_at, code, 8);
            let address = writer.offset(block, state_at);
            let paused = writer.pause();
            let place = Place {
                address,
                align: state_align,
                volatile: false,
            };
            let paused = memory::store(
                builder,
                paused,
                laids,
                (state_laid, &mut [].iter()),
                place,
                state_leaves,
            )?;
            let mut writer = builder.resume(paused);
            let started = writer.function_address(*entry);
            let status = writer
                .call_symbol(symbols.create, &[block, null, started, block])
                .get(0)
                .ok_or(NotLowered::Fault("a pthread_create of no result"))?;
            let zero = writer.constant(MachineType::Integer(Width::Bits32), 0);
            let created = writer.compare(Comparison::Equal, status, zero);
            // `free` of the null address does nothing, so the block is
            // freed where no thread was made, with no branch.
            let freed = writer.choose(created, null, block);
            let _ = writer.call_symbol(symbols.free, &[freed]);
            let handle = writer.choose(created, block, null);
            writer.jump(joined, &[handle]);
            let mut writer = builder.open(merge);
            let handle = writer
                .parameters()
                .get(0)
                .ok_or(NotLowered::Fault("a merge of no handle"))?;
            let held = writer.compare(Comparison::NotEqual, handle, null);
            let made = Given::Chosen {
                condition: held,
                chosen: Built {
                    constructor: 0,
                    leaves: vec![handle],
                },
                other: Built {
                    constructor: 1,
                    leaves: state_leaves.to_vec(),
                },
            };
            Ok((writer.pause(), Given::Fields(vec![made])))
        }
        Thread::Join { result, symbols } => {
            let &[handle] = given else {
                return Err(short);
            };
            let (result_at, result_align, _) = placed(result)?;
            let result_laid = laids.of_c(result)?;
            let mut writer = builder.resume(paused);
            let thread = writer.load(handle, MachineType::Integer(Width::Bits64), 8);
            let null = writer.constant(MachineType::Address, 0);
            let _ = writer.call_symbol(symbols.join, &[thread, null]);
            let address = writer.offset(handle, result_at);
            let paused = writer.pause();
            let place = Place {
                address,
                align: result_align,
                volatile: false,
            };
            let (paused, leaves) = memory::load(builder, paused, (laids, result_laid), place)?;
            let mut writer = builder.resume(paused);
            let _ = writer.call_symbol(symbols.free, &[handle]);
            Ok((writer.pause(), Given::Leaves(leaves)))
        }
    }
}
