//! The lowering: the erased copies of a build (`luminus_copies`) into a
//! program of the code form, `main` as the C entry
//! (`scratchpad/backend/code_form.md`, 1 and 6). It reads the copies, the
//! layouts the rules wrote and the table of how each declared function
//! they call runs, and decides nothing of what runs.
//!
//! Every copy `main` reaches is one function of the program, its
//! parameters the leaves of its binders in the program and its results
//! the leaves of its result (`laid.rs`); `body.rs` lowers each body.
//! "`main` is the C `main` of the program: it receives nothing and
//! returns 0" (`language/compilation.md`, Instances).
//!
//! **A cycle of calls** is a strongly connected part of the calls between
//! the copies, of more than one copy or of a copy that calls itself: the
//! cycle of forward declarations of the text. Its functions take the
//! convention of a cycle, so "a call in tail position to the enclosing
//! definition, or to one of its cycle of forward declarations, is a
//! jump" (`language/compilation.md`, Control): the builder writes a call
//! whose results are given back as they are as a tail call, in constant
//! stack. Every other copy is internal.
//!
//! A copy used as a value has an entry C calls, at the C type of the
//! prototype the copies keep for it, which calls its function: "Every
//! function used as a value follows the C convention of the target"
//! (`language/compilation.md`, Values). A function value is that entry's
//! code address, and a call of one a C call through it (`calls.rs`).
//!
//! A call of a declared function is its row of the backend's table or a
//! call of its C symbol (`runs.rs`), given the leaves of its arguments in the
//! program in order, each of the shape of the C parameter it fills. A row
//! that is an instruction (`rows.rs`) is given its operands, the last
//! arguments in the program, one for each parameter of its prototype:
//! its keys, the sign and the width, lead every declaration of its row
//! and are read from the prototype, which carries them.
//!
//! **What is not lowered yet is refused by its form**, never skipped: one
//! function, `Form::said` (`not_lowered.rs`), says what each form is, the section of the text
//! of its rule, and the row of `scratchpad/plan.md` that lowers it. A
//! fault of the copies, which the walk of copies should not have
//! written, is refused apart, as a fault.
//!
//! Time: O(the nodes of the copies `main` reaches, the bytes of its texts
//! and the declared functions), and the calls between the copies for
//! their cycles. Space: the program written, and for one body at a time
//! what `body.rs` holds.

use crate::code::declarations::Function;
use crate::code::{
    Convention, Cycle, Declared, FunctionBuilder, FunctionFacts, HeldParameter, MachineType,
    Passed, Program, ScalarFacts, Width, define,
};
use luminus_copies::{Callee, Copies, Copy, Implementation, Node, Slot};
use luminus_structures::{Id, Map, Set, strongly_connected};

mod arms;
mod body;
mod built;
mod calls;
mod constructions;
mod facts;
mod held;
mod image;
mod instruction_entry;
mod laid;
mod memory;
mod not_lowered;
mod rows;
mod runs;
mod scopes;
mod threads;
mod work;

use not_lowered::waits;
pub use not_lowered::{Form, NotLowered};
use runs::declare_symbols;

/// The program of a build: `main`'s copy as the C entry `main`, and a
/// function for each copy it reaches, given how each declared function
/// the copies call runs, and the C symbol of each declared value, each
/// by its id; and an entry C calls by its name for each symbol of the
/// root module, by its place among the copies' symbols.
///
/// # Errors
///
/// The first form not lowered yet, a fault of the copies, or what the
/// verifier refuses.
pub fn lower(
    copies: &Copies,
    main: Id<Copy>,
    implementations: &[Option<Implementation>],
    data_symbols: &[Option<Vec<u8>>],
    symbol_names: &[Option<String>],
) -> Result<Program, NotLowered> {
    if copies.copy(main).parameters() > 0 {
        return Err(NotLowered::Fault(
            "a `main` with a binder or a result in the program, which LUS6005 refuses",
        ));
    }
    let mut program = Program::new();
    let mut laids = laid::Laids::default();
    let runs = declare_symbols(copies, implementations, (&mut program, &mut laids))?;
    let Reached {
        order: reached,
        calls,
        data: reached_data,
        valued,
        lifted,
        instructions,
    } = reached(copies, main, implementations)?;
    let conventions = conventions(&calls);
    let int = MachineType::Integer(Width::Bits32);
    let entry = program.declare(Declared {
        name: "main".to_owned(),
        parameters: Vec::new(),
        results: vec![int],
        convention: Convention::Symbol,
        facts: FunctionFacts::default(),
        c_type: None,
    });
    let mut functions: Map<Id<Copy>, Id<Function>> = Map::default();
    for (&copy, &convention) in reached.iter().zip(&conventions).skip(1) {
        let Signed {
            parameters,
            results,
            held,
        } = signature(copies, &mut laids, copy, convention)?;
        let function = program.declare_held(
            Declared {
                name: format!("copy.{}", copy.index()),
                parameters: parameters
                    .into_iter()
                    .map(|machine_type| (machine_type, ScalarFacts::default()))
                    .collect(),
                results,
                convention,
                facts: FunctionFacts::default(),
                c_type: None,
            },
            held,
        );
        functions.insert(copy, function);
    }
    let mut entries: Map<Id<Copy>, Id<Function>> = Map::default();
    for &copy in &valued {
        let function = *functions
            .get(&copy)
            .ok_or(NotLowered::Fault("a copy used as a value with no function"))?;
        let name = format!("entry.{}", copy.index());
        let entry = declare_entry(
            &mut program,
            copies,
            &mut laids,
            (copy, function),
            (name, Convention::C),
        )?;
        entries.insert(copy, entry);
    }
    // Each symbol of the root module, an entry C calls by its name
    // (`language/compilation.md`, Symbols).
    let mut symbols = Vec::with_capacity(copies.symbols().len());
    for (index, symbol) in copies.symbols().iter().enumerate() {
        let name = symbol_names
            .get(index)
            .cloned()
            .flatten()
            .ok_or(NotLowered::Fault(
                "a symbol of the root module with no name",
            ))?;
        let function = *functions
            .get(&symbol.copy)
            .ok_or(NotLowered::Fault("a symbol with no function"))?;
        let entry = declare_entry(
            &mut program,
            copies,
            &mut laids,
            (symbol.copy, function),
            (name, Convention::Symbol),
        )?;
        symbols.push((symbol.copy, entry));
    }
    // A function written in a body and used as a value is a top-level
    // function (`language/compilation.md`, Values), an entry of the C type
    // of its prototype that reads the frame it is written in.
    let mut functions_written: Map<Id<Node>, Id<Function>> = Map::default();
    for &(copy, node) in &lifted {
        let Node::Function {
            parameters,
            prototype: Some(prototype),
            ..
        } = copies.read(node)
        else {
            continue;
        };
        let bound = bound_slots(copies, parameters)?;
        let mut leaves = Vec::new();
        // A held result is given back in a block C passes first.
        let mut held = Vec::new();
        if copies.prototype(prototype).result().is_some() {
            let layout = copies.prototype_layouts(prototype).result;
            let laid = calls::crossing((copies, &mut laids), layout)?;
            if let Some(block) = laids.held(laid) {
                held.push(held_parameter(0, Passed::Result, block)?);
                leaves.push(MachineType::Address);
            }
        }
        let frame = copies.frame(copy);
        for slot in &bound {
            if let Some(layout) = frame.get(slot.0 as usize).copied().flatten() {
                let laid = laids.of_layout(copies.layouts(), layout)?;
                leaves.extend_from_slice(&laids.get(laid).leaves);
            }
        }
        let c_type = program.c_type(copies.prototype(prototype).clone());
        let signature = program.c_signature(c_type).ok_or(NotLowered::Fault(
            "a prototype of a C type of no layout of the machine",
        ))?;
        if signature.parameters() != leaves {
            return Err(NotLowered::Fault(
                "a function written in a body whose prototype has other leaves than its binders",
            ));
        }
        let results = signature.results().to_vec();
        let function = program.declare_held(
            Declared {
                name: format!("function.{}", node.index()),
                parameters: leaves
                    .into_iter()
                    .map(|machine_type| (machine_type, ScalarFacts::default()))
                    .collect(),
                results,
                convention: Convention::C,
                facts: FunctionFacts::default(),
                c_type: Some(c_type),
            },
            held,
        );
        functions_written.insert(node, function);
    }
    // An instruction used as a value is the function that holds it
    // (`language/compilation.md`, Declared functions).
    let mut instruction_entries = Map::default();
    for &declared in &instructions {
        let Some(runs) = runs.get(declared.index()) else {
            continue;
        };
        let name = format!("instruction.{}", declared.index());
        let entry =
            instruction_entry::entry((&mut program, copies, &mut laids), declared, runs, name)?;
        instruction_entries.insert(declared, entry);
    }
    let mut cells = Map::default();
    for &data in &reached_data {
        let cell = copies.data(data);
        let Some(layout) = cell.layout else {
            return Err(waits(Form::DataNotLaid));
        };
        let (_, align) = copies.layouts().size_and_align(layout);
        let object = match cell.value {
            Some(value) => {
                let bytes = image::image(copies, &mut laids, layout, value)?;
                program.cell(&bytes, align)
            }
            None => {
                let symbol = data_symbols
                    .get(data.index())
                    .and_then(Option::as_deref)
                    .ok_or(NotLowered::Fault("a declared value with no C symbol"))?;
                program.linked(symbol, align)
            }
        };
        cells.insert(data, object);
    }
    let around = work::Around {
        copies,
        runs: &runs,
        functions: &functions,
        entries: &entries,
        functions_written: &functions_written,
        instruction_entries: &instruction_entries,
        cells: &cells,
    };
    // Callees before their callers, so a call matched where it returns
    // finds its callee written (`code/builder/in_place.rs`); `main` last.
    let callees_first = strongly_connected(&calls);
    for &copy in callees_first
        .iter()
        .flatten()
        .filter(|&&place| place != 0)
        .map(|&place| &reached[place])
    {
        let function = *functions
            .get(&copy)
            .ok_or(NotLowered::Fault("a copy reached with no function"))?;
        let result = copies
            .copy(copy)
            .result()
            .map(|layout| laids.of_layout(copies.layouts(), layout))
            .transpose()?;
        let (builder, start) =
            FunctionBuilder::new(&mut program, function).ok_or(NotLowered::Fault("no function"))?;
        let bound: Vec<Slot> = (0..copies.copy(copy).parameters()).map(Slot).collect();
        let body = copies
            .copy(copy)
            .body()
            .ok_or(NotLowered::Fault("a copy with no body"))?;
        let in_place = held::in_place(copies, &mut laids, copy)?;
        let walk = body::Walk::new(
            &around,
            &mut laids,
            (copy, &bound, &in_place),
            builder,
            start,
        )?;
        let body::Ran { builder, open, .. } = walk.run(body, result, true)?;
        if open.is_some() {
            return Err(NotLowered::Fault(
                "a path of a function that gives nothing back",
            ));
        }
        let body = builder.finish()?;
        define(&mut program, function, body).map_err(NotLowered::Refused)?;
    }
    {
        let (builder, start) =
            FunctionBuilder::new(&mut program, entry).ok_or(NotLowered::Fault("no entry"))?;
        let body = copies
            .copy(main)
            .body()
            .ok_or(NotLowered::Fault("a copy with no body"))?;
        let walk = body::Walk::new(&around, &mut laids, (main, &[], &[]), builder, start)?;
        let body::Ran {
            mut builder,
            open,
            last,
        } = walk.run(body, None, false)?;
        if let Some(paused) = open {
            if last.is_some_and(|leaves| !leaves.is_empty()) {
                return Err(NotLowered::Fault(
                    "a `main` with a binder or a result in the program, which LUS6005 refuses",
                ));
            }
            let mut writer = builder.resume(paused);
            let status = writer.constant(int, 0);
            writer.give(&[status]);
        }
        let body = builder.finish()?;
        define(&mut program, entry, body).map_err(NotLowered::Refused)?;
    }
    for &(copy, node) in &lifted {
        let (
            Some(&function),
            Node::Function {
                parameters,
                body,
                prototype: Some(prototype),
            },
        ) = (functions_written.get(&node), copies.read(node))
        else {
            continue;
        };
        let bound = bound_slots(copies, parameters)?;
        let layout = copies.prototype_layouts(prototype).result;
        let result = copies
            .prototype(prototype)
            .result()
            .map(|_| calls::crossing((copies, &mut laids), layout))
            .transpose()?;
        let (builder, start) =
            FunctionBuilder::new(&mut program, function).ok_or(NotLowered::Fault("no function"))?;
        let walk = body::Walk::new(&around, &mut laids, (copy, &bound, &[]), builder, start)?;
        let body::Ran { builder, open, .. } = walk.run(body, result, true)?;
        if open.is_some() {
            return Err(NotLowered::Fault(
                "a path of a function that gives nothing back",
            ));
        }
        let body = builder.finish()?;
        define(&mut program, function, body).map_err(NotLowered::Refused)?;
    }
    for (copy, entry) in entries
        .iter()
        .map(|(&copy, &entry)| (copy, entry))
        .chain(symbols)
    {
        let function = *functions
            .get(&copy)
            .ok_or(NotLowered::Fault("a copy used as a value with no function"))?;
        define_entry(&mut program, copies, &mut laids, (copy, entry, function))?;
    }
    Ok(program)
}

/// The body of an entry C calls: its copy's function called with its
/// parameters, each binder given back in place first copied into its
/// place in the block of the result, C's `sret` (`held::in_place`).
fn define_entry(
    program: &mut Program,
    copies: &Copies,
    laids: &mut laid::Laids,
    (copy, entry, function): (Id<Copy>, Id<Function>, Id<Function>),
) -> Result<(), NotLowered> {
    let in_place = held::in_place(copies, laids, copy)?;
    let mut binders = Vec::new();
    for slot in 0..copies.copy(copy).parameters() {
        let laid = match copies.frame(copy).get(slot as usize).copied().flatten() {
            Some(layout) => Some(laids.of_layout(copies.layouts(), layout)?),
            None => None,
        };
        binders.push((Slot(slot), laid));
    }
    let (mut builder, start) =
        FunctionBuilder::new(program, entry).ok_or(NotLowered::Fault("no entry"))?;
    // The block of a held result is the first parameter, and the binders
    // follow it, each its leaves.
    let first = usize::from(
        builder
            .held()
            .iter()
            .any(|held| held.passed == Passed::Result),
    );
    let mut writer = builder.open(start);
    let parameters: Vec<_> = writer.parameters().iter().collect();
    let mut given = parameters.get(..first).unwrap_or_default().to_vec();
    let block = given.first().copied();
    let mut at = first;
    for (slot, laid) in binders {
        let count = laid.map_or(0, |laid| laids.get(laid).leaves.len());
        let leaves = parameters
            .get(at..at + count)
            .ok_or(NotLowered::Fault("a binder past the entry"))?;
        at += count;
        match (
            in_place.iter().find(|(given, _)| *given == slot),
            block,
            laid,
        ) {
            (Some(&(_, offset)), Some(block), Some(laid)) => {
                let place = writer.offset(block, offset);
                held::put_in(&mut writer, laids, laid, leaves, place)?;
            }
            _ => given.extend_from_slice(leaves),
        }
    }
    let results: Vec<_> = writer.call(function, &given).iter().collect();
    writer.give(&results);
    let body = builder.finish()?;
    define(program, entry, body).map_err(NotLowered::Refused)
}

/// The entry C calls of a copy, by its address or by its name, at the C
/// type of its prototype, whose leaves are the copy's: "An entry calls its
/// internal function and LLVM inlines it" (`code_form.md`, 1).
fn declare_entry(
    program: &mut Program,
    copies: &Copies,
    laids: &mut laid::Laids,
    (copy, function): (Id<Copy>, Id<Function>),
    (name, convention): (String, Convention),
) -> Result<Id<Function>, NotLowered> {
    let prototype = copies.copy(copy).prototype().ok_or(NotLowered::Fault(
        "a copy used as a value whose prototype the copies do not keep",
    ))?;
    let c_type = program.c_type(copies.prototype(prototype).clone());
    // A held value crosses as its address, and a held result in the
    // block C passes first, as the copy's function takes them.
    let Signed {
        parameters,
        results,
        held,
    } = signature(copies, laids, copy, convention)?;
    let leaves = program.c_signature(c_type).ok_or(NotLowered::Fault(
        "a prototype of a C type of no layout of the machine",
    ))?;
    if leaves.parameters() != parameters || leaves.results() != results {
        return Err(NotLowered::Fault(
            "a copy used as a value whose prototype has other leaves than its binders",
        ));
    }
    let facts = program
        .function(function)
        .map(|declared| declared.parameter_facts().to_vec())
        .unwrap_or_default();
    Ok(program.declare_held(
        Declared {
            name,
            parameters: parameters.into_iter().zip(facts).collect(),
            results,
            convention,
            facts: FunctionFacts::default(),
            c_type: Some(c_type),
        },
        held,
    ))
}

/// The copies `main` and the symbols of the root module reach, `main`
/// first, then each symbol's, each once in the order met,
/// the calls of each, by their places in that order, the static cells
/// they read, each once, the copies used as values, each once, the
/// functions written in their bodies that stand as values, and the
/// declared functions of a row used as values, each once.
struct Reached {
    order: Vec<Id<Copy>>,
    calls: Vec<Vec<usize>>,
    data: Vec<Id<luminus_copies::Data>>,
    valued: Vec<Id<Copy>>,
    /// The functions written in a body that stand as values, each with
    /// the copy whose frame it reads.
    lifted: Vec<(Id<Copy>, Id<Node>)>,
    instructions: Vec<Id<luminus_copies::Declared>>,
}

fn reached(
    copies: &Copies,
    main: Id<Copy>,
    implementations: &[Option<Implementation>],
) -> Result<Reached, NotLowered> {
    let mut order = vec![main];
    let mut place: Map<Id<Copy>, usize> = Map::default();
    place.insert(main, 0);
    for symbol in copies.symbols() {
        place.entry(symbol.copy).or_insert_with(|| {
            order.push(symbol.copy);
            order.len() - 1
        });
    }
    let mut calls: Vec<Vec<usize>> = Vec::new();
    let mut data = Vec::new();
    let mut data_met: Set<Id<luminus_copies::Data>> = Set::default();
    let mut valued = Vec::new();
    let mut joins: Set<Id<Node>> = Set::default();
    let mut lifted = Vec::new();
    let mut valued_met: Set<Id<Copy>> = Set::default();
    let mut instructions = Vec::new();
    let mut instructions_met: Set<Id<luminus_copies::Declared>> = Set::default();
    let mut next = 0;
    while let Some(&copy) = order.get(next) {
        let body = copies
            .copy(copy)
            .body()
            .ok_or(NotLowered::Fault("a copy reached with no body"))?;
        let mut called = Vec::new();
        let mut nodes = vec![body];
        while let Some(node) = nodes.pop() {
            let read = copies.read(node);
            if let Node::Call {
                callee: Callee::Copy(callee),
                ..
            } = read
            {
                let found = *place.entry(callee).or_insert_with(|| {
                    order.push(callee);
                    order.len() - 1
                });
                called.push(found);
            }
            if let Node::Join { function } = read {
                joins.insert(function);
            }
            if let Node::Function {
                prototype: Some(_), ..
            } = read
                && !joins.contains(&node)
            {
                lifted.push((copy, node));
            }
            if let Node::Code(Callee::Copy(callee)) = read {
                place.entry(callee).or_insert_with(|| {
                    order.push(callee);
                    order.len() - 1
                });
                if valued_met.insert(callee) {
                    valued.push(callee);
                }
            }
            if let Node::Code(Callee::Declared(declared)) = read
                && let Some(Implementation::Row(_)) =
                    implementations.get(declared.index()).cloned().flatten()
                && instructions_met.insert(declared)
            {
                instructions.push(declared);
            }
            if let Node::Data(cell) = read
                && data_met.insert(cell)
            {
                data.push(cell);
            }
            // A C call passes the binders of its prototype, and nothing
            // of a key, which is erased at the call (`values.md`, Keys).
            if let Node::Call {
                callee: Callee::Declared(declared),
                arguments,
            } = read
                && let Some(Implementation::Symbol(_)) =
                    implementations.get(declared.index()).cloned().flatten()
            {
                let arguments = copies.items(arguments);
                let crossing = copies.declared(declared).crossing.as_ref();
                nodes.extend(
                    crossing
                        .iter()
                        .flat_map(|crossing| &crossing.binders)
                        .filter_map(|&binder| arguments.get(binder as usize)),
                );
                continue;
            }
            parts(copies, read, &mut nodes);
        }
        calls.push(called);
        next += 1;
    }
    Ok(Reached {
        order,
        calls,
        data,
        valued,
        lifted,
        instructions,
    })
}

/// Pushes the nodes a node holds.
fn parts(copies: &Copies, node: Node, nodes: &mut Vec<Id<Node>>) {
    let mut list = |list| nodes.extend_from_slice(copies.items(list));
    match node {
        Node::Items(items) | Node::Tuple(items) => list(items),
        Node::Constructed { fields, .. } => list(fields),
        Node::Call { arguments, .. } => list(arguments),
        Node::Sequence { statements, result } => {
            list(statements);
            nodes.push(result);
        }
        Node::Match { scrutinee, arms } => {
            list(arms);
            nodes.push(scrutinee);
        }
        Node::Arm { body, .. } => nodes.push(body),
        Node::Take {
            scrutinee, others, ..
        } => {
            list(others);
            nodes.push(scrutinee);
        }
        Node::CallValue {
            function,
            arguments,
            ..
        } => {
            list(arguments);
            nodes.push(function);
        }
        Node::Function { body, .. } => nodes.push(body),
        Node::Jump { arguments, .. }
        | Node::Assume {
            values: arguments, ..
        } => list(arguments),
        Node::Label { entry, .. } => nodes.push(entry),
        Node::Repeated { item: value, .. }
        | Node::Field { value, .. }
        | Node::Bind { value, .. }
        | Node::Join { function: value } => nodes.push(value),
        Node::FieldAddress { address, .. } => nodes.push(address),
        Node::Unwritten
        | Node::Erased
        | Node::Local(_)
        | Node::Number { .. }
        | Node::Code(_)
        | Node::Data(_) => {}
    }
}

/// The convention of each copy reached: of its cycle where it is in one.
fn conventions(calls: &[Vec<usize>]) -> Vec<Convention> {
    let mut conventions = vec![Convention::Internal; calls.len()];
    for (number, part) in strongly_connected(calls).iter().enumerate() {
        let cyclic = match part[..] {
            [one] => calls[one].contains(&one),
            _ => true,
        };
        if cyclic {
            let cycle = Cycle(u32::try_from(number).unwrap_or(u32::MAX));
            for &copy in part {
                conventions[copy] = Convention::Cycle(cycle);
            }
        }
    }
    conventions
}

/// The slots a function written in a body binds, of its binders in the
/// program, in order.
fn bound_slots(copies: &Copies, parameters: luminus_copies::List) -> Result<Vec<Slot>, NotLowered> {
    let mut bound = Vec::new();
    for &parameter in copies.items(parameters) {
        let read = copies.read(parameter);
        if let Node::Local(slot) = read {
            bound.push(slot);
        } else if read != Node::Erased {
            return Err(NotLowered::Fault("a binder that is no slot"));
        }
    }
    Ok(bound)
}

/// The leaves of a copy's binders in the program, and of its result,
/// and the parameters passed as blocks (`code_form.md`, Held values): a
/// held result is given back in a block the caller passes first, a held
/// binder of a function of a cycle is copied into its arguments, and any
/// other is passed by its address.
fn signature(
    copies: &Copies,
    laids: &mut laid::Laids,
    copy: Id<Copy>,
    convention: Convention,
) -> Result<Signed, NotLowered> {
    let frame = copies.frame(copy);
    let mut parameters = Vec::new();
    let mut held = Vec::new();
    let mut results = Vec::new();
    if let Some(layout) = copies.copy(copy).result() {
        let laid = laids.of_layout(copies.layouts(), layout)?;
        match laids.held(laid) {
            Some(block) => {
                held.push(held_parameter(0, Passed::Result, block)?);
                parameters.push(MachineType::Address);
            }
            None => results.clone_from(&laids.get(laid).leaves),
        }
    }
    // A binder given back in place is no parameter of the copy's own
    // function, which reads it in the result's block; an entry C calls
    // takes it as C passes it.
    let in_place = match convention {
        Convention::Internal | Convention::Cycle(_) => held::in_place(copies, laids, copy)?,
        Convention::Symbol | Convention::C => Vec::new(),
    };
    for slot in 0..copies.copy(copy).parameters() as usize {
        if in_place.iter().any(|&(given, _)| given.0 as usize == slot) {
            continue;
        }
        if let Some(layout) = frame.get(slot).copied().flatten() {
            let laid = laids.of_layout(copies.layouts(), layout)?;
            if let Some(block) = laids.held(laid) {
                let passed = match convention {
                    Convention::Cycle(_) => Passed::Copied,
                    Convention::Internal | Convention::Symbol | Convention::C => Passed::Shared,
                };
                held.push(held_parameter(parameters.len(), passed, block)?);
            }
            parameters.extend_from_slice(&laids.get(laid).leaves);
        }
    }
    Ok(Signed {
        parameters,
        results,
        held,
    })
}

/// The leaves of a copy's binders and of its result, and its parameters
/// passed as blocks.
struct Signed {
    parameters: Vec<MachineType>,
    results: Vec<MachineType>,
    held: Vec<HeldParameter>,
}

fn held_parameter(
    parameter: usize,
    passed: Passed,
    block: &laid::Held,
) -> Result<HeldParameter, NotLowered> {
    Ok(HeldParameter {
        parameter,
        passed,
        bytes: block.size,
        align: u32::try_from(block.align)
            .map_err(|_| NotLowered::Fault("an alignment past 2^32"))?,
    })
}
