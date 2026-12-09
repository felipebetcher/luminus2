//! The verifier of a function of the code form
//! (`scratchpad/backend/code_form.md`, 4). A program holds a body only
//! once it says yes (`define`); a refusal is a fault of the compiler,
//! which names the check.
//!
//! 1. **Dominators.** Each block names a dominator, of smaller index, so
//!    the claims are a tree rooted at the entry; and for each edge
//!    `u -> v`, the claim of `v` is an ancestor of `u` or `u`. Then every
//!    claimed ancestor of a block dominates it. Proof: let a path from the
//!    entry reach `v` avoiding its claimed ancestor `a`, and `x_j` begin
//!    the path's last run of descendants of `a`. `x_j` is not `a`, so its
//!    claimed parent descends from `a` or is `a`, and the edge
//!    `x_(j-1) -> x_j` makes `x_(j-1)` a descendant too, against the
//!    choice of `j`. So the lowering hands in a certificate and no
//!    dominator tree is computed; Georgiadis and Tarjan certify the whole
//!    tree this way (recalled), and only this sound half is needed.
//! 2. **Reached.** Every block is reached from the entry, and no edge goes
//!    to the entry.
//! 3. **Uses.** Each value used is defined in a claimed ancestor of the
//!    block that uses it, or earlier in the same block.
//! 4. **Types.** Operands and results of each operation, an operation of
//!    integers given integers of one width, arguments against
//!    parameters, returns against the results, a branch's two blocks different; a
//!    condition is never a parameter or a result. An atomic access is to
//!    an address, of an integer, at an order its instruction admits
//!    (`atomic.lus`, `LoadOrder`, `StoreOrder`, `FailureOrder`): a read
//!    that writes nothing is at no order that releases but `.Sequential`,
//!    a store at none that acquires but `.Sequential`, and a fence is not
//!    `.Relaxed`.
//! 5. **Tail calls.** A tail call is to a function of the same cycle, with
//!    the same results.
//! 6. **Facts.** A range inside the width of its scalar, and `defined`
//!    never of a byte.
//! 7. **Exists.** Each function, symbol, object of data, block and value
//!    named is of the program and of the function.
//!
//! Time: O(blocks + edges + instructions + operands). Space: a few numbers a block (its children in
//! the claimed tree, the interval of its subtree, whether it is reached)
//! and one place a value.

use crate::code::declarations::{Convention, Function, Passed, Signature};
use crate::code::function::{
    Binary, Block, Body, Comparison, End, NoWrap, Operands, Operation, Order, Target, Unary, Value,
    Values, Wide,
};
use crate::code::program::Program;
use crate::code::types::{MachineType, Width};
use luminus_structures::Id;
use luminus_structures::Set;
use std::fmt;

/// Which check of the verifier refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Check {
    Dominators,
    Reached,
    Uses,
    Types,
    TailCalls,
    Facts,
    Exists,
}

/// What the verifier refused: the check, the function, the block where it
/// was found, and why.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Refusal {
    pub check: Check,
    function: Id<Function>,
    block: Option<Id<Block>>,
    reason: &'static str,
}

impl fmt::Display for Refusal {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            out,
            "the check {:?} refuses function {}",
            self.check,
            self.function.index()
        )?;
        if let Some(block) = self.block {
            write!(out, " at b{}", block.index())?;
        }
        write!(out, ": {}", self.reason)
    }
}

/// Gives a declared function its body, once the verifier says yes: so
/// every body a program holds is verified.
///
/// # Errors
///
/// What the verifier refuses, which is a fault of the lowering.
///
/// # Panics
///
/// Where the function has a body already.
pub fn define(program: &mut Program, function: Id<Function>, body: Body) -> Result<(), Refusal> {
    verified(program, function, &body)?;
    program.set_body(function, body);
    Ok(())
}

/// Where a value is defined: its block, and its place there, 0 for a
/// parameter and `k + 1` for the results of the `k`-th instruction.
type Place = Option<(usize, usize)>;

struct Verifier<'a> {
    program: &'a Program,
    function: Id<Function>,
    body: &'a Body,
    /// The preorder interval of each block's subtree in the claimed tree.
    enter: Vec<usize>,
    exit: Vec<usize>,
    places: Vec<Place>,
    block: Option<usize>,
}

/// Says yes to the body of `function`, or what it refuses first.
fn verified(program: &Program, function: Id<Function>, body: &Body) -> Result<(), Refusal> {
    let mut verifier = Verifier {
        program,
        function,
        body,
        enter: Vec::new(),
        exit: Vec::new(),
        places: vec![None; body.value_count()],
        block: None,
    };
    let declared = program
        .function(function)
        .ok_or_else(|| verifier.refuse(Check::Exists, "a function not of the program"))?;
    let signature = program
        .signature_of(declared.signature())
        .ok_or_else(|| verifier.refuse(Check::Exists, "a signature not of the program"))?;
    verifier.signature(declared, signature)?;
    verifier.tree()?;
    verifier.edges()?;
    verifier.places();
    for block in 0..body.block_count() {
        verifier.block = Some(block);
        verifier.block_body(block, declared.convention(), signature)?;
    }
    Ok(())
}

impl Verifier<'_> {
    fn refuse(&self, check: Check, reason: &'static str) -> Refusal {
        Refusal {
            check,
            function: self.function,
            block: self.block.map(Id::from_index),
            reason,
        }
    }

    fn check(&self, holds: bool, check: Check, reason: &'static str) -> Result<(), Refusal> {
        if holds {
            Ok(())
        } else {
            Err(self.refuse(check, reason))
        }
    }

    /// The function's own types and the facts of its parameters.
    fn signature(&self, declared: &Function, signature: &Signature) -> Result<(), Refusal> {
        let condition = |types: &[MachineType]| types.contains(&MachineType::Condition);
        self.check(
            !condition(signature.parameters()) && !condition(signature.results()),
            Check::Types,
            "a condition is a parameter or a result",
        )?;
        let entry = self.body.block(self.body.entry()).parameters();
        let entry_types = entry.iter().map(|value| self.body.machine_type(value));
        self.check(
            entry_types.eq(signature.parameters().iter().copied()),
            Check::Types,
            "the entry's parameters are not the signature's",
        )?;
        let mut after = 0;
        for held in declared.held() {
            self.check(
                held.parameter >= after
                    && signature.parameters().get(held.parameter) == Some(&MachineType::Address),
                Check::Types,
                "a block passed at no address parameter, or out of order",
            )?;
            after = held.parameter + 1;
            self.alignment(held.align)?;
            let placed = match held.passed {
                Passed::Result => held.parameter == 0 && signature.results().is_empty(),
                Passed::Copied => matches!(declared.convention(), Convention::Cycle(_)),
                Passed::Shared => true,
            };
            self.check(
                placed,
                Check::Types,
                "a result's block past the first parameter or beside a result, or a block copied outside a cycle",
            )?;
        }
        for (facts, &machine_type) in declared
            .parameter_facts()
            .iter()
            .zip(signature.parameters())
        {
            self.check(
                !(facts.defined && machine_type == MachineType::Byte),
                Check::Facts,
                "a byte said defined",
            )?;
            if let Some(range) = facts.range {
                let highest = match machine_type {
                    MachineType::Integer(width) => width.highest(),
                    MachineType::Address => u64::MAX,
                    MachineType::Float(_)
                    | MachineType::Vector { .. }
                    | MachineType::Byte
                    | MachineType::Code
                    | MachineType::Condition => 0,
                };
                let inside = highest != 0 && range.low <= highest && range.high <= highest;
                self.check(
                    inside,
                    Check::Facts,
                    "a range outside the width of its scalar",
                )?;
            }
        }
        Ok(())
    }

    /// Check 1, the claims as a tree, and the interval of each subtree.
    fn tree(&mut self) -> Result<(), Refusal> {
        let count = self.body.block_count();
        let mut children = vec![Vec::new(); count];
        for block in 1..count {
            let claimed = self.body.block(Id::from_index(block)).dominator();
            let parent = claimed.map(Id::index).filter(|&parent| parent < block);
            let Some(parent) = parent else {
                self.block = Some(block);
                return Err(self.refuse(Check::Dominators, "a claim not of an earlier block"));
            };
            children[parent].push(block);
        }
        self.check(
            self.body.block(self.body.entry()).dominator().is_none(),
            Check::Dominators,
            "the entry claims a dominator",
        )?;
        self.enter = vec![0; count];
        self.exit = vec![0; count];
        let mut next = 0;
        let mut walk = vec![(0, 0)];
        while let Some((block, followed)) = walk.pop() {
            if followed == 0 {
                self.enter[block] = next;
                next += 1;
            }
            if let Some(&child) = children[block].get(followed) {
                walk.push((block, followed + 1));
                walk.push((child, 0));
            } else {
                self.exit[block] = next;
            }
        }
        Ok(())
    }

    /// Whether `ancestor` is `block` or above it in the claimed tree.
    fn ancestor(&self, ancestor: usize, block: usize) -> bool {
        self.enter[ancestor] <= self.enter[block] && self.exit[block] <= self.exit[ancestor]
    }

    /// Checks 1 and 2 over the edges, and 2: every block reached.
    fn edges(&mut self) -> Result<(), Refusal> {
        let count = self.body.block_count();
        let mut reached = vec![false; count];
        reached[0] = true;
        let mut work = vec![0];
        while let Some(from) = work.pop() {
            self.block = Some(from);
            let end = self.body.end(Id::from_index(from));
            for to in self.body.successors(end) {
                let to = to.index();
                self.check(to < count, Check::Exists, "a block not of the function")?;
                self.check(to != 0, Check::Reached, "an edge to the entry")?;
                let claimed = self.body.block(Id::from_index(to)).dominator();
                let dominates = claimed.is_some_and(|claimed| self.ancestor(claimed.index(), from));
                self.check(
                    dominates,
                    Check::Dominators,
                    "an edge from outside the claimed subtree",
                )?;
                if !reached[to] {
                    reached[to] = true;
                    work.push(to);
                }
            }
        }
        self.block = reached.iter().position(|&reached| !reached);
        self.check(
            self.block.is_none(),
            Check::Reached,
            "a block no edge reaches",
        )
    }

    fn places(&mut self) {
        for block in 0..self.body.block_count() {
            let written = self.body.block(Id::from_index(block));
            for value in written.parameters().iter() {
                self.places[value.index()] = Some((block, 0));
            }
            for (at, instruction) in written.instructions().enumerate() {
                for value in self.body.instruction(instruction).results().iter() {
                    self.places[value.index()] = Some((block, at + 1));
                }
            }
        }
    }

    /// Check 3 for a value used at a place of the open block, and its type.
    fn used(&self, value: Id<Value>, at: usize) -> Result<MachineType, Refusal> {
        let block = self.block.unwrap_or(0);
        let place = self.places.get(value.index()).copied();
        let place =
            place.ok_or_else(|| self.refuse(Check::Exists, "a value not of the function"))?;
        let Some((defined_in, defined_at)) = place else {
            return Err(self.refuse(Check::Uses, "a value no block or instruction defines"));
        };
        let before = if defined_in == block {
            defined_at < at
        } else {
            self.ancestor(defined_in, block)
        };
        self.check(
            before,
            Check::Uses,
            "a value used where its definition does not dominate",
        )?;
        Ok(self.body.machine_type(value))
    }

    /// Checks 3 and 4 of arguments given to parameters of these types.
    fn given(
        &self,
        arguments: &[Id<Value>],
        types: &[MachineType],
        at: usize,
    ) -> Result<(), Refusal> {
        self.check(
            arguments.len() == types.len(),
            Check::Types,
            "a count of arguments",
        )?;
        for (&argument, &machine_type) in arguments.iter().zip(types) {
            let found = self.used(argument, at)?;
            self.check(
                found == machine_type,
                Check::Types,
                "an argument of another type",
            )?;
        }
        Ok(())
    }

    /// The arguments of a C call: a C pointer is to data or to a
    /// function, so a code address fills an address.
    fn given_to_c(
        &self,
        arguments: &[Id<Value>],
        types: &[MachineType],
        at: usize,
    ) -> Result<(), Refusal> {
        self.check(
            arguments.len() == types.len(),
            Check::Types,
            "a count of arguments",
        )?;
        for (&argument, &machine_type) in arguments.iter().zip(types) {
            let found = self.used(argument, at)?;
            self.check(
                found == machine_type
                    || (found == MachineType::Code && machine_type == MachineType::Address),
                Check::Types,
                "an argument of another type",
            )?;
        }
        Ok(())
    }

    fn results(&self, results: Values, types: &[MachineType]) -> Result<(), Refusal> {
        let found = results.iter().map(|value| self.body.machine_type(value));
        self.check(
            found.eq(types.iter().copied()),
            Check::Types,
            "results of another type",
        )
    }

    fn signature_of_function(
        &self,
        function: Id<Function>,
    ) -> Result<(&Function, &Signature), Refusal> {
        let callee = self
            .program
            .function(function)
            .ok_or_else(|| self.refuse(Check::Exists, "a function not of the program"))?;
        let signature = self
            .program
            .signature_of(callee.signature())
            .ok_or_else(|| self.refuse(Check::Exists, "a signature not of the program"))?;
        Ok((callee, signature))
    }

    fn operands(&self, operands: Operands) -> &[Id<Value>] {
        self.body.operands(operands)
    }

    fn block_body(
        &self,
        block: usize,
        convention: Convention,
        signature: &Signature,
    ) -> Result<(), Refusal> {
        let written = self.body.block(Id::from_index(block));
        for value in written.parameters().iter() {
            let machine_type = self.body.machine_type(value);
            self.check(
                machine_type != MachineType::Condition,
                Check::Types,
                "a condition is a parameter",
            )?;
        }
        let mut at = 1;
        for instruction in written.instructions() {
            let instruction = self.body.instruction(instruction);
            self.operation(instruction.operation(), instruction.results(), at)?;
            at += 1;
        }
        self.end(
            self.body.end(Id::from_index(block)),
            convention,
            signature,
            at,
        )
    }

    fn operation(&self, operation: Operation, results: Values, at: usize) -> Result<(), Refusal> {
        match operation {
            Operation::Constant { machine_type, bits } => {
                let highest = match machine_type {
                    MachineType::Integer(width) => Some(width.highest()),
                    MachineType::Byte => Some(u64::from(u8::MAX)),
                    // An address of no object: the number of a niche.
                    MachineType::Address => Some(u64::MAX),
                    MachineType::Float(_)
                    | MachineType::Vector { .. }
                    | MachineType::Code
                    | MachineType::Condition => None,
                };
                let fits = highest.is_some_and(|highest| bits <= highest);
                self.check(
                    fits,
                    Check::Types,
                    "a constant that is no integer or byte of its bits",
                )?;
                self.results(results, &[machine_type])
            }
            Operation::DataAddress(data) => {
                self.check(
                    self.program.data_of(data).is_some(),
                    Check::Exists,
                    "data not of the program",
                )?;
                self.results(results, &[MachineType::Address])
            }
            Operation::Undefined(machine_type) => {
                self.check(
                    machine_type != MachineType::Condition,
                    Check::Types,
                    "an undefined condition",
                )?;
                self.results(results, &[machine_type])
            }
            Operation::Choose {
                condition,
                chosen,
                other,
            } => {
                let condition = self.used(condition, at)?;
                self.check(
                    condition == MachineType::Condition,
                    Check::Types,
                    "a choice on no condition",
                )?;
                let chosen = self.used(chosen, at)?;
                let other = self.used(other, at)?;
                self.check(
                    chosen == other && chosen != MachineType::Condition,
                    Check::Types,
                    "a choice between two types, or of conditions",
                )?;
                self.results(results, &[chosen])
            }
            Operation::CompareFloats { left, right, .. } => {
                let left = self.float(left, at)?;
                let right = self.float(right, at)?;
                self.check(
                    left == right,
                    Check::Types,
                    "an order of floats of two precisions",
                )?;
                self.results(results, &[MachineType::Condition])
            }
            Operation::Compare {
                comparison,
                left,
                right,
            } => {
                let left = self.used(left, at)?;
                let right = self.used(right, at)?;
                self.check(left == right, Check::Types, "a comparison of two types")?;
                let compared = match comparison {
                    Comparison::Equal | Comparison::NotEqual => matches!(
                        left,
                        MachineType::Integer(_)
                            | MachineType::Byte
                            | MachineType::Address
                            | MachineType::Code
                    ),
                    Comparison::Less { .. } | Comparison::LessOrEqual { .. } => {
                        matches!(left, MachineType::Integer(_))
                    }
                };
                self.check(
                    compared,
                    Check::Types,
                    "a comparison of a type it does not order",
                )?;
                self.results(results, &[MachineType::Condition])
            }
            Operation::Call {
                function,
                arguments,
            } => {
                let (_, signature) = self.signature_of_function(function)?;
                self.given(self.operands(arguments), signature.parameters(), at)?;
                self.results(results, signature.results())
            }
            Operation::CallSymbol { symbol, arguments } => {
                let symbol = self
                    .program
                    .symbol_of(symbol)
                    .ok_or_else(|| self.refuse(Check::Exists, "a symbol not of the program"))?;
                let signature = self.program.c_signature(symbol.c_type()).ok_or_else(|| {
                    self.refuse(
                        Check::Types,
                        "a call of a C symbol a variant or a value held in memory crosses to, \
                             which the code form passes once the lowering writes them",
                    )
                })?;
                self.given_to_c(self.operands(arguments), signature.parameters(), at)?;
                self.results(results, signature.results())
            }
            Operation::FunctionAddress(function) => {
                let (callee, _) = self.signature_of_function(function)?;
                self.check(
                    callee.c_type().is_some(),
                    Check::Types,
                    "the address of a function that is no entry of a C type",
                )?;
                self.results(results, &[MachineType::Code])
            }
            Operation::SymbolAddress(symbol) => {
                self.program
                    .symbol_of(symbol)
                    .ok_or_else(|| self.refuse(Check::Exists, "a symbol not of the program"))?;
                self.results(results, &[MachineType::Code])
            }
            Operation::CallCode {
                callee,
                c_type,
                arguments,
            } => {
                let code = self.used(callee, at)?;
                self.check(
                    code == MachineType::Code,
                    Check::Types,
                    "a call through a value that is no code address",
                )?;
                let signature = self.program.c_signature(c_type).ok_or_else(|| {
                    self.refuse(
                        Check::Types,
                        "a call through a code address of a C type a variant or a value held in \
                         memory crosses to, which the code form passes once the lowering writes them",
                    )
                })?;
                self.given_to_c(self.operands(arguments), signature.parameters(), at)?;
                self.results(results, signature.results())
            }
            Operation::Binary {
                operation: Binary::And | Binary::Or,
                left,
                right,
            } if self.used(left, at)? == MachineType::Condition => {
                let right = self.used(right, at)?;
                self.check(
                    right == MachineType::Condition,
                    Check::Types,
                    "an operation of two types",
                )?;
                self.results(results, &[MachineType::Condition])
            }
            Operation::Binary { left, right, .. } => {
                let left = self.integers(left, at)?;
                let right = self.used(right, at)?;
                self.check(left == right, Check::Types, "an operation of two types")?;
                self.results(results, &[left])
            }
            Operation::Overflowing { left, right, .. } => {
                let left = self.integer(left, at)?;
                let right = self.used(right, at)?;
                self.check(left == right, Check::Types, "an operation of two types")?;
                self.results(results, &[left, MachineType::Condition])
            }
            Operation::FloatClass { operand, .. } => {
                self.float(operand, at)?;
                self.results(results, &[MachineType::Condition])
            }
            Operation::Unary { operation, operand } => {
                let operand = self.integers(operand, at)?;
                self.check(
                    operation != Unary::SwapBytes || lane(operand) != Some(Width::Bits8),
                    Check::Types,
                    "a swap of the bytes of one byte, which is the byte",
                )?;
                self.results(results, &[operand])
            }
            Operation::Convert {
                operand,
                to,
                no_wrap,
                ..
            } => {
                let MachineType::Integer(from) = self.integer(operand, at)? else {
                    return Err(self.refuse(Check::Types, "a conversion of no integer"));
                };
                self.check(
                    to != from,
                    Check::Types,
                    "a conversion to its own width, which is the operand",
                )?;
                self.check(
                    to.bits() < from.bits() || no_wrap == NoWrap::default(),
                    Check::Types,
                    "a fact of no wrap on a conversion that cuts nothing",
                )?;
                self.results(results, &[MachineType::Integer(to)])
            }
            Operation::Bits { operand, to } => {
                let from = self.used(operand, at)?;
                let held = |machine_type: MachineType| {
                    !matches!(
                        machine_type,
                        MachineType::Address | MachineType::Code | MachineType::Condition
                    )
                };
                self.check(
                    held(from) && held(to) && from != to && from.bytes() == to.bytes(),
                    Check::Types,
                    "the same bits at a type of another size, at its own, or of an address",
                )?;
                self.results(results, &[to])
            }
            Operation::AddressOfNumber(number) => {
                let number = self.used(number, at)?;
                self.check(
                    number == MachineType::Integer(Width::Bits64),
                    Check::Types,
                    "the address of what is no integer of 64 bits",
                )?;
                self.results(results, &[MachineType::Address])
            }
            Operation::Freeze(operand) => {
                let operand = self.used(operand, at)?;
                self.check(
                    matches!(operand, MachineType::Byte | MachineType::Integer(_)),
                    Check::Types,
                    "a freeze of what is no byte and no integer",
                )?;
                self.results(results, &[operand])
            }
            Operation::NumberOfAddress(address) => {
                let address = self.used(address, at)?;
                self.check(
                    address == MachineType::Address,
                    Check::Types,
                    "the number of what is no address",
                )?;
                self.results(results, &[MachineType::Integer(Width::Bits64)])
            }
            Operation::Wide {
                operation,
                operands,
            } => {
                let operands = self.operands(operands);
                let count = match operation {
                    Wide::Product => 2,
                    Wide::SumWithCarry | Wide::DifferenceWithBorrow => 3,
                };
                self.check(
                    operands.len() == count,
                    Check::Types,
                    "a wide operation of another count of operands",
                )?;
                let first = self.integer(operands[0], at)?;
                for &operand in &operands[1..] {
                    let other = self.used(operand, at)?;
                    self.check(other == first, Check::Types, "an operation of two types")?;
                }
                self.results(results, &[first, first])
            }
            Operation::Float {
                operation,
                operands,
            } => {
                let operands = self.operands(operands);
                self.check(
                    operands.len() == operation.operands(),
                    Check::Types,
                    "an operation of floats of another count of operands",
                )?;
                let first = self.float(operands[0], at)?;
                for &operand in &operands[1..] {
                    let other = self.used(operand, at)?;
                    self.check(other == first, Check::Types, "an operation of two types")?;
                }
                self.results(results, &[first])
            }
            Operation::FloatOfInteger { operand, to, .. } => {
                self.integer(operand, at)?;
                self.results(results, &[MachineType::Float(to)])
            }
            Operation::IntegerOfFloat { operand, to, .. } => {
                self.float(operand, at)?;
                self.results(results, &[MachineType::Integer(to)])
            }
            Operation::Splat { operand, lanes } => {
                let MachineType::Integer(lane) = self.integer(operand, at)? else {
                    return Err(self.refuse(Check::Types, "a splat of no integer"));
                };
                self.check(
                    lanes >= 2 && lanes.is_power_of_two(),
                    Check::Types,
                    "a vector of a count of lanes that is no power of two from 2",
                )?;
                self.results(results, &[MachineType::Vector { lane, lanes }])
            }
            Operation::Shuffle { left, right, mask } => {
                let (both, lane) = self.vector(left, at)?;
                let (other, _) = self.vector(right, at)?;
                self.check(
                    both == other,
                    Check::Types,
                    "a shuffle of two vectors of two types",
                )?;
                let MachineType::Vector { lanes: from, .. } = both else {
                    return Err(self.refuse(Check::Types, "a shuffle of no vector"));
                };
                let mask = self.body.mask(mask);
                let lanes = u32::try_from(mask.len()).unwrap_or(0);
                self.check(
                    lanes >= 2 && lanes.is_power_of_two(),
                    Check::Types,
                    "a vector of a count of lanes that is no power of two from 2",
                )?;
                self.check(
                    mask.iter().all(|&place| place < 2 * from),
                    Check::Types,
                    "a shuffle of a lane past its two vectors",
                )?;
                self.results(results, &[MachineType::Vector { lane, lanes }])
            }
            Operation::Extract { vector, index } => {
                let (_, lane) = self.vector(vector, at)?;
                self.index(index, at)?;
                self.results(results, &[MachineType::Integer(lane)])
            }
            Operation::Insert {
                vector,
                value,
                index,
            } => {
                let (vector, lane) = self.vector(vector, at)?;
                let value = self.used(value, at)?;
                self.check(
                    value == MachineType::Integer(lane),
                    Check::Types,
                    "a lane of another type",
                )?;
                self.index(index, at)?;
                self.results(results, &[vector])
            }
            Operation::Mask { left, right, .. } => {
                let (left, _) = self.vector(left, at)?;
                let right = self.used(right, at)?;
                self.check(left == right, Check::Types, "an operation of two types")?;
                self.results(results, &[left])
            }
            Operation::Select {
                mask,
                chosen,
                other,
            } => {
                let (mask, _) = self.vector(mask, at)?;
                let chosen = self.used(chosen, at)?;
                let other = self.used(other, at)?;
                self.check(
                    mask == chosen && chosen == other,
                    Check::Types,
                    "a select of lanes of another width or count than its mask's",
                )?;
                self.results(results, &[chosen])
            }
            Operation::Reduce { vector, .. } => {
                let (_, lane) = self.vector(vector, at)?;
                self.results(results, &[MachineType::Integer(lane)])
            }
            Operation::AtomicLoad {
                address,
                machine_type,
                order,
            } => {
                self.address(address, at)?;
                self.check(
                    matches!(machine_type, MachineType::Integer(_)),
                    Check::Types,
                    "an atomic load of no integer",
                )?;
                self.check(
                    order.admitted_by_a_read(),
                    Check::Types,
                    "a load at an order that releases",
                )?;
                self.results(results, &[machine_type])
            }
            Operation::AtomicStore {
                address,
                value,
                order,
            } => {
                self.address(address, at)?;
                self.atomic_integer(value, at)?;
                self.check(
                    order.admitted_by_a_store(),
                    Check::Types,
                    "a store at an order that acquires",
                )?;
                self.results(results, &[])
            }
            Operation::CompareExchange {
                address,
                expected,
                desired,
                failure,
                ..
            } => {
                self.address(address, at)?;
                let held = self.atomic_integer(expected, at)?;
                self.check(
                    self.atomic_integer(desired, at)? == held,
                    Check::Types,
                    "a compare and exchange of two types",
                )?;
                self.check(
                    failure.admitted_by_a_read(),
                    Check::Types,
                    "a compare and exchange whose failure is at an order that releases",
                )?;
                self.results(results, &[held, MachineType::Condition])
            }
            Operation::AtomicUpdate { address, by, .. } => {
                self.address(address, at)?;
                let held = self.atomic_integer(by, at)?;
                self.results(results, &[held])
            }
            Operation::Fence(order) => {
                self.check(
                    order != Order::Relaxed,
                    Check::Types,
                    "a fence at .Relaxed, which is no step",
                )?;
                self.results(results, &[])
            }
            Operation::Load {
                address,
                machine_type,
                align,
                ..
            } => {
                self.address(address, at)?;
                self.check(
                    machine_type != MachineType::Condition,
                    Check::Types,
                    "a load of a condition, which is no leaf",
                )?;
                self.alignment(align)?;
                self.results(results, &[machine_type])
            }
            Operation::Store {
                address,
                value,
                align,
                ..
            } => {
                self.address(address, at)?;
                self.check(
                    self.used(value, at)? != MachineType::Condition,
                    Check::Types,
                    "a store of a condition, which is no leaf",
                )?;
                self.alignment(align)?;
                self.results(results, &[])
            }
            Operation::Offset { base, .. } => {
                self.address(base, at)?;
                self.results(results, &[MachineType::Address])
            }
            Operation::Element { base, index, size } => {
                self.address(base, at)?;
                self.check(
                    self.integer(index, at)? == MachineType::Integer(Width::Bits64),
                    Check::Types,
                    "the cell of an array at what is no word",
                )?;
                self.check(size > 0, Check::Types, "a cell of no byte")?;
                self.results(results, &[MachineType::Address])
            }
            Operation::Step { base, bytes } => {
                self.address(base, at)?;
                self.check(
                    self.integer(bytes, at)? == MachineType::Integer(Width::Bits64),
                    Check::Types,
                    "an address stepped by what is no word",
                )?;
                self.results(results, &[MachineType::Address])
            }
            Operation::Slot { align, .. } => {
                self.alignment(align)?;
                self.results(results, &[MachineType::Address])
            }
            Operation::StackSave => self.results(results, &[MachineType::Address]),
            Operation::StackCells { bytes, align } => {
                self.alignment(align)?;
                self.check(
                    self.integer(bytes, at)? == MachineType::Integer(Width::Bits64),
                    Check::Types,
                    "cells of the stack of a count that is no word",
                )?;
                self.results(results, &[MachineType::Address])
            }
            Operation::StackRestore { saved } => {
                self.address(saved, at)?;
                self.results(results, &[])
            }
            Operation::Assume { condition } => {
                let condition = self.used(condition, at)?;
                self.check(
                    condition == MachineType::Condition,
                    Check::Types,
                    "an assumption of no condition",
                )?;
                self.results(results, &[])
            }
            Operation::CopyBlock {
                to, from, align, ..
            } => {
                self.address(to, at)?;
                self.address(from, at)?;
                self.alignment(align)?;
                self.results(results, &[])
            }
            Operation::FloatOfFloat { operand, to } => {
                let from = self.float(operand, at)?;
                self.check(
                    from != MachineType::Float(to),
                    Check::Types,
                    "a float at its own precision, which is the operand",
                )?;
                self.results(results, &[MachineType::Float(to)])
            }
        }
    }

    /// A value used that is an address.
    fn address(&self, value: Id<Value>, at: usize) -> Result<(), Refusal> {
        let machine_type = self.used(value, at)?;
        self.check(
            machine_type == MachineType::Address,
            Check::Types,
            "an access of memory at what is no address",
        )
    }

    /// The alignment of an access: a power of two.
    fn alignment(&self, align: u32) -> Result<(), Refusal> {
        self.check(
            align.is_power_of_two(),
            Check::Types,
            "an alignment that is no power of two",
        )
    }

    /// The type of a value used, which is an integer an atomic access
    /// reads or writes.
    fn atomic_integer(&self, value: Id<Value>, at: usize) -> Result<MachineType, Refusal> {
        let machine_type = self.used(value, at)?;
        self.check(
            matches!(machine_type, MachineType::Integer(_)),
            Check::Types,
            "an atomic access of no integer",
        )?;
        Ok(machine_type)
    }

    /// The type of a value used, which is an integer or a vector of
    /// integers.
    fn integers(&self, value: Id<Value>, at: usize) -> Result<MachineType, Refusal> {
        let machine_type = self.used(value, at)?;
        self.check(
            lane(machine_type).is_some(),
            Check::Types,
            "an operation of integers given no integer and no vector of them",
        )?;
        Ok(machine_type)
    }

    /// The type of a value used, which is a vector.
    fn vector(&self, value: Id<Value>, at: usize) -> Result<(MachineType, Width), Refusal> {
        let machine_type = self.used(value, at)?;
        let MachineType::Vector { lane, .. } = machine_type else {
            return Err(self.refuse(Check::Types, "an operation of lanes given no vector"));
        };
        Ok((machine_type, lane))
    }

    /// The type of a value used, which is a float.
    fn float(&self, value: Id<Value>, at: usize) -> Result<MachineType, Refusal> {
        let machine_type = self.used(value, at)?;
        self.check(
            matches!(machine_type, MachineType::Float(_)),
            Check::Types,
            "an operation of floats given no float",
        )?;
        Ok(machine_type)
    }

    /// The type of a value used, which is an integer.
    fn integer(&self, value: Id<Value>, at: usize) -> Result<MachineType, Refusal> {
        let machine_type = self.used(value, at)?;
        self.check(
            matches!(machine_type, MachineType::Integer(_)),
            Check::Types,
            "an operation of integers given no integer",
        )?;
        Ok(machine_type)
    }

    /// An index of a lane, an integer of 64 bits.
    fn index(&self, index: Id<Value>, at: usize) -> Result<(), Refusal> {
        let index = self.used(index, at)?;
        self.check(
            index == MachineType::Integer(Width::Bits64),
            Check::Types,
            "an index of a lane that is no integer of 64 bits",
        )
    }

    fn jump_to(&self, target: Target, at: usize) -> Result<(), Refusal> {
        let parameters = self.body.block(target.block()).parameters();
        let types: Vec<MachineType> = parameters
            .iter()
            .map(|value| self.body.machine_type(value))
            .collect();
        self.given(self.operands(target.arguments), &types, at)
    }

    fn end(
        &self,
        end: End,
        convention: Convention,
        signature: &Signature,
        at: usize,
    ) -> Result<(), Refusal> {
        match end {
            End::Jump(target) => self.jump_to(target, at),
            End::Branch {
                condition,
                then,
                otherwise,
            } => {
                let found = self.used(condition, at)?;
                self.check(
                    found == MachineType::Condition,
                    Check::Types,
                    "a branch on no condition",
                )?;
                self.check(
                    then.block() != otherwise.block(),
                    Check::Types,
                    "a branch to one block twice",
                )?;
                self.jump_to(then, at)?;
                self.jump_to(otherwise, at)
            }
            End::Switch {
                value,
                cases,
                default,
            } => {
                let highest = match self.used(value, at)? {
                    MachineType::Integer(width) => Some(width.highest()),
                    MachineType::Byte => Some(u64::from(u8::MAX)),
                    MachineType::Float(_)
                    | MachineType::Vector { .. }
                    | MachineType::Address
                    | MachineType::Code
                    | MachineType::Condition => None,
                };
                let highest = highest
                    .ok_or_else(|| self.refuse(Check::Types, "a switch on no integer or byte"))?;
                let mut seen = Set::new();
                for &(number, block) in self.body.cases(cases) {
                    self.check(
                        number <= highest && seen.insert(number),
                        Check::Types,
                        "a case past the width, or written twice",
                    )?;
                    self.check(
                        self.body.block(block).parameters().is_empty(),
                        Check::Types,
                        "a case to a block of parameters",
                    )?;
                }
                self.check(
                    default.is_some_and(|default| self.body.block(default).parameters().is_empty())
                        || default.is_none() && cases.length > 0,
                    Check::Types,
                    "a default to a block of parameters, or a switch that goes nowhere",
                )
            }
            End::Return(values) => self.given(self.operands(values), signature.results(), at),
            End::TailCall {
                function,
                arguments,
            } => {
                let (callee, callee_signature) = self.signature_of_function(function)?;
                let same_cycle =
                    matches!(convention, Convention::Cycle(_)) && callee.convention() == convention;
                self.check(same_cycle, Check::TailCalls, "a tail call out of its cycle")?;
                let same_results = callee_signature.results() == signature.results();
                self.check(
                    same_results,
                    Check::TailCalls,
                    "a tail call of other results",
                )?;
                self.given(self.operands(arguments), callee_signature.parameters(), at)
            }
            End::Unreachable => Ok(()),
        }
    }
}

/// The width of an integer, or of a lane of a vector of integers.
fn lane(machine_type: MachineType) -> Option<Width> {
    match machine_type {
        MachineType::Integer(width) | MachineType::Vector { lane: width, .. } => Some(width),
        MachineType::Byte
        | MachineType::Float(_)
        | MachineType::Address
        | MachineType::Code
        | MachineType::Condition => None,
    }
}
