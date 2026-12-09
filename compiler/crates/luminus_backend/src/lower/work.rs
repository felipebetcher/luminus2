//! The work a walk of a body waits on and the values it has made
//! (`body.rs`): what a node's value is expected to be, where it goes,
//! the join points and what a jump goes to.
//!
//! tidy(costless): types, with no algorithm

use crate::code::MachineType;
use crate::code::declarations::{CFunctionType, Data, Function, Symbol};
use crate::code::function::{Block, Value};
use crate::lower::held::Turned;
use crate::lower::laid::{Laid, Laids};
use crate::lower::memory::{Access, Cell};
use crate::lower::not_lowered::NotLowered;
use crate::lower::rows::Key;
use crate::lower::runs::Runs;
use luminus_copies::{Copies, Copy, List, Node, Slot};
use luminus_structures::{Id, Map};

/// What a node's value is expected to be.
#[derive(Clone, Copy)]
pub(super) enum Expect {
    /// The leaves of this shape.
    Laid(Id<Laid>),
    /// The leaves of the shape the node has.
    Own,
    /// Nothing: the node runs for what it does.
    Nothing,
}

impl Expect {
    /// The leaves expected: none of a shape not known or of nothing.
    pub(super) fn leaves(self, laids: &Laids) -> Vec<MachineType> {
        match self {
            Self::Laid(laid) => laids.get(laid).leaves.clone(),
            Self::Own | Self::Nothing => Vec::new(),
        }
    }
}

/// What a call calls.
#[derive(Clone, Copy)]
pub(super) enum Callee {
    /// A C symbol.
    Symbol(Id<Symbol>),
    /// The code address of the value below the arguments, at a C type.
    Code(Id<CFunctionType>),
    /// A function of the program, and the block its held result is
    /// given back in, chosen before its arguments are made.
    Copy(Id<Function>, Option<Id<Value>>),
}

/// Where a value goes once it is made.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Exit {
    /// Onto the stack of values, the block going on.
    Push,
    /// Back from the function.
    Return,
    /// To the join point of this number.
    Point(usize),
}

/// A join point: a merge of the arms of a construct, or a label.
pub(super) struct Point {
    /// The block its construct began in.
    pub(super) dominator: Id<Block>,
    pub(super) parameters: Vec<MachineType>,
    /// How many scopes were open where it was made: a jump to it
    /// restores the stack pointer of the scopes past those.
    pub(super) depth: usize,
    /// Reserved at the first jump to it, taken when it opens.
    pub(super) reserved: Option<crate::code::Reserved>,
    pub(super) block: Option<Id<Block>>,
    /// The block a held value that meets here is made in, which every
    /// path puts it in before it jumps: none where the point takes the
    /// value's leaves.
    pub(super) into: Option<(Id<Value>, Id<Laid>)>,
}

/// What a jump goes to.
pub(super) enum Target {
    /// A loop: its parameters, its body, its head once entered, and the
    /// one end of its turns once a turn is written, the block every turn
    /// jumps to and that jumps to the head.
    Join {
        parameters: List,
        body: Id<Node>,
        head: Option<Id<Block>>,
        turn: Option<Id<Block>>,
        /// How many scopes were open where the loop is bound: a turn
        /// restores the stack pointer of those its body opened.
        depth: usize,
        /// The blocks of its held written variables, once entered.
        turned: Vec<Turned>,
    },
    /// A label: its parameters and its join point.
    Label { point: usize },
}

/// A value made: its leaves, and its shape where it is known.
pub(super) struct Made {
    pub(super) leaves: Vec<Id<Value>>,
    pub(super) laid: Option<Id<Laid>>,
}

/// The scrutinee of an arm.
#[derive(Clone)]
pub(super) struct Scrutinee {
    pub(super) leaves: Vec<Id<Value>>,
    pub(super) laid: Id<Laid>,
}

/// Work waiting on the stack.
pub(super) enum Work {
    Lower(Id<Node>, Expect, Exit),
    /// A block begins whose cells of the stack end with it
    /// (`language/library.md`, The stack); and it ends. Each runs on a
    /// path that has ended too, so the scopes stay nested as the blocks.
    OpenScope,
    CloseScope,
    /// A statement of a sequence whose value goes to the exit, expected so.
    Statement(Id<Node>, Expect, Exit),
    /// Give the last value made to the exit.
    Exit(Exit),
    /// Bind the last value made to a slot, or to none.
    Bind(Option<Slot>),
    /// Call `callee` with the leaves of the last `arguments` values, its
    /// result of the shape `laid`, kept where `kept` says.
    Call {
        callee: Callee,
        arguments: usize,
        kept: bool,
        laid: Option<Id<Laid>>,
    },
    /// `spawn` or `join` of this declared function, given the last
    /// `arguments` values.
    Thread {
        declared: usize,
        arguments: usize,
        laid: Option<Id<Laid>>,
    },
    /// Apply the row of this declared function to the last values, at
    /// the value of each of its keys.
    Instruction {
        declared: usize,
        arguments: usize,
        keys: Vec<Key>,
        laid: Option<Id<Laid>>,
    },
    /// Access memory as a row of `memory.lus` does, at the cell of its
    /// `Type` argument.
    Memory {
        access: Access,
        cell: Cell,
        arguments: usize,
        laid: Option<Id<Laid>>,
        symbol: Option<Id<Symbol>>,
    },
    /// End the process: call `exit` with the status the last value is.
    End {
        symbol: Id<Symbol>,
    },
    /// The last value taken `count` times, as an array of this shape.
    Repeat {
        count: u64,
        laid: Expect,
    },
    /// That a fact holds of the last `count` values (`facts.rs`).
    Assume {
        fact: luminus_copies::Fact,
        count: usize,
    },
    /// The last `count` values as one, of this shape.
    Gather {
        count: usize,
        laid: Option<Id<Laid>>,
    },
    /// The last `count` values as the fields of a held value of this
    /// shape made in `block`, of the record of `constructor` where it is
    /// a variant: each held field is in its place already.
    Build {
        laid: Id<Laid>,
        constructor: Option<usize>,
        count: usize,
        block: Id<Value>,
    },
    /// The last value, held, put in the block at `at`: copied there
    /// where it was not made there. It goes on as `at`, or as no leaf
    /// where it is an argument given back in place, which its call passes
    /// none of (`held::in_place`).
    Into {
        at: Id<Value>,
        laid: Id<Laid>,
        kept: bool,
    },
    /// The leaves of a variant from the last value, the record of its
    /// constructor.
    Construct {
        laid: Id<Laid>,
        constructor: usize,
    },
    /// The field of the last value.
    Select {
        field: u32,
    },
    /// Of the last `count` values, the parts of a value written where it
    /// is taken apart, the one at `kept`.
    Keep {
        count: usize,
        kept: usize,
    },
    /// Take the last value apart by the arms of a `match`.
    Branch {
        arms: List,
        expect: Expect,
        exit: Exit,
    },
    /// Take the last value apart: the rest of the sequence where it is of
    /// `constructor`, an arm of `others` where it is not.
    Take {
        constructor: u32,
        fields: List,
        others: List,
        expect: Expect,
        exit: Exit,
    },
    /// Open the block of an arm, or go on in place, bind its fields, and
    /// lower its body where it has one.
    Arm {
        block: Option<crate::code::Reserved>,
        scrutinee: Scrutinee,
        constructor: Option<u32>,
        fields: List,
        body: Option<(Id<Node>, Expect, Exit)>,
        height: usize,
    },
    /// Jump to a loop or a label with the last `count` values.
    Jump {
        target: Id<Node>,
        count: usize,
        expect: Expect,
        exit: Exit,
    },
    /// Open a join point a jump reached: its parameters bound to the
    /// slots of a label, or made the value of a merge.
    Open {
        point: usize,
        slots: Option<List>,
        laid: Option<Id<Laid>>,
        height: usize,
    },
}

/// The values made and not taken yet, the last made last.
#[derive(Default)]
pub(super) struct Values(Vec<Made>);

impl Values {
    pub(super) fn push(&mut self, leaves: Vec<Id<Value>>, laid: Option<Id<Laid>>) {
        self.0.push(Made { leaves, laid });
    }

    pub(super) fn push_made(&mut self, made: Made) {
        self.0.push(made);
    }

    /// The last `count` values, in the order they were made.
    pub(super) fn take(&mut self, count: usize) -> Result<Vec<Made>, NotLowered> {
        let start = self
            .0
            .len()
            .checked_sub(count)
            .ok_or(NotLowered::Fault("fewer values than the work takes"))?;
        Ok(self.0.split_off(start))
    }

    pub(super) fn take_one(&mut self) -> Result<Made, NotLowered> {
        self.0
            .pop()
            .ok_or(NotLowered::Fault("no value where the work takes one"))
    }

    /// How many values wait, which a construct takes the stack back to.
    pub(super) fn height(&self) -> usize {
        self.0.len()
    }

    pub(super) fn truncate(&mut self, height: usize) {
        self.0.truncate(height);
    }
}

/// The leaves of values, in order.
pub(super) fn leaves(made: Vec<Made>) -> Vec<Id<Value>> {
    made.into_iter().flat_map(|made| made.leaves).collect()
}

/// What the program around a body gives it.
pub(super) struct Around<'a> {
    pub(super) copies: &'a Copies,
    pub(super) runs: &'a [Runs],
    /// The function of each copy but `main`'s.
    pub(super) functions: &'a Map<Id<Copy>, Id<Function>>,
    /// The entry C calls of each copy used as a value.
    pub(super) entries: &'a Map<Id<Copy>, Id<Function>>,
    /// The entry C calls of each function written in a body that stands
    /// as a value, by its node.
    pub(super) functions_written: &'a Map<Id<Node>, Id<Function>>,
    /// The function that holds each instruction used as a value, by its
    /// declared function.
    pub(super) instruction_entries: &'a Map<Id<luminus_copies::Declared>, Id<Function>>,
    /// The object of each static cell the copies reach.
    pub(super) cells: &'a Map<Id<luminus_copies::Data>, Id<Data>>,
}
