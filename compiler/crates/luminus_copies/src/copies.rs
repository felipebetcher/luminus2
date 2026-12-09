//! The copies of a build as flat tables with indices: the copies, the
//! nodes of their bodies, one pool of the lists the nodes hold, one of
//! the words of their numbers, the declared functions they call, and the
//! data symbols whose addresses they read.
//!
//! **A copy** is a definition that runs at the values of its instance
//! binders (`language/values.md`, Keys). Its body holds only what runs:
//! what the rules erase at the copy is absent, or `Node::Erased` where a
//! place must be kept, as an argument for a binder that does not run.
//! A copy is declared first and its body written later, so a call may
//! name a copy whose body is not written yet, as a cycle of calls needs.
//!
//! **A node** names the nodes it holds by their ids, and a list of nodes
//! is a run of the pool. So a body of a hundred thousand statements is a
//! list of a hundred thousand ids, and a reader walks it with a loop. A
//! node is reserved where the walk meets the part that fills it and
//! written once the walk reaches that part, so a parent names its parts
//! before they are written. A form the walk does not write yet is
//! `Node::Unwritten`, which says so.
//!
//! **A frame** is the layout of each slot of a copy, and of its result,
//! named in the layouts of the build (`layouts.rs`): none where the walk
//! does not know the type, as of the result of a function written in a
//! body.
//!
//! **A function value** follows the C convention of the target
//! (`language/compilation.md`, Values): a copy used as a value holds its
//! C prototype, and a call through a value the C prototype it calls by,
//! each an entry of one table of prototypes, equal ones one entry. An
//! entry holds beside the prototype the layout in the build of each of
//! its parameters and of its result: the shape of each value the program
//! holds, which its C type does not tell, as a variant of the niche shape
//! and one of no tag are one union to C.
//!
//! **A data symbol** is a cell of static memory or a declared value
//! (`language/compilation.md`, Values): its name is its address, which the
//! linker resolves (`language/values.md`, Keys).
//!
//! **A symbol of the root module** is a copy C calls by the name of a
//! `public` definition (`language/compilation.md`, Symbols), at the
//! copy's C prototype.
//!
//! Time: O(1) to add or read an entry, O(its length) to add a list.
//! Space: one entry for each copy, node, declared function and data
//! symbol, one id
//! for each item of a list and each slot of a frame, and the words of
//! each number.

use crate::layouts::{Layout, Layouts};
use crate::{Crossing, Prototype};
use luminus_structures::{Id, Table};
use luminus_terms::{Block, Member};
use std::sync::Arc;

/// The member a copy or a declared function is, in its block: none for
/// the block whose end walked it.
#[derive(Clone, Debug)]
pub struct Owner {
    pub block: Option<Arc<Block>>,
    pub member: Member,
}

/// A place in the frame of a copy: a binder of the copy in the program, or
/// a name a sequence binds in the program, by its number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Slot(pub u32);

/// A run of the pool of lists.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct List {
    first: u32,
    count: u32,
}

/// A run of the pool of words: a magnitude, the lowest word first.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Magnitude {
    first: u32,
    count: u32,
}

/// What a call calls, and what a function value is the code of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Callee {
    Copy(Id<Copy>),
    Declared(Id<Declared>),
}

/// A part of a body that runs, or the place of one that is erased.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Node {
    /// A form the walk does not write yet.
    Unwritten,
    /// A part the rules erase, where a place is kept for it.
    Erased,
    /// The value in a slot of the frame.
    Local(Slot),
    /// The address of a data symbol.
    Data(Id<Data>),
    /// An integer, by its sign and its magnitude.
    Number {
        negative: bool,
        magnitude: Magnitude,
    },
    /// The items of a list or of an array, in order.
    Items(List),
    /// The items of a list or of an array that repeats one item, taken
    /// `count` times.
    Repeated { item: Id<Node>, count: Magnitude },
    /// A tuple, given one node for each field.
    Tuple(List),
    /// A value of the constructor of that number in its type, given one
    /// node for each field.
    Constructed { constructor: u32, fields: List },
    /// A function value: the code of a copy or of a declared function.
    Code(Callee),
    /// The field of that number of a tuple, or of a value of a `type` of
    /// one constructor.
    Field { value: Id<Node>, field: u32 },
    /// The address of the field of that number of the constructor of that
    /// number, in the cell at `address` (`language/memory.md`, A record
    /// in a cell), of the layout `cell` of the record whose field it is,
    /// which starts at the cell's first byte: none where it stays stuck.
    FieldAddress {
        address: Id<Node>,
        constructor: u32,
        field: u32,
        cell: Option<Id<Layout>>,
    },
    /// A call, given one node for each binder of the callee, in order.
    Call { callee: Callee, arguments: List },
    /// A call of a function value, given one node for each binder, by the
    /// C prototype of the value's type at the call: none where the layout
    /// of a part stays stuck.
    CallValue {
        function: Id<Node>,
        arguments: List,
        prototype: Option<Id<Prototype>>,
    },
    /// A function that runs written in a body, a value: a node for each
    /// binder, its slot or erased, and its body. It reads the slots of the
    /// frame it is written in. Its C prototype where it stands at a
    /// function type: none where it does not, as a join point, or the
    /// layout of a part stays stuck.
    Function {
        parameters: List,
        body: Id<Node>,
        prototype: Option<Id<Prototype>>,
    },
    /// Statements run in order, then the value of the sequence.
    Sequence { statements: List, result: Id<Node> },
    /// A statement: a value that runs bound to a name, to its slot where
    /// the name is in the program, to none where it is held `ghost` or
    /// `tracked`.
    Bind { slot: Option<Slot>, value: Id<Node> },
    /// A value taken apart by its constructor: each arm, an `Arm`.
    Match { scrutinee: Id<Node>, arms: List },
    /// An arm: the number of its constructor, none for every other one; a
    /// node for each field, its slot or erased; and its body.
    Arm {
        constructor: Option<u32>,
        fields: List,
        body: Id<Node>,
    },
    /// A statement: a value taken apart, the rest of the sequence going on
    /// where it is of the constructor of that number, with a node for each
    /// field, its slot or erased; any other constructor takes an arm of
    /// `others`, each an `Arm`, which ends the sequence.
    Take {
        scrutinee: Id<Node>,
        constructor: u32,
        fields: List,
        others: List,
    },
    /// A statement: a join point the sequence binds, its value a
    /// `Function`, called only by a `Jump` (`language/values.md`, `loop`).
    Join { function: Id<Node> },
    /// A statement: a label, whose body is the rest of the sequence after
    /// it, entered by `entry`, its parameters a node each, its slot or
    /// erased.
    Label { parameters: List, entry: Id<Node> },
    /// A call of a join point or a label, the `Join` or `Label` that
    /// binds it, given one node for each binder.
    Jump { target: Id<Node>, arguments: List },
    /// A statement: what a proof in scope says of values that run, which
    /// the compilation may assume where it stands
    /// (`language/compilation.md`, Values): of `values`, each a number
    /// with no sign, read where the statement is.
    Assume { fact: Fact, values: List },
}

/// What a proof says of the values of an `Assume`, each a number with no
/// sign.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fact {
    /// The one value is at least this number.
    AtLeast(Magnitude),
    /// The one value is at most this number.
    AtMost(Magnitude),
    /// The one value is not this number.
    Not(Magnitude),
    /// The first value is at most the second.
    NoMoreThan,
    /// The first value is below the second.
    Below,
    /// The two values differ.
    Differ,
    /// The one value is a power of two.
    PowerOfTwo,
}

/// A copy: its member, none for a function written in a body that a
/// value the checker computed carries; how many slots its frame has, of
/// which the first are its binders in the program; and its body once
/// written.
#[derive(Clone, Debug)]
pub struct Copy {
    owner: Option<Owner>,
    parameters: u32,
    slots: u32,
    body: Option<Id<Node>>,
    /// The first layout of its frame in the pool, one for each slot;
    /// none before the frame is written.
    frame: Option<u32>,
    result: Option<Id<Layout>>,
    /// Its C prototype, where it is used as a value: none where it is
    /// only called, or the layout of a part stays stuck.
    prototype: Option<Id<Prototype>>,
    /// The first of its parameters given back in place in the pool, and
    /// how many.
    given_back: (u32, u32),
}

impl Copy {
    #[must_use]
    pub fn owner(&self) -> Option<&Owner> {
        self.owner.as_ref()
    }

    /// How many binders of the copy are in the program: the slots from 0.
    #[must_use]
    pub fn parameters(&self) -> u32 {
        self.parameters
    }

    /// How many slots its frame has.
    #[must_use]
    pub fn slots(&self) -> u32 {
        self.slots
    }

    /// Its body, none until it is written.
    #[must_use]
    pub fn body(&self) -> Option<Id<Node>> {
        self.body
    }

    /// The layout of its result, none where the walk does not know it.
    #[must_use]
    pub fn result(&self) -> Option<Id<Layout>> {
        self.result
    }

    /// Its C prototype, where it is used as a value.
    #[must_use]
    pub fn prototype(&self) -> Option<Id<Prototype>> {
        self.prototype
    }
}

/// A parameter a copy gives back as it was given, in a field of its
/// result at every end, which is given back in place
/// (`language/compilation.md`, Values): the field, by its number in the
/// result, and the binder.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GivenBack {
    pub field: u32,
    pub parameter: u32,
}

/// A declared function a copy calls, at one instance: how it crosses to
/// C, its prototype and the binder each parameter is, none where the
/// layout of a part stays stuck; its keys, the binders
/// whose argument the checker computes (`language/values.md`, Keys), by
/// their place among the binders, whose argument a call gives as the
/// value of the key, which an instruction reads as one of its constants;
/// and its `Type` arguments, each laid out (`language/compilation.md`,
/// Instances). A declared function called at two types is two.
#[derive(Clone, Debug)]
pub struct Declared {
    pub owner: Owner,
    pub crossing: Option<Crossing>,
    pub keys: Vec<u32>,
    pub types: Vec<TypeArgument>,
    /// The prototype a function value it is given is called by, at each
    /// binder of a function type its prototype holds.
    pub values: Vec<ValueParameter>,
    /// The layout of each parameter of its prototype at the instance, in
    /// the prototype's order, by which the value given there is laid as
    /// it crosses: none where it stays stuck.
    pub parameters: Vec<Option<Id<Layout>>>,
    /// The layout of its result at the instance, every field in it, by
    /// which a field of the result is chosen: none where it has none or
    /// stays stuck.
    pub result: Option<Id<Layout>>,
}

/// The layouts in the build of the parameters of a C prototype of a
/// function value, in the prototype's order, and of its result: each none
/// where it stays stuck, the result none where the prototype has none.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct PrototypeLayouts {
    pub parameters: Vec<Option<Id<Layout>>>,
    pub result: Option<Id<Layout>>,
}

/// A binder of a function type a declared function is given a value at,
/// and the C prototype of that type at the instance, which a call of the
/// value is made by (`language/compilation.md`, Values).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ValueParameter {
    pub binder: u32,
    pub prototype: Id<Prototype>,
}

/// A `Type` argument of a declared function: the place of its binder
/// among the binders; the layout of the type, none where it has none;
/// and the constructor each part with no tag of the value of the type
/// the call is given holds, in the order a write stores the parts, up to
/// the first one nothing at the copy tells (`theory.md`, Rules, rule 5).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TypeArgument {
    pub binder: u32,
    pub layout: Option<Id<Layout>>,
    pub held: Vec<u32>,
}

/// A data symbol a copy reads the address of: the layout of what it
/// holds, none where it stays stuck; and, for a cell of static memory,
/// the value it holds when the program starts, none for a declared value.
#[derive(Clone, Debug)]
pub struct Data {
    pub owner: Owner,
    pub layout: Option<Id<Layout>>,
    pub value: Option<Id<Node>>,
}

/// A symbol of the root module: the `public` definition whose name it
/// is, which the driver reads it by, and the copy C calls by it, which
/// has a prototype.
#[derive(Clone, Debug)]
pub struct RootSymbol {
    pub owner: Owner,
    pub copy: Id<Copy>,
}

/// The erased copies of a build.
#[derive(Default)]
pub struct Copies {
    copies: Table<Copy>,
    nodes: Table<Node>,
    lists: Vec<Id<Node>>,
    words: Vec<u32>,
    declared: Table<Declared>,
    data: Table<Data>,
    /// Each C prototype of a function value, by its id, with the layouts
    /// of its values.
    prototypes: Vec<(Prototype, PrototypeLayouts)>,
    layouts: Layouts,
    /// The layout of each slot of each frame, a run for each copy.
    frames: Vec<Option<Id<Layout>>>,
    /// The parameters each copy gives back in place, a run for each.
    given_back: Vec<GivenBack>,
    symbols: Vec<RootSymbol>,
}

impl Copies {
    /// A copy whose body is not written yet.
    pub fn declare_copy(&mut self, owner: Option<Owner>) -> Id<Copy> {
        self.copies.push(Copy {
            owner,
            parameters: 0,
            slots: 0,
            body: None,
            frame: None,
            result: None,
            prototype: None,
            given_back: (0, 0),
        })
    }

    /// Writes the body of a copy declared, and its frame: how many of its
    /// slots are its binders in the program, and how many it has.
    ///
    /// # Panics
    ///
    /// Where its body is written already.
    pub fn write_body(&mut self, copy: Id<Copy>, (parameters, slots): (u32, u32), body: Id<Node>) {
        let copy = &mut self.copies[copy];
        assert!(copy.body.is_none(), "the body of a copy is written once");
        copy.parameters = parameters;
        copy.slots = slots;
        copy.body = Some(body);
    }

    /// Writes the frame of a copy whose body is written: the layout of
    /// each of its slots, in order, and of its result.
    ///
    /// # Panics
    ///
    /// Where the frame has not one layout for each slot, or the pool
    /// would hold more than 2^32.
    pub fn write_frame(
        &mut self,
        copy: Id<Copy>,
        slots: &[Option<Id<Layout>>],
        result: Option<Id<Layout>>,
    ) {
        let first = u32::try_from(self.frames.len()).expect("the pool of frames is full");
        let copy = &mut self.copies[copy];
        assert_eq!(slots.len(), copy.slots as usize, "a layout for each slot");
        copy.frame = Some(first);
        copy.result = result;
        self.frames.extend_from_slice(slots);
    }

    /// The layout of each slot of a copy, in order; none where its frame
    /// is not written.
    #[must_use]
    pub fn frame(&self, copy: Id<Copy>) -> &[Option<Id<Layout>>] {
        let copy = &self.copies[copy];
        match copy.frame {
            Some(first) => &self.frames[first as usize..(first + copy.slots) as usize],
            None => &[],
        }
    }

    /// Writes the parameters a copy whose body is written gives back in
    /// place.
    ///
    /// # Panics
    ///
    /// Where it has some already, or the pool would hold more than 2^32.
    pub fn write_given_back(&mut self, copy: Id<Copy>, given: &[GivenBack]) {
        let first = u32::try_from(self.given_back.len()).expect("the pool of parameters is full");
        let count = u32::try_from(given.len()).expect("the pool of parameters is full");
        let copy = &mut self.copies[copy];
        assert_eq!(
            copy.given_back.1, 0,
            "a copy's parameters given back are written once"
        );
        copy.given_back = (first, count);
        self.given_back.extend_from_slice(given);
    }

    /// The parameters a copy gives back in place, by the field each is
    /// given back in.
    #[must_use]
    pub fn given_back(&self, copy: Id<Copy>) -> &[GivenBack] {
        let (first, count) = self.copies[copy].given_back;
        &self.given_back[first as usize..(first + count) as usize]
    }

    /// Writes the C prototype of a copy used as a value.
    ///
    /// # Panics
    ///
    /// Where it has another already.
    pub fn write_prototype(&mut self, copy: Id<Copy>, prototype: Id<Prototype>) {
        let copy = &mut self.copies[copy];
        assert!(
            copy.prototype.is_none_or(|written| written == prototype),
            "a copy has one prototype"
        );
        copy.prototype = Some(prototype);
    }

    /// A symbol of the root module, whose copy has a prototype written.
    pub fn add_symbol(&mut self, symbol: RootSymbol) {
        self.symbols.push(symbol);
    }

    /// The symbols of the root module, in the order of the roots.
    #[must_use]
    pub fn symbols(&self) -> &[RootSymbol] {
        &self.symbols
    }

    /// A C prototype of a function value with the layouts of its values,
    /// a new entry: whoever writes them makes equal ones one entry.
    pub fn add_prototype(
        &mut self,
        prototype: Prototype,
        layouts: PrototypeLayouts,
    ) -> Id<Prototype> {
        self.prototypes.push((prototype, layouts));
        Id::from_index(self.prototypes.len() - 1)
    }

    #[must_use]
    pub fn prototype(&self, prototype: Id<Prototype>) -> &Prototype {
        &self.prototypes[prototype.index()].0
    }

    /// The layouts of the values of a C prototype of a function value.
    #[must_use]
    pub fn prototype_layouts(&self, prototype: Id<Prototype>) -> &PrototypeLayouts {
        &self.prototypes[prototype.index()].1
    }

    #[must_use]
    pub fn layouts(&self) -> &Layouts {
        &self.layouts
    }

    /// The layouts, to write one.
    pub fn layouts_mut(&mut self) -> &mut Layouts {
        &mut self.layouts
    }

    pub fn node(&mut self, node: Node) -> Id<Node> {
        self.nodes.push(node)
    }

    /// A node reserved for a part the walk has not reached yet.
    pub fn reserve(&mut self) -> Id<Node> {
        self.nodes.push(Node::Unwritten)
    }

    /// Writes a node reserved.
    ///
    /// # Panics
    ///
    /// Where it is written already.
    pub fn write(&mut self, reserved: Id<Node>, node: Node) {
        let slot = &mut self.nodes[reserved];
        assert!(*slot == Node::Unwritten, "a node is written once");
        *slot = node;
    }

    /// A list of the nodes, in order.
    ///
    /// # Panics
    ///
    /// Where the pool would hold more than 2^32 ids.
    pub fn list(&mut self, nodes: &[Id<Node>]) -> List {
        let first = u32::try_from(self.lists.len()).expect("the pool of lists is full");
        let count = u32::try_from(nodes.len()).expect("a list holds fewer than 2^32 nodes");
        self.lists.extend_from_slice(nodes);
        List { first, count }
    }

    pub fn declared_function(&mut self, declared: Declared) -> Id<Declared> {
        self.declared.push(declared)
    }

    pub fn data_symbol(&mut self, data: Data) -> Id<Data> {
        self.data.push(data)
    }

    /// A magnitude of these words, the lowest first.
    ///
    /// # Panics
    ///
    /// Where the pool would hold more than 2^32 words.
    pub fn magnitude(&mut self, words: &[u32]) -> Magnitude {
        let first = u32::try_from(self.words.len()).expect("the pool of words is full");
        let count = u32::try_from(words.len()).expect("a number has fewer than 2^32 words");
        self.words.extend_from_slice(words);
        Magnitude { first, count }
    }

    #[must_use]
    pub fn copy(&self, copy: Id<Copy>) -> &Copy {
        &self.copies[copy]
    }

    /// Each copy with its id, in the order they were declared.
    pub fn each_copy(&self) -> impl Iterator<Item = (Id<Copy>, &Copy)> {
        (0..self.copies.len()).map(|index| {
            let copy = Id::from_index(index);
            (copy, &self.copies[copy])
        })
    }

    #[must_use]
    pub fn read(&self, node: Id<Node>) -> Node {
        self.nodes[node]
    }

    /// The nodes of a list, in order.
    #[must_use]
    pub fn items(&self, list: List) -> &[Id<Node>] {
        &self.lists[list.first as usize..(list.first + list.count) as usize]
    }

    /// Pushes the nodes a node holds: for the address of a data symbol,
    /// the value of a cell of static memory; for a jump, its arguments,
    /// and not the join point or label it goes to, which holds it.
    /// O(the nodes it holds).
    pub fn held(&self, node: Id<Node>, into: &mut Vec<Id<Node>>) {
        match self.read(node) {
            Node::Unwritten
            | Node::Erased
            | Node::Local(_)
            | Node::Number { .. }
            | Node::Code(_) => {}
            Node::Data(data) => into.extend(self.data(data).value),
            Node::Items(list)
            | Node::Tuple(list)
            | Node::Constructed { fields: list, .. }
            | Node::Call {
                arguments: list, ..
            }
            | Node::Jump {
                arguments: list, ..
            }
            | Node::Assume { values: list, .. } => into.extend_from_slice(self.items(list)),
            Node::Repeated { item: one, .. }
            | Node::Field { value: one, .. }
            | Node::FieldAddress { address: one, .. }
            | Node::Bind { value: one, .. }
            | Node::Join { function: one } => into.push(one),
            Node::CallValue {
                function: one,
                arguments: list,
                ..
            }
            | Node::Function {
                parameters: list,
                body: one,
                ..
            }
            | Node::Sequence {
                statements: list,
                result: one,
            }
            | Node::Match {
                scrutinee: one,
                arms: list,
            }
            | Node::Arm {
                fields: list,
                body: one,
                ..
            }
            | Node::Label {
                parameters: list,
                entry: one,
            } => {
                into.push(one);
                into.extend_from_slice(self.items(list));
            }
            Node::Take {
                scrutinee,
                fields,
                others,
                ..
            } => {
                into.push(scrutinee);
                into.extend_from_slice(self.items(fields));
                into.extend_from_slice(self.items(others));
            }
        }
    }

    /// How many declared functions the copies call: their ids are those
    /// below it.
    #[must_use]
    pub fn declared_count(&self) -> usize {
        self.declared.len()
    }

    #[must_use]
    pub fn declared(&self, declared: Id<Declared>) -> &Declared {
        &self.declared[declared]
    }

    /// How many data symbols the copies read: their ids are those below
    /// it.
    #[must_use]
    pub fn data_count(&self) -> usize {
        self.data.len()
    }

    #[must_use]
    pub fn data(&self, data: Id<Data>) -> &Data {
        &self.data[data]
    }

    /// The words of a magnitude, the lowest first.
    #[must_use]
    pub fn words(&self, magnitude: Magnitude) -> &[u32] {
        &self.words[magnitude.first as usize..(magnitude.first + magnitude.count) as usize]
    }
}
