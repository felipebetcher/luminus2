//! What the walk of a build writes (`copies.rs`): the erased copies, as
//! `luminus_copies` holds them, in the same loop that walks them.
//!
//! **Each part carries the node it fills.** A part is pushed with a node
//! reserved for it, and the walk writes that node when it reaches the
//! part; a part pushed with none is walked and written nowhere, as the
//! parts of a form not written yet are.
//!
//! **A variable is found by its place**, the frame that holds it and its
//! position there (`State::place_of`), which the walk gives where it
//! binds it: a slot of the copy's frame where it is in the program,
//! erased where it is not, and known where the checker computed its
//! value, as a key or a `constant`, which is written where it is read.
//!
//! **A sequence is finished last.** Its statements are known where it is
//! met, but whether a value bound to no slot is erased whole, as a call
//! of a tracked function given nothing that runs, is known only once its
//! parts are walked. So a sequence waits until the stack of parts is back
//! to the length it had when the sequence was met, which is when every
//! part it pushed and every part they pushed are walked; then each
//! statement that binds nothing and runs nothing is dropped, and a
//! sequence of no statement is its result. A part held `ghost` or
//! `tracked` where it stands, which is not in the program, is written so:
//! what runs in its parts, then nothing, which is erased whole where
//! nothing runs, as a call of a tracked function or a tuple of tokens.
//! A case waits so too: whether the value it takes apart is erased, as
//! the result of a call that is no code is, is known once it is walked,
//! and a case on a value erased is the one arm it has, or nothing.
//!
//! **A slot keeps its type**, from which the frame of the copy is laid
//! out once its body is written (`demand.rs`).
//!
//! Time: O(1) to place a variable or to find it, and O(the declared
//! functions) to find one. Space: the copies written and their layouts,
//! and for the copy in work the places and the types of its slots and
//! the sequences waiting.

use crate::value::{Frame, Value};
use luminus_copies::{
    Callee, Copies, Crossing, Data, Declared, Layout, Node, Owner, Prototype, PrototypeLayouts,
    Slot, TypeArgument, ValueParameter,
};
use luminus_rules_use_count::replay::compiled::Copy;
use luminus_structures::{Id, Map};
use luminus_terms::Term;

/// A copy waiting to be walked.
#[derive(Clone)]
pub(super) enum Waiting {
    /// A definition at the values of its binders, with its id where a
    /// build writes it.
    Member(Copy, Option<Id<luminus_copies::Copy>>),
    /// A function written in a body, a closure a value the checker
    /// computed carries, with the type it stands at where the walk knows
    /// it, and its id.
    Function(Value, Option<Value>, Id<luminus_copies::Copy>),
}

/// The copies waiting to be walked.
pub(super) type Work = Vec<Waiting>;

/// Where a binder or a name of the copy in work is.
#[derive(Clone, Copy)]
pub(super) enum Placed {
    /// In a slot of the frame, whose type the writing keeps.
    Slot(Slot),
    /// Not in the program at the copy.
    Erased,
    /// A value the checker computed, written where it is read, with its
    /// type where the walk knows it.
    Known(Option<Value>),
    /// A join point or a label, by the statement that binds it.
    Join(Id<Node>),
}

/// A statement of a sequence waiting to be finished.
#[derive(Clone, Copy)]
pub(super) enum Written {
    /// A value that runs, bound to a slot or to none.
    Bind(Option<Slot>, Id<Node>),
    /// A statement written whole: a join point, a label.
    Statement(Id<Node>),
    /// A `Take`, with the value it takes apart and whether it has no
    /// other arm: dropped where that value is erased and it has none, as
    /// nothing of it runs.
    Take {
        take: Id<Node>,
        scrutinee: Id<Node>,
        alone: bool,
    },
    /// A statement the walk does not write yet.
    Unwritten,
}

/// A sequence or a case waiting until the stack of parts is back to
/// `length`, to be written at `node`.
struct Unfinished {
    length: usize,
    node: Id<Node>,
    waits: Waits,
}

/// What waits to be written.
enum Waits {
    Sequence {
        statements: Vec<Written>,
        result: Id<Node>,
    },
    /// A `match`, its arms each an `Arm` with its body: where the value
    /// it takes apart is erased and it has one arm, that arm's body.
    Case {
        scrutinee: Id<Node>,
        arms: Vec<(Id<Node>, Id<Node>)>,
    },
}

/// The copies a build writes, and what the walk of one copy keeps.
#[derive(Default)]
pub(super) struct Writing {
    pub(super) copies: Copies,
    /// Each copy declared, with the copy of the rules it is.
    declared: Vec<(Copy, Option<Term>, Id<luminus_copies::Copy>)>,
    /// Each function written in a body declared a copy, by its closure.
    functions_written: Vec<(Value, Id<luminus_copies::Copy>)>,
    /// Each declared function; its member is that of the declared
    /// function of its id.
    functions: Vec<Id<Declared>>,
    /// Each C prototype of a function value written, by its shape.
    // tidy(table): no answer: the entry each prototype has, so that equal ones are one
    prototypes: Map<(Prototype, PrototypeLayouts), Id<Prototype>>,
    /// Of the copy in work: where each binder and name is.
    // tidy(table): no answer: each place the walk of one copy gave, kept until the next copy
    places: Map<(Frame, u32), Placed>,
    /// Of the copy in work: the slot of each binder in one, by the
    /// variable it is, which a fact names (`facts.rs`).
    // tidy(table): no answer: each binder the walk of one copy gave a slot, kept until the next copy
    locals: Map<crate::value::Local, Slot>,
    /// Of the copy in work: the node of the function of each join point
    /// and label, which runs in the copy's frame, where any other
    /// function written in a body is code of its own.
    // tidy(table): no answer: each join the walk of one copy met, kept until the next copy
    joins: luminus_structures::Set<Id<Node>>,
    /// Of the copy in work: the type of each slot of its frame so far.
    slots: Vec<Value>,
    /// Of the copy in work: the code each slot is of, by its number: the
    /// copy is zero, and each function written in a body that is code of
    /// its own the next.
    slot_codes: Vec<u32>,
    /// Of the copy in work: the functions written in a body whose bodies
    /// are walked, innermost last, each with the length of the stack of
    /// parts where its body was pushed and its number.
    codes: Vec<(usize, u32)>,
    /// Of the copy in work: the number of the last code begun.
    code_count: u32,
    /// Of the copy in work: the sequences waiting, innermost last.
    unfinished: Vec<Unfinished>,
    /// Of the copy in work: whether it is a function written in a body,
    /// whose environment holds values the checker computed.
    in_function: bool,
}

/// The layouts a declared function crosses with at an instance: of each
/// parameter of its prototype, and of its result.
type CrossingLayouts = (Vec<Option<Id<Layout>>>, Option<Id<Layout>>);

impl Writing {
    /// The copies declared so far, each with its id.
    pub(super) fn declared_copies(&self) -> &[(Copy, Option<Term>, Id<luminus_copies::Copy>)] {
        &self.declared
    }

    /// A copy declared, its body to be written when the walk reaches it.
    pub(super) fn declare(
        &mut self,
        (copy, key): (Copy, Option<Term>),
        owner: Owner,
    ) -> Id<luminus_copies::Copy> {
        let id = self.copies.declare_copy(Some(owner));
        self.declared.push((copy, key, id));
        id
    }

    /// The declared function of that member at that prototype, one for
    /// each. O(the declared functions).
    pub(super) fn function(
        &mut self,
        owner: Owner,
        crossing: Option<Crossing>,
        (keys, types, values, (parameters, result)): (
            Vec<u32>,
            Vec<TypeArgument>,
            Vec<ValueParameter>,
            CrossingLayouts,
        ),
    ) -> Callee {
        let found = self.functions.iter().find(|&&id| {
            let declared = self.copies.declared(id);
            declared.crossing == crossing
                && declared.keys == keys
                && declared.types == types
                && declared.values == values
                && declared.parameters == parameters
                && declared.result == result
                && same_member(&declared.owner, &owner)
        });
        if let Some(&id) = found {
            return Callee::Declared(id);
        }
        let id = self.copies.declared_function(Declared {
            owner,
            crossing,
            keys,
            types,
            values,
            parameters,
            result,
        });
        self.functions.push(id);
        Callee::Declared(id)
    }

    /// The entry of a C prototype of a function value with the layouts
    /// of its values: one for each shape. O(the prototype).
    pub(super) fn prototype(
        &mut self,
        prototype: Prototype,
        layouts: PrototypeLayouts,
    ) -> Id<Prototype> {
        let key = (prototype, layouts);
        if let Some(&id) = self.prototypes.get(&key) {
            return id;
        }
        let id = self.copies.add_prototype(key.0.clone(), key.1.clone());
        self.prototypes.insert(key, id);
        id
    }

    /// The data symbol of a member, where it is declared. O(the data
    /// symbols).
    pub(super) fn data_of(&self, owner: &Owner) -> Option<Id<Data>> {
        (0..self.copies.data_count())
            .map(Id::from_index)
            .find(|&data| same_member(&self.copies.data(data).owner, owner))
    }

    pub(super) fn declare_data(&mut self, data: Data) -> Id<Data> {
        self.copies.data_symbol(data)
    }

    /// The functions written in a body declared so far, each with its
    /// id.
    pub(super) fn functions_written(&self) -> &[(Value, Id<luminus_copies::Copy>)] {
        &self.functions_written
    }

    /// A function written in a body declared a copy of no member.
    pub(super) fn declare_function(&mut self, closure: Value) -> Id<luminus_copies::Copy> {
        let id = self.copies.declare_copy(None);
        self.functions_written.push((closure, id));
        id
    }

    /// Starts the walk of a copy: no place and no slot yet. In a function
    /// written in a body, a variable of its environment is a value the
    /// checker computed.
    pub(super) fn begin_copy(&mut self, in_function: bool) {
        self.places = Map::new();
        self.locals = Map::new();
        self.joins = luminus_structures::Set::new();
        self.slots.clear();
        self.slot_codes.clear();
        self.codes.clear();
        self.code_count = 0;
        self.unfinished.clear();
        self.in_function = in_function;
    }

    /// Where a variable no binder of the copy placed is: in a function
    /// written in a body, a value of its environment; elsewhere, nowhere
    /// the walk writes.
    pub(super) fn outside(&self) -> Option<Placed> {
        self.in_function.then_some(Placed::Known(None))
    }

    /// The place of a binder held so at the copy, with its type: a new
    /// slot where it is in the program, erased where it is not.
    pub(super) fn held(
        &mut self,
        held: luminus_rules_conversion::class::Held,
        type_: Value,
    ) -> Placed {
        use luminus_rules_conversion::class::Held;
        match held {
            Held::Linear | Held::Free => Placed::Slot(self.slot(type_)),
            Held::Ghost | Held::Tracked => Placed::Erased,
        }
    }

    /// The node a binder placed so stands for in a list of binders or of
    /// fields: its slot, or erased.
    pub(super) fn binder_node(&mut self, placed: Placed) -> Id<Node> {
        self.copies.node(match placed {
            Placed::Slot(slot) => Node::Local(slot),
            Placed::Erased | Placed::Known(_) | Placed::Join(_) => Node::Erased,
        })
    }

    /// The next slot of the copy's frame, of this type.
    ///
    /// # Panics
    ///
    /// Where a frame would have more than 2^32 slots.
    pub(super) fn slot(&mut self, type_: Value) -> Slot {
        let slot =
            Slot(u32::try_from(self.slots.len()).expect("a frame has fewer than 2^32 slots"));
        self.slots.push(type_);
        self.slot_codes.push(self.code());
        slot
    }

    /// How many slots the copy's frame has so far.
    pub(super) fn slots(&self) -> u32 {
        self.slots.len() as u32
    }

    /// The type of a slot of the copy's frame.
    pub(super) fn slot_type(&self, slot: Slot) -> Value {
        self.slots[slot.0 as usize]
    }

    /// The type of each slot of the copy's frame, in order.
    pub(super) fn slot_types(&self) -> &[Value] {
        &self.slots
    }

    pub(super) fn place(&mut self, frame: Frame, position: u32, placed: Placed) {
        self.places.insert((frame, position), placed);
    }

    /// Notes the variable a binder placed so is, where it is in a slot.
    pub(super) fn binder_is(&mut self, local: crate::value::Local, placed: Placed) {
        if let Placed::Slot(slot) = placed {
            self.locals.insert(local, slot);
        }
    }

    /// The slot of a binder of the copy in work, by the variable it is.
    pub(super) fn slot_of(&self, local: crate::value::Local) -> Option<Slot> {
        self.locals.get(&local).copied()
    }

    /// Notes the node of the function of a join point or a label.
    pub(super) fn join_function(&mut self, function: Id<Node>) {
        self.joins.insert(function);
    }

    /// Whether a node is the function of a join point or a label, which
    /// runs in the copy's frame and reads its slots.
    pub(super) fn in_frame(&self, function: Id<Node>) -> bool {
        self.joins.contains(&function)
    }

    /// Begins a function written in a body that is code of its own, whose
    /// body is pushed where the stack of parts has `length` parts: it
    /// ends when the stack is back to that length.
    pub(super) fn enter_code(&mut self, length: usize) {
        self.code_count += 1;
        self.codes.push((length, self.code_count));
    }

    /// The number of the code in work.
    fn code(&self) -> u32 {
        self.codes.last().map_or(0, |&(_, code)| code)
    }

    /// Whether the code in work reads a slot: one of its own.
    pub(super) fn reads(&self, slot: Slot) -> bool {
        self.slot_codes[slot.0 as usize] == self.code()
    }

    /// Whether a copy is a symbol of the root module. O(the symbols).
    pub(super) fn is_symbol(&self, copy: Id<luminus_copies::Copy>) -> bool {
        self.copies
            .symbols()
            .iter()
            .any(|symbol| symbol.copy == copy)
    }

    pub(super) fn placed(&self, frame: Frame, position: u32) -> Option<Placed> {
        self.places.get(&(frame, position)).copied()
    }

    /// A sequence met where the stack of parts had `length` parts, to be
    /// finished when it has that many again.
    pub(super) fn wait(
        &mut self,
        length: usize,
        node: Id<Node>,
        statements: Vec<Written>,
        result: Id<Node>,
    ) {
        let waits = Waits::Sequence { statements, result };
        self.unfinished.push(Unfinished {
            length,
            node,
            waits,
        });
    }

    /// A `match` met where the stack of parts had `length` parts, to be
    /// written when it has that many again.
    pub(super) fn wait_case(
        &mut self,
        length: usize,
        node: Id<Node>,
        scrutinee: Id<Node>,
        arms: Vec<(Id<Node>, Id<Node>)>,
    ) {
        let waits = Waits::Case { scrutinee, arms };
        self.unfinished.push(Unfinished {
            length,
            node,
            waits,
        });
    }

    /// Whether a node runs nothing: erased, a slot, a number, the code of
    /// a function, the address of a data symbol, or a value built of those. O(the nodes it holds).
    // tidy(ends): each node it holds is pushed once, and a node holds only nodes written before it
    fn runs_nothing(&self, node: Id<Node>) -> bool {
        let mut waiting = vec![node];
        while let Some(node) = waiting.pop() {
            match self.copies.read(node) {
                Node::Erased
                | Node::Local(_)
                | Node::Number { .. }
                | Node::Code(_)
                | Node::Data(_) => {}
                Node::Items(list) | Node::Tuple(list) | Node::Constructed { fields: list, .. } => {
                    waiting.extend_from_slice(self.copies.items(list));
                }
                Node::Repeated { item: value, .. } | Node::Field { value, .. } => {
                    waiting.push(value);
                }
                Node::Unwritten
                | Node::FieldAddress { .. }
                | Node::Call { .. }
                | Node::CallValue { .. }
                | Node::Function { .. }
                | Node::Sequence { .. }
                | Node::Bind { .. }
                | Node::Match { .. }
                | Node::Arm { .. }
                | Node::Take { .. }
                | Node::Join { .. }
                | Node::Label { .. }
                | Node::Jump { .. }
                | Node::Assume { .. } => return false,
            }
        }
        true
    }

    /// Writes at `node` a part that is not in the program at the copy,
    /// given the nodes of its parts that are walked: what runs in them,
    /// then nothing. Erased whole where nothing runs.
    pub(super) fn erased_after(&mut self, length: usize, node: Id<Node>, parts: &[Id<Node>]) {
        let statements = parts
            .iter()
            .map(|&part| Written::Bind(None, part))
            .collect();
        let result = self.copies.node(Node::Erased);
        self.wait(length, node, statements, result);
    }

    /// Finishes each sequence waiting for a stack of `length` parts, or
    /// of fewer, innermost first.
    pub(super) fn finish(&mut self, length: usize) {
        while self.codes.last().is_some_and(|&(at, _)| at >= length) {
            self.codes.pop();
        }
        while let Some(last) = self.unfinished.last()
            && last.length >= length
        {
            let Some(unfinished) = self.unfinished.pop() else {
                return;
            };
            let (statements_written, result) = match unfinished.waits {
                Waits::Sequence { statements, result } => (statements, result),
                Waits::Case { scrutinee, arms } => {
                    let erased = self.copies.read(scrutinee) == Node::Erased;
                    let node = match &arms[..] {
                        &[(_, body)] if erased => self.copies.read(body),
                        _ => {
                            let arms: Vec<Id<Node>> = arms.iter().map(|&(arm, _)| arm).collect();
                            Node::Match {
                                scrutinee,
                                arms: self.copies.list(&arms),
                            }
                        }
                    };
                    self.copies.write(unfinished.node, node);
                    continue;
                }
            };
            let mut statements = Vec::with_capacity(statements_written.len());
            for statement in statements_written {
                statements.push(match statement {
                    Written::Bind(None, value) if self.runs_nothing(value) => continue,
                    Written::Bind(slot, value) => self.copies.node(Node::Bind { slot, value }),
                    Written::Take {
                        scrutinee,
                        alone: true,
                        ..
                    } if self.copies.read(scrutinee) == Node::Erased => continue,
                    Written::Take { take, .. } => take,
                    Written::Statement(statement) => statement,
                    Written::Unwritten => self.copies.node(Node::Unwritten),
                });
            }
            // A sequence whose last statement binds the variable it gives
            // gives the value: nothing else reads the variable, so the
            // value is made where the sequence's goes.
            let mut result = result;
            if let Some(&last) = statements.last()
                && let Node::Bind {
                    slot: Some(slot),
                    value,
                } = self.copies.read(last)
                && self.copies.read(result) == Node::Local(slot)
            {
                statements.pop();
                result = value;
            }
            let node = match statements.is_empty() {
                true => self.copies.read(result),
                false => Node::Sequence {
                    statements: self.copies.list(&statements),
                    result,
                },
            };
            self.copies.write(unfinished.node, node);
        }
    }
}

/// Whether two owners are one member. A member is its block and its place
/// there: a block may be read under several sources in one check. O(1).
fn same_member(one: &Owner, other: &Owner) -> bool {
    let same_block = match (&one.block, &other.block) {
        (Some(one), Some(other)) => std::sync::Arc::ptr_eq(one, other),
        (None, None) => true,
        _ => false,
    };
    one.member == other.member && same_block
}
