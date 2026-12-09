//! The congruence closure of decided equality (`language/proofs.md`,
//! Decided equality), with constructors injective and disjoint, and the
//! explanation of what it found as steps a term is written from.
//!
//! It reads no term. The reader (`luminus_checker_theories`, `equality/`)
//! interns each side of each equation as nodes: a leaf, or a head applied
//! to nodes. A head says, for each of its arguments, whether congruence
//! is taken there (`Compared`), whether the argument is a proposition and
//! told nothing by (`Skipped`), or whether a type reads it and two calls
//! are one only where it is the same node (`Fixed`); and whether it is a
//! constructor, of which type and number, with the positions that are
//! its fields and those of them taken apart.
//!
//! **The closure** is that of Nieuwenhuis and Oliveras ("Fast congruence
//! closure and extensions", Information and Computation 205(4), 2007,
//! sections 3 and 4) over heads of any arity: each node knows its class,
//! a class its members, the calls that have an argument in it at a
//! compared position (its uses) and a constructor node it holds. A table
//! keyed by a head and the classes of its compared arguments finds two
//! calls that become one. Two classes are merged by moving the smaller
//! into the larger, so a node moves O(log n) times and its class is read
//! in O(1). Two constructors that meet in one class are taken apart
//! (`Field`), or are a contradiction where they are two constructors of
//! one type (`Disjoint`). A node said to be no value of a constructor,
//! as the hypotheses of a default branch say of its scrutinee, is a
//! contradiction where its class holds a call of that constructor
//! (`Excluded`).
//!
//! **The proof forest.** Each merge adds an edge between the two nodes
//! it was asked of, labelled with why: an equation given, the congruence
//! of two calls, or a field of two constructors. The tree of the node
//! asked is turned to have it as its root first, so the forest stays a
//! forest. Two nodes of one class are joined by the path through their
//! nearest common ancestor; an edge is explained by the reasons it holds,
//! each older than it, so the explanation ends.
//!
//! **The explanation** is a flat array of steps, each proving one node
//! equal to another and naming earlier steps by their place: a given
//! equation, its symmetry, a transitivity, a congruence with a step for
//! each argument that differs, and a field of an equation of two calls of
//! one constructor. A pair is proved once and named after. The walk is a
//! loop over a stack of pairs: a pair is assembled once every pair its
//! edges need is proved.
//!
//! **The cycle.** A class that holds, under constructors at compared
//! fields, a node of itself is a contradiction: no value is its own part
//! (Cockx, Devriese and Piessens, "Unifiers as equivalences", ICFP 2016,
//! the cycle rule). It is found by a walk of the classes along those
//! fields once nothing is left to merge, and proved as a node equal to a
//! term built over it, which the reader refutes as the rules'
//! unification does.
//!
//! **Numbers.** Two arguments at a compared position whose type is a
//! number, or is read as one through a view, are equal where the
//! arithmetic decides it. The closure says
//! which pairs would make two calls one (`numbers_asked`), and the reader
//! gives back those it decided as equations.
//!
//! **Casts.** At a cast position, whose binder's type reads an earlier
//! compared binder, two calls are one where the argument of the one cast
//! to the type of the other is equal to the other's. The closure says
//! which pairs of calls agree but there (`casts_asked`), the reader gives
//! what each cast is read as (`cast_congruence`), and the two are made
//! one where those meet, explained as a congruence whose step at a cast
//! position proves the cast equal to the other argument. A cast that
//! computes is the node of what it computes to; one of a call that waits
//! is the call at the arguments of the second type where its result
//! reads them, and meets the other argument where it is in its class and
//! those arguments are each in one class (`CastNode::Call`,
//! `By::CastOfCall`).
//!
//! Time: O(n log n) for the merges, n the nodes, beside the table; the
//! explanation O(the steps it writes), each pair once; the cycle O(n).
//! A budget of merges only refuses (`Closed::Stopped`). Space: O(n).

use luminus_structures::Map;
use luminus_terms::ConstructorNumber;

/// A node: a leaf or a head applied to nodes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Node(pub u32);

/// A head of a call, as the reader numbers them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Head(pub u32);

/// What congruence does at one argument of a head.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Position {
    /// Two calls are one where the arguments here are equal; `number`
    /// where the arithmetic decides that two of them are: its type is a
    /// number, or is read as one through a view.
    Compared { number: bool },
    /// A proposition no type reads: two calls are one whatever stands here.
    Skipped,
    /// A type reads it: two calls are one only where it is the same node.
    Fixed,
    /// Its binder's type reads the earlier positions `reads`, which are
    /// not fixed: where the arguments there are the same nodes in two
    /// calls, the arguments here are of one type and compared; where they
    /// are not, two calls are one where the argument of the one, cast to
    /// the type of the other, is equal to the other's (`casts_asked`,
    /// `cast_congruence`).
    Cast { reads: Vec<u32> },
}

/// A head that is a constructor.
#[derive(Clone, Debug)]
pub struct Constructor {
    /// Its type, as the reader numbers types: two constructors of one
    /// type are disjoint.
    pub of: u32,
    pub number: ConstructorNumber,
    /// The positions of its fields, its parameters being the others.
    pub fields: Vec<bool>,
    /// The fields an equation of two calls of it gives the equation of.
    pub taken_apart: Vec<bool>,
}

/// What a head is.
#[derive(Clone, Debug)]
pub struct HeadForm {
    pub positions: Vec<Position>,
    pub constructor: Option<Constructor>,
}

/// Why two nodes were merged.
#[derive(Clone, Copy, Debug)]
enum Edge {
    /// The equation given in that place.
    Given(u32),
    /// Two calls of one head whose arguments are equal: the two nodes of
    /// the edge.
    Congruence,
    /// The field at a position of two calls of one constructor.
    Field(Node, Node, u32),
    /// Two calls of one head equal at their compared positions, and at
    /// each cast position the argument of the first cast to the type of
    /// the second is equal to the second's: the congruence given in that
    /// place.
    Cast(u32),
}

#[derive(Clone, Debug)]
enum Shape {
    Leaf,
    Apply { head: Head, start: u32, count: u32 },
}

/// A contradiction the closure found.
#[derive(Clone, Debug)]
pub enum Conflict {
    /// Two constructors of one type in one class.
    Disjoint(Node, Node),
    /// The two sides of the difference given in that place are in one
    /// class.
    Differs(u32),
    /// The node of the exclusion given in that place is in one class with
    /// a call of the constructor it excludes: that call.
    Excluded(u32, Node),
    /// A class that holds a node of itself under constructors: each
    /// constructor node of the cycle with the position of its field that
    /// goes on, the first in the class the last field leads back to.
    Cycle(Vec<(Node, u32)>),
}

/// What the argument of one call at a cast position is read as, cast to
/// the type of the other's there (`cast_congruence`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CastNode {
    /// The cast computes: the node of what it computes to.
    Computed(Node),
    /// The argument is a call and its cast waits: the call of the same
    /// head at the arguments the second type holds at the positions the
    /// result's type reads, the others the same nodes. The cast is that
    /// call where the closure makes the arguments at those positions one
    /// (`language/proofs.md`, Decided equality: `cast(R(a), R(b), e,
    /// f(a))` and `f(b)` are equal where `a` and `b` are).
    Call(Node),
}

/// A congruence of two calls whose cast positions differ: the two calls,
/// each cast position with what the argument of `left` cast to the type
/// of `right`'s is read as, and whether it is made.
#[derive(Clone, Debug)]
struct CastCongruence {
    left: Node,
    right: Node,
    casts: Vec<(u32, CastNode)>,
    made: bool,
}

/// What closing found.
#[derive(Clone, Debug)]
pub enum Closed {
    /// Nothing contradicts.
    Consistent,
    Contradiction(Conflict),
    /// The budget of merges was spent: nothing is known.
    Stopped,
}

/// How a step proves its left node equal to its right node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum By {
    /// The equation given in that place, as it is stated.
    Given(u32),
    /// The step in that place, the other way round.
    Symmetry(u32),
    /// The two steps, the right of the first being the left of the second.
    Transitivity(u32, u32),
    /// The two sides are one head applied; for each position where their
    /// arguments are two nodes, the step that proves them equal, in order.
    /// At a cast position, the step proves the argument of the left side
    /// cast to the type of the right equal to the right's.
    /// It names at least one such step: two calls that are one head at the
    /// same node at each other position are `Converts`.
    Congruence(Vec<(u32, u32)>),
    /// The two sides are one head applied to the same node at every
    /// position but those skipped, where a proposition stands: the two
    /// convert, since two proofs of one proposition are one.
    Converts,
    /// The two sides are the arguments at `position` of the two sides of
    /// the step, two calls of one constructor.
    Field { step: u32, position: u32 },
    /// The left side, a call, cast to the type of the right is equal to
    /// the right (`CastNode::Call`): it is `call`, the same head at other
    /// arguments at positions the result's type reads, by the step in
    /// each place of `fixed` that proves the arguments there equal, with
    /// its position; and `call` is the right side, or is proved equal to
    /// it by the step `then`. The two sides are of two types: only a
    /// congruence names it, at a cast position.
    CastOfCall {
        call: Node,
        fixed: Vec<(u32, u32)>,
        then: Option<u32>,
    },
}

/// A step: `left` is equal to `right`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub left: Node,
    pub right: Node,
    pub by: By,
}

/// The closure of a set of equations.
pub struct Closure {
    heads: Vec<HeadForm>,
    shapes: Vec<Shape>,
    arguments: Vec<Node>,
    interned: Map<Vec<u32>, Node>,
    /// The class of each node, the node that names it.
    class: Vec<Node>,
    /// The members of each class, read where the node is its name.
    members: Vec<Vec<Node>>,
    /// The calls with an argument in the class at a compared position.
    uses: Vec<Vec<Node>>,
    /// A constructor node of the class.
    constructor: Vec<Option<Node>>,
    /// The table of signatures: a head and the classes of its compared
    /// arguments and the nodes of its fixed ones.
    signatures: Map<Vec<u32>, Node>,
    forest: Vec<Option<(Node, Edge)>>,
    given: Vec<(Node, Node)>,
    differences: Vec<(Node, Node)>,
    /// Each node with the type and the number of a constructor it is no
    /// value of.
    exclusions: Vec<(Node, u32, ConstructorNumber)>,
    pending: Vec<(Node, Node, Edge)>,
    /// The congruences of two calls whose cast positions differ, given
    /// with the node of each argument cast.
    casts: Vec<CastCongruence>,
    /// How many nodes have entered the table: those interned since enter
    /// it at the next close.
    closed: usize,
    conflict: Option<Conflict>,
    merges: u64,
}

impl Default for Closure {
    fn default() -> Self {
        Self::new()
    }
}

impl Closure {
    #[must_use]
    pub fn new() -> Self {
        Self {
            heads: Vec::new(),
            shapes: Vec::new(),
            arguments: Vec::new(),
            interned: Map::default(),
            class: Vec::new(),
            members: Vec::new(),
            uses: Vec::new(),
            constructor: Vec::new(),
            signatures: Map::default(),
            forest: Vec::new(),
            given: Vec::new(),
            differences: Vec::new(),
            exclusions: Vec::new(),
            pending: Vec::new(),
            casts: Vec::new(),
            closed: 0,
            conflict: None,
            merges: 0,
        }
    }

    /// A new head.
    pub fn head(&mut self, form: HeadForm) -> Head {
        self.heads.push(form);
        Head(self.heads.len() as u32 - 1)
    }

    /// What a head is.
    #[must_use]
    pub fn head_form(&self, head: Head) -> &HeadForm {
        &self.heads[head.0 as usize]
    }

    /// A new leaf. The reader makes one leaf for values it tells apart.
    pub fn leaf(&mut self) -> Node {
        self.push(Shape::Leaf)
    }

    /// A head applied to nodes, one node for one head at the same nodes.
    ///
    /// # Panics
    ///
    /// Where the arguments are not as many as the positions of the head.
    pub fn apply(&mut self, head: Head, arguments: &[Node]) -> Node {
        assert_eq!(
            arguments.len(),
            self.heads[head.0 as usize].positions.len(),
            "a head is applied to as many nodes as it has positions"
        );
        let key: Vec<u32> = std::iter::once(head.0)
            .chain(arguments.iter().map(|node| node.0))
            .collect();
        if let Some(&node) = self.interned.get(&key) {
            return node;
        }
        let start = self.arguments.len() as u32;
        self.arguments.extend_from_slice(arguments);
        let node = self.push(Shape::Apply {
            head,
            start,
            count: arguments.len() as u32,
        });
        self.interned.insert(key, node);
        node
    }

    /// A node the closure holds equal to a head applied to nodes, found
    /// without making one: a call of the head whose arguments are of the
    /// same classes, read in the table of signatures as it stood when the
    /// closure last closed. None where it has none, which says nothing.
    /// O(the arguments).
    #[must_use]
    pub fn congruent_call(&self, head: Head, arguments: &[Node]) -> Option<Node> {
        let form = &self.heads[head.0 as usize];
        if form.positions.len() != arguments.len() {
            return None;
        }
        let mut key = Vec::with_capacity(arguments.len() + 1);
        key.push(head.0);
        for (position, argument) in form.positions.iter().zip(arguments) {
            match position {
                Position::Compared { .. } => key.push(self.class[argument.0 as usize].0),
                Position::Fixed => key.push(argument.0),
                Position::Cast { reads } => {
                    key.push(self.class[argument.0 as usize].0);
                    key.extend(reads.iter().map(|&at| arguments[at as usize].0));
                }
                Position::Skipped => {}
            }
        }
        self.signatures.get(&key).copied()
    }

    /// The head and the arguments of a node; none for a leaf.
    #[must_use]
    pub fn applied(&self, node: Node) -> Option<(Head, &[Node])> {
        match self.shapes[node.0 as usize] {
            Shape::Leaf => None,
            Shape::Apply { head, start, count } => Some((
                head,
                &self.arguments[start as usize..(start + count) as usize],
            )),
        }
    }

    fn push(&mut self, shape: Shape) -> Node {
        let node = Node(self.shapes.len() as u32);
        self.shapes.push(shape);
        self.class.push(node);
        self.members.push(vec![node]);
        self.uses.push(Vec::new());
        self.constructor.push(None);
        self.forest.push(None);
        node
    }

    /// Gives an equation, `left == right`, in the next place.
    pub fn equation(&mut self, left: Node, right: Node) -> u32 {
        self.given.push((left, right));
        let place = self.given.len() as u32 - 1;
        self.pending.push((left, right, Edge::Given(place)));
        place
    }

    /// Gives a difference, `left != right`, in the next place.
    pub fn difference(&mut self, left: Node, right: Node) -> u32 {
        self.differences.push((left, right));
        self.differences.len() as u32 - 1
    }

    /// Gives an exclusion, that `node` is no value of the constructor of
    /// that number of the type `of`, in the next place.
    pub fn excluded(&mut self, node: Node, of: u32, number: ConstructorNumber) -> u32 {
        self.exclusions.push((node, of, number));
        self.exclusions.len() as u32 - 1
    }

    /// The node of the exclusion given in a place.
    #[must_use]
    pub fn exclusion_given(&self, place: u32) -> Node {
        self.exclusions[place as usize].0
    }

    /// The equation given in a place.
    #[must_use]
    pub fn given(&self, place: u32) -> (Node, Node) {
        self.given[place as usize]
    }

    /// How many equations were given.
    #[must_use]
    pub fn given_count(&self) -> u32 {
        self.given.len() as u32
    }

    /// The node that names the class of a node: two nodes of one class
    /// give one name, until a merge.
    #[must_use]
    pub fn class_name(&self, node: Node) -> Node {
        self.class[node.0 as usize]
    }

    /// A node of the class of a node that is a call of a constructor,
    /// where the class holds one.
    #[must_use]
    pub fn constructor_in(&self, node: Node) -> Option<Node> {
        self.constructor[self.class[node.0 as usize].0 as usize]
    }

    /// The difference given in a place.
    #[must_use]
    pub fn difference_given(&self, place: u32) -> (Node, Node) {
        self.differences[place as usize]
    }

    /// The nodes of the class of a node.
    #[must_use]
    pub fn class_of(&self, node: Node) -> &[Node] {
        &self.members[self.class[node.0 as usize].0 as usize]
    }

    /// Whether two nodes are in one class.
    #[must_use]
    pub fn equal(&self, left: Node, right: Node) -> bool {
        self.class[left.0 as usize] == self.class[right.0 as usize]
    }

    /// Closes the nodes and the equations given so far, with at most
    /// `budget` merges in all. A contradiction found once stays.
    // tidy(ends): each merge joins two classes, so the pairs end; and at most `budget` merges
    pub fn close(&mut self, budget: u64) -> Closed {
        // The nodes interned since the last close enter the table.
        while self.closed < self.shapes.len() {
            let node = Node(self.closed as u32);
            self.closed += 1;
            self.enter(node);
        }
        loop {
            while let Some((left, right, edge)) = self.pending.pop() {
                if self.conflict.is_some() {
                    break;
                }
                if self.equal(left, right) {
                    continue;
                }
                if self.merges >= budget {
                    // The merge is not made: it is asked again.
                    self.pending.push((left, right, edge));
                    return Closed::Stopped;
                }
                self.merges += 1;
                self.merge(left, right, edge);
            }
            if self.conflict.is_some() || !self.casts_hold() {
                break;
            }
        }
        if let Some(conflict) = &self.conflict {
            return Closed::Contradiction(conflict.clone());
        }
        for (place, &(left, right)) in self.differences.iter().enumerate() {
            if self.equal(left, right) {
                self.conflict = Some(Conflict::Differs(place as u32));
                return Closed::Contradiction(Conflict::Differs(place as u32));
            }
        }
        for (place, &(node, of, number)) in self.exclusions.iter().enumerate() {
            let class = self.class[node.0 as usize];
            let Some(call) = self.constructor[class.0 as usize] else {
                continue;
            };
            let excluded = self.applied(call).and_then(|(head, _)| {
                self.heads[head.0 as usize]
                    .constructor
                    .as_ref()
                    .map(|constructor| constructor.of == of && constructor.number == number)
            });
            if excluded == Some(true) {
                let conflict = Conflict::Excluded(place as u32, call);
                self.conflict = Some(conflict.clone());
                return Closed::Contradiction(conflict);
            }
        }
        if let Some(cycle) = self.cycle() {
            self.conflict = Some(Conflict::Cycle(cycle.clone()));
            return Closed::Contradiction(Conflict::Cycle(cycle));
        }
        Closed::Consistent
    }

    /// A node new to the table: its signature, its uses and the
    /// constructor of its class.
    fn enter(&mut self, node: Node) {
        let Some((head, arguments)) = self.applied(node) else {
            return;
        };
        let arguments = arguments.to_vec();
        let form = &self.heads[head.0 as usize];
        let is_constructor = form.constructor.is_some();
        for (position, argument) in form.positions.iter().zip(&arguments) {
            if matches!(position, Position::Compared { .. } | Position::Cast { .. }) {
                let class = self.class[argument.0 as usize];
                self.uses[class.0 as usize].push(node);
            }
        }
        if is_constructor {
            let class = self.class[node.0 as usize];
            match self.constructor[class.0 as usize] {
                None => self.constructor[class.0 as usize] = Some(node),
                Some(other) => self.constructors_meet(other, node),
            }
        }
        self.signed(node);
    }

    /// The signature of a call, read with the classes as they are.
    fn signature(&self, node: Node) -> Vec<u32> {
        let (head, arguments) = self.applied(node).expect("a call");
        let form = &self.heads[head.0 as usize];
        let mut key = Vec::with_capacity(arguments.len() + 1);
        key.push(head.0);
        for (position, argument) in form.positions.iter().zip(arguments) {
            match position {
                Position::Compared { .. } => key.push(self.class[argument.0 as usize].0),
                Position::Fixed => key.push(argument.0),
                // Compared where what its type reads is the same.
                Position::Cast { reads } => {
                    key.push(self.class[argument.0 as usize].0);
                    key.extend(reads.iter().map(|&at| arguments[at as usize].0));
                }
                Position::Skipped => {}
            }
        }
        key
    }

    /// Puts a call in the table, or asks its merge with the call that has
    /// its signature.
    fn signed(&mut self, node: Node) {
        let key = self.signature(node);
        match self.signatures.get(&key) {
            Some(&other) if other != node => {
                if !self.equal(node, other) {
                    self.pending.push((node, other, Edge::Congruence));
                }
            }
            Some(_) => {}
            None => {
                self.signatures.insert(key, node);
            }
        }
    }

    /// Two constructor nodes in one class: taken apart, or a
    /// contradiction.
    fn constructors_meet(&mut self, one: Node, other: Node) {
        let (Some((one_head, one_arguments)), Some((other_head, other_arguments))) =
            (self.applied(one), self.applied(other))
        else {
            return;
        };
        let (Some(one_form), Some(other_form)) = (
            &self.heads[one_head.0 as usize].constructor,
            &self.heads[other_head.0 as usize].constructor,
        ) else {
            return;
        };
        if one_form.of != other_form.of {
            return;
        }
        if one_form.number != other_form.number {
            if self.conflict.is_none() {
                self.conflict = Some(Conflict::Disjoint(one, other));
            }
            return;
        }
        if one_head != other_head {
            return;
        }
        let mut asked = Vec::new();
        for (position, apart) in one_form.taken_apart.iter().enumerate() {
            if *apart && one_arguments[position] != other_arguments[position] {
                asked.push((
                    one_arguments[position],
                    other_arguments[position],
                    Edge::Field(one, other, position as u32),
                ));
            }
        }
        self.pending.extend(asked);
    }

    /// Merges the classes of two nodes, for a reason.
    fn merge(&mut self, left: Node, right: Node, edge: Edge) {
        // The forest: `left` becomes the root of its tree, then hangs
        // under `right`.
        self.turn_to_root(left);
        self.forest[left.0 as usize] = Some((right, edge));
        let (left_class, right_class) = (self.class[left.0 as usize], self.class[right.0 as usize]);
        let (small, large) = if self.members[left_class.0 as usize].len()
            > self.members[right_class.0 as usize].len()
        {
            (right_class, left_class)
        } else {
            (left_class, right_class)
        };
        let moved = std::mem::take(&mut self.members[small.0 as usize]);
        for &node in &moved {
            self.class[node.0 as usize] = large;
        }
        self.members[large.0 as usize].extend(moved);
        match (
            self.constructor[small.0 as usize],
            self.constructor[large.0 as usize],
        ) {
            (Some(one), Some(other)) => self.constructors_meet(one, other),
            (Some(one), None) => self.constructor[large.0 as usize] = Some(one),
            _ => {}
        }
        let uses = std::mem::take(&mut self.uses[small.0 as usize]);
        for &call in &uses {
            self.signed(call);
        }
        self.uses[large.0 as usize].extend(uses);
    }

    /// Turns the tree of a node so that the node is its root: the edges
    /// on its path to the root are reversed. O(the path).
    fn turn_to_root(&mut self, node: Node) {
        let mut previous: Option<(Node, Edge)> = None;
        let mut at = node;
        loop {
            let up = self.forest[at.0 as usize];
            self.forest[at.0 as usize] = previous;
            match up {
                Some((parent, edge)) => {
                    previous = Some((at, edge));
                    at = parent;
                }
                None => break,
            }
        }
    }

    /// A cycle of classes through constructor nodes at compared fields,
    /// where one is. O(n).
    fn cycle(&self) -> Option<Vec<(Node, u32)>> {
        // The colour of each class: 0 not seen, 1 on the path, 2 done.
        let mut colour = vec![0u8; self.shapes.len()];
        for start in 0..self.closed {
            let start = Node(start as u32);
            if self.class[start.0 as usize] != start || colour[start.0 as usize] != 0 {
                continue;
            }
            // The path: each class with its constructor node and the next
            // position of it to follow.
            let mut path: Vec<(Node, Node, usize)> = Vec::new();
            colour[start.0 as usize] = 1;
            if let Some(constructor) = self.constructor[start.0 as usize] {
                path.push((start, constructor, 0));
            } else {
                colour[start.0 as usize] = 2;
                continue;
            }
            while let Some(&mut (class, constructor, ref mut next)) = path.last_mut() {
                let (head, arguments) = self.applied(constructor).expect("a constructor is a call");
                let form = &self.heads[head.0 as usize];
                let fields = &form.constructor.as_ref().expect("a constructor").fields;
                let mut followed = None;
                while *next < arguments.len() {
                    let position = *next;
                    *next += 1;
                    if fields[position]
                        && matches!(
                            form.positions[position],
                            Position::Compared { .. } | Position::Cast { .. }
                        )
                    {
                        followed = Some((position, self.class[arguments[position].0 as usize]));
                        break;
                    }
                }
                let Some((position, target)) = followed else {
                    colour[class.0 as usize] = 2;
                    path.pop();
                    continue;
                };
                match colour[target.0 as usize] {
                    1 => {
                        // The cycle: from the class `target` on the path
                        // to here.
                        let from = path
                            .iter()
                            .position(|(on, _, _)| *on == target)
                            .expect("a class on the path");
                        let mut cycle: Vec<(Node, u32)> = path[from..]
                            .iter()
                            .map(|(_, constructor, next)| (*constructor, *next as u32 - 1))
                            .collect();
                        // The last entry followed `position`.
                        if let Some(last) = cycle.last_mut() {
                            last.1 = position as u32;
                        }
                        return Some(cycle);
                    }
                    0 => {
                        colour[target.0 as usize] = 1;
                        match self.constructor[target.0 as usize] {
                            Some(next_constructor) => path.push((target, next_constructor, 0)),
                            None => colour[target.0 as usize] = 2,
                        }
                    }
                    _ => {}
                }
            }
        }
        None
    }

    /// The pairs of arguments at a compared position of a number that
    /// would make two calls one, the calls being one head whose other
    /// compared arguments are equal and whose fixed ones are the same: of
    /// each two classes, one pair. O(the calls, and the pairs of calls
    /// that agree but in their numbers).
    #[must_use]
    pub fn numbers_asked(&self) -> Vec<(Node, Node)> {
        let mut groups: Map<Vec<u32>, Vec<Node>> = Map::default();
        for node in 0..self.closed {
            let node = Node(node as u32);
            let Some((head, arguments)) = self.applied(node) else {
                continue;
            };
            let form = &self.heads[head.0 as usize];
            if !form
                .positions
                .iter()
                .any(|position| matches!(position, Position::Compared { number: true }))
            {
                continue;
            }
            let mut key = vec![head.0];
            for (position, argument) in form.positions.iter().zip(arguments) {
                match position {
                    Position::Compared { number: false } => {
                        key.push(self.class[argument.0 as usize].0)
                    }
                    Position::Fixed => key.push(argument.0),
                    Position::Cast { reads } => {
                        key.push(self.class[argument.0 as usize].0);
                        key.extend(reads.iter().map(|&at| arguments[at as usize].0));
                    }
                    Position::Compared { number: true } | Position::Skipped => {}
                }
            }
            groups.entry(key).or_default().push(node);
        }
        let mut asked: Vec<(Node, Node)> = Vec::new();
        let mut seen: Map<(Node, Node), ()> = Map::default();
        for calls in groups.values() {
            for (at, &one) in calls.iter().enumerate() {
                for &other in &calls[at + 1..] {
                    if self.equal(one, other) {
                        continue;
                    }
                    let (head, one_arguments) = self.applied(one).expect("a call");
                    let (_, other_arguments) = self.applied(other).expect("a call");
                    let form = &self.heads[head.0 as usize];
                    for (position, kind) in form.positions.iter().enumerate() {
                        if !matches!(kind, Position::Compared { number: true }) {
                            continue;
                        }
                        let (left, right) = (one_arguments[position], other_arguments[position]);
                        if self.equal(left, right) {
                            continue;
                        }
                        let classes = {
                            let (a, b) =
                                (self.class[left.0 as usize], self.class[right.0 as usize]);
                            if a < b { (a, b) } else { (b, a) }
                        };
                        if seen.insert(classes, ()).is_none() {
                            asked.push((left, right));
                        }
                    }
                }
            }
        }
        asked.sort_unstable();
        asked
    }

    /// The pairs of calls of one head that are one at every position but
    /// a cast position, where they are two nodes: what the reader casts
    /// (`cast_congruence`). Each pair once, the first node lower. O(the
    /// calls of heads with a cast position, and the pairs of them that
    /// agree but at those positions).
    #[must_use]
    pub fn casts_asked(&self) -> Vec<(Node, Node)> {
        let mut groups: Map<Vec<u32>, Vec<Node>> = Map::default();
        for node in 0..self.closed {
            let node = Node(node as u32);
            let Some((head, arguments)) = self.applied(node) else {
                continue;
            };
            let form = &self.heads[head.0 as usize];
            if !form
                .positions
                .iter()
                .any(|position| matches!(position, Position::Cast { .. }))
            {
                continue;
            }
            let mut key = vec![head.0];
            for (position, argument) in form.positions.iter().zip(arguments) {
                match position {
                    Position::Compared { .. } => key.push(self.class[argument.0 as usize].0),
                    Position::Fixed => key.push(argument.0),
                    Position::Cast { .. } | Position::Skipped => {}
                }
            }
            groups.entry(key).or_default().push(node);
        }
        let mut asked = Vec::new();
        for calls in groups.values() {
            for (at, &one) in calls.iter().enumerate() {
                for &other in &calls[at + 1..] {
                    if !self.equal(one, other) && self.reads_differ(one, other) {
                        asked.push(if one < other {
                            (one, other)
                        } else {
                            (other, one)
                        });
                    }
                }
            }
        }
        asked.sort_unstable();
        asked
    }

    /// Whether two calls of one head differ at a position that the type
    /// of a cast position reads: where none does, the table compares them.
    fn reads_differ(&self, one: Node, other: Node) -> bool {
        let (head, one) = self.applied(one).expect("a call");
        let (_, other) = self.applied(other).expect("a call");
        self.heads[head.0 as usize]
            .positions
            .iter()
            .any(|position| match position {
                Position::Cast { reads } => reads
                    .iter()
                    .any(|&at| one[at as usize] != other[at as usize]),
                Position::Compared { .. } | Position::Skipped | Position::Fixed => false,
            })
    }

    /// Gives the congruence of two calls of one head, `left` and `right`,
    /// whose cast positions differ, with what the argument of `left` at
    /// each cast position cast to the type of `right`'s is read as: the
    /// two are made one where they agree at the other positions and each
    /// such cast is equal to `right`'s argument (`cast_meets`).
    pub fn cast_congruence(&mut self, left: Node, right: Node, casts: Vec<(u32, CastNode)>) {
        self.casts.push(CastCongruence {
            left,
            right,
            casts,
            made: false,
        });
    }

    /// Whether the argument `from` cast as `cast` reads it is equal to
    /// `to`: the node it computes to is in `to`'s class, or the call it is
    /// read as is, and the arguments where that call differs from `from`
    /// are each in one class.
    fn cast_meets(&self, from: Node, cast: CastNode, to: Node) -> bool {
        match cast {
            CastNode::Computed(cast) => self.equal(cast, to),
            CastNode::Call(call) => {
                self.equal(call, to)
                    && self
                        .differing_at_fixed(from, call)
                        .iter()
                        .all(|&(_, one, other)| self.equal(one, other))
            }
        }
    }

    /// The arguments of two calls of one head that are two nodes, each
    /// with its position: of a cast read as a call (`CastNode::Call`),
    /// only at positions the result's type reads.
    fn differing_at_fixed(&self, from: Node, call: Node) -> Vec<(u32, Node, Node)> {
        let (_, one) = self.applied(from).expect("a call");
        let (_, other) = self.applied(call).expect("a call");
        (0..one.len())
            .filter(|&position| one[position] != other[position])
            .map(|position| (position as u32, one[position], other[position]))
            .collect()
    }

    /// Asks the merge of each congruence of `casts` that holds now:
    /// whether one was asked. O(the congruences given and their
    /// positions).
    fn casts_hold(&mut self) -> bool {
        let mut asked = false;
        for place in 0..self.casts.len() {
            let CastCongruence {
                left,
                right,
                ref casts,
                made,
            } = self.casts[place];
            if made {
                continue;
            }
            let (head, one) = self.applied(left).expect("a call");
            let (_, other) = self.applied(right).expect("a call");
            let form = &self.heads[head.0 as usize];
            let (one_all, other_all) = (one, other);
            let holds = form.positions.iter().enumerate().all(|(position, kind)| {
                let (one, other) = (one[position], other[position]);
                match kind {
                    Position::Compared { .. } => self.equal(one, other),
                    Position::Fixed => one == other,
                    Position::Skipped => true,
                    Position::Cast { reads } => {
                        let same_type = reads
                            .iter()
                            .all(|&at| one_all[at as usize] == other_all[at as usize]);
                        (same_type && self.equal(one, other))
                            || casts.iter().any(|&(at, cast)| {
                                at as usize == position && self.cast_meets(one, cast, other)
                            })
                    }
                }
            });
            if holds {
                self.casts[place].made = true;
                if !self.equal(left, right) {
                    self.pending.push((left, right, Edge::Cast(place as u32)));
                    asked = true;
                }
            }
        }
        asked
    }

    /// The steps that prove two nodes of one class equal, and the place
    /// of the last, which proves them. None where they are not in one
    /// class or are one node.
    #[must_use]
    pub fn explain(&self, left: Node, right: Node) -> Option<(Vec<Step>, u32)> {
        if left == right || !self.equal(left, right) {
            return None;
        }
        let mut explainer = Explainer::new(self);
        let last = explainer.prove(left, right);
        Some((explainer.steps, last))
    }
}

/// Writes the steps that prove pairs of nodes equal, each pair once.
struct Explainer<'c> {
    closure: &'c Closure,
    steps: Vec<Step>,
    proved: Map<(Node, Node), u32>,
}

impl<'c> Explainer<'c> {
    fn new(closure: &'c Closure) -> Self {
        Self {
            closure,
            steps: Vec::new(),
            proved: Map::default(),
        }
    }

    fn push(&mut self, left: Node, right: Node, by: By) -> u32 {
        self.steps.push(Step { left, right, by });
        let place = self.steps.len() as u32 - 1;
        self.proved.insert((left, right), place);
        place
    }

    /// The step that proves a pair, where it is written, the other way
    /// round written as a symmetry where only that is.
    fn known(&mut self, left: Node, right: Node) -> Option<u32> {
        if let Some(&place) = self.proved.get(&(left, right)) {
            return Some(place);
        }
        let &place = self.proved.get(&(right, left))?;
        Some(self.push(left, right, By::Symmetry(place)))
    }

    /// The step that proves two nodes of one class equal, which are not
    /// one node.
    ///
    /// # Panics
    ///
    /// Where they are one node or not in one class.
    fn prove(&mut self, left: Node, right: Node) -> u32 {
        assert!(left != right && self.closure.equal(left, right));
        let mut work = vec![(left, right)];
        while let Some(&(one, other)) = work.last() {
            if self.known(one, other).is_some() {
                work.pop();
                continue;
            }
            let edges = self.path(one, other);
            let mut needed = Vec::new();
            for edge in &edges {
                for pair in self.needs(edge) {
                    if !self.proved.contains_key(&pair)
                        && !self.proved.contains_key(&(pair.1, pair.0))
                    {
                        needed.push(pair);
                    }
                }
            }
            if needed.is_empty() {
                let mut chain: Option<u32> = None;
                for edge in &edges {
                    let step = self.edge_step(edge);
                    chain = Some(match chain {
                        None => step,
                        Some(before) => {
                            let to = self.steps[step as usize].right;
                            self.push(one, to, By::Transitivity(before, step))
                        }
                    });
                }
                let last = chain.expect("a path of at least one edge");
                if self.steps[last as usize].left != one || self.steps[last as usize].right != other
                {
                    unreachable!("a path joins its ends");
                }
                self.proved.insert((one, other), last);
                work.pop();
            } else {
                work.extend(needed);
            }
        }
        self.known(left, right).expect("the pair was proved")
    }

    /// The edges of the path from one node to another of its class, each
    /// as the two nodes it is to prove equal, in order, with its reason.
    fn path(&self, from: Node, to: Node) -> Vec<(Node, Node, Edge)> {
        let forest = &self.closure.forest;
        let mut up_from: Vec<(Node, Node, Edge)> = Vec::new();
        let mut on_path: Map<Node, usize> = Map::default();
        let mut at = from;
        on_path.insert(at, 0);
        while let Some((parent, edge)) = forest[at.0 as usize] {
            up_from.push((at, parent, edge));
            at = parent;
            on_path.insert(at, up_from.len());
        }
        let mut up_to: Vec<(Node, Node, Edge)> = Vec::new();
        let mut at = to;
        while !on_path.contains_key(&at) {
            let (parent, edge) = forest[at.0 as usize].expect("one tree holds a class");
            up_to.push((parent, at, edge));
            at = parent;
        }
        let meet = on_path[&at];
        up_from.truncate(meet);
        up_from.extend(up_to.into_iter().rev());
        up_from
    }

    /// The pairs an edge's step needs proved first.
    fn needs(&self, &(from, to, edge): &(Node, Node, Edge)) -> Vec<(Node, Node)> {
        match edge {
            Edge::Given(_) => Vec::new(),
            Edge::Congruence => self.differing(from, to),
            Edge::Field(one, other, position) => {
                if self.closure.applied(one).expect("a call").1[position as usize] == from {
                    vec![(one, other)]
                } else {
                    vec![(other, one)]
                }
            }
            Edge::Cast(place) => {
                let mut pairs = Vec::new();
                for (_, first, second, cast) in self.cast_pairs(place) {
                    match cast {
                        None => pairs.push((first, second)),
                        Some(CastNode::Computed(cast)) => pairs.push((cast, second)),
                        Some(CastNode::Call(call)) => {
                            for (_, one, other) in self.closure.differing_at_fixed(first, call) {
                                pairs.push((one, other));
                            }
                            if call != second {
                                pairs.push((call, second));
                            }
                        }
                    }
                }
                pairs
            }
        }
    }

    /// The arguments of the two calls of a congruence of `casts` that are
    /// two nodes, at the positions it compares, each with its position
    /// and, at a cast position where the types differ, what the first
    /// cast is read as. A cast that computes to the second's node needs
    /// nothing.
    fn cast_pairs(&self, place: u32) -> Vec<(u32, Node, Node, Option<CastNode>)> {
        let CastCongruence {
            left,
            right,
            ref casts,
            ..
        } = self.closure.casts[place as usize];
        let (head, one) = self.closure.applied(left).expect("a call");
        let (_, other) = self.closure.applied(right).expect("a call");
        let form = &self.closure.heads[head.0 as usize];
        let mut pairs = Vec::new();
        for (position, kind) in form.positions.iter().enumerate() {
            let (first, second) = (one[position], other[position]);
            if first == second {
                continue;
            }
            match kind {
                Position::Compared { .. } => pairs.push((position as u32, first, second, None)),
                Position::Cast { reads }
                    if reads
                        .iter()
                        .all(|&at| one[at as usize] == other[at as usize]) =>
                {
                    pairs.push((position as u32, first, second, None));
                }
                Position::Cast { .. } => {
                    let cast = casts
                        .iter()
                        .find(|&&(at, _)| at as usize == position)
                        .map(|&(_, cast)| cast)
                        .expect("a cast for each cast position that differs");
                    if cast != CastNode::Computed(second) {
                        pairs.push((position as u32, first, second, Some(cast)));
                    }
                }
                Position::Fixed | Position::Skipped => {}
            }
        }
        pairs
    }

    /// The step that proves `from`, a call, cast to the type of `to`
    /// equal to `to`, read as `call` (`CastNode::Call`), every pair it
    /// needs proved. It is no equation of one type, so no other pair is
    /// proved by it.
    fn cast_of_call(&mut self, from: Node, call: Node, to: Node) -> u32 {
        let mut fixed = Vec::new();
        for (position, one, other) in self.closure.differing_at_fixed(from, call) {
            fixed.push((
                position,
                self.known(one, other).expect("an argument proved first"),
            ));
        }
        let then = (call != to).then(|| self.known(call, to).expect("the call proved first"));
        self.steps.push(Step {
            left: from,
            right: to,
            by: By::CastOfCall { call, fixed, then },
        });
        self.steps.len() as u32 - 1
    }

    /// The pairs of arguments of two calls of one head that are two
    /// nodes, at the positions congruence is taken.
    fn differing(&self, from: Node, to: Node) -> Vec<(Node, Node)> {
        let (head, one) = self.closure.applied(from).expect("a call");
        let (_, other) = self.closure.applied(to).expect("a call");
        let form = &self.closure.heads[head.0 as usize];
        form.positions
            .iter()
            .enumerate()
            .filter(|(position, kind)| {
                matches!(kind, Position::Compared { .. } | Position::Cast { .. })
                    && one[*position] != other[*position]
            })
            .map(|(position, _)| (one[position], other[position]))
            .collect()
    }

    /// The step of one edge, every pair it needs proved.
    fn edge_step(&mut self, &(from, to, edge): &(Node, Node, Edge)) -> u32 {
        if let Some(place) = self.known(from, to) {
            return place;
        }
        match edge {
            Edge::Given(place) => {
                let (left, right) = self.closure.given[place as usize];
                let given = match self.proved.get(&(left, right)) {
                    Some(&step) => step,
                    None => self.push(left, right, By::Given(place)),
                };
                if (left, right) == (from, to) {
                    given
                } else {
                    self.push(from, to, By::Symmetry(given))
                }
            }
            Edge::Congruence => {
                let (head, one) = self.closure.applied(from).expect("a call");
                let (_, other) = self.closure.applied(to).expect("a call");
                let form = &self.closure.heads[head.0 as usize];
                let pairs: Vec<(u32, Node, Node)> = form
                    .positions
                    .iter()
                    .enumerate()
                    .filter(|(position, kind)| {
                        matches!(kind, Position::Compared { .. } | Position::Cast { .. })
                            && one[*position] != other[*position]
                    })
                    .map(|(position, _)| (position as u32, one[position], other[position]))
                    .collect();
                if pairs.is_empty() {
                    return self.push(from, to, By::Converts);
                }
                let mut proofs = Vec::with_capacity(pairs.len());
                for (position, left, right) in pairs {
                    let step = self.known(left, right).expect("an argument proved first");
                    proofs.push((position, step));
                }
                self.push(from, to, By::Congruence(proofs))
            }
            Edge::Field(one, other, position) => {
                let (first, second) =
                    if self.closure.applied(one).expect("a call").1[position as usize] == from {
                        (one, other)
                    } else {
                        (other, one)
                    };
                let step = self.known(first, second).expect("the calls proved first");
                self.push(from, to, By::Field { step, position })
            }
            Edge::Cast(place) => {
                let CastCongruence { left, right, .. } = self.closure.casts[place as usize];
                let mut proofs = Vec::new();
                for (position, one, other, cast) in self.cast_pairs(place) {
                    let step = match cast {
                        None => self.known(one, other),
                        Some(CastNode::Computed(cast)) => self.known(cast, other),
                        Some(CastNode::Call(call)) => Some(self.cast_of_call(one, call, other)),
                    };
                    proofs.push((position, step.expect("an argument proved first")));
                }
                let step = self.push(left, right, By::Congruence(proofs));
                if (left, right) == (from, to) {
                    step
                } else {
                    self.push(from, to, By::Symmetry(step))
                }
            }
        }
    }
}
