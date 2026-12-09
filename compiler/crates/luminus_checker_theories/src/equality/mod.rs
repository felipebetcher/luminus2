//! Decided equality (`language/proofs.md`, Decided equality): a goal
//! `Equal(a, b)` at any type or `Empty`, under the binders of a function
//! type the driver opened as `Not(Equal(a, b))` (`driver.rs`), decided
//! by the congruence closure of the `Equal`
//! hypotheses in scope (`luminus_decision_procedures`, `closure.rs`), and its
//! explanation written as the proof.
//!
//! The hypotheses are the equations, the differences and the constructors
//! a default branch excludes in scope, a record of them by its fields. A
//! value of a record is read as its constructor at its fields, the
//! positions of a head are read off its type at its own mention, a tuple
//! is a constructor of one case, and a field of a value that waits is the
//! head of that field.
//!
//! The parts, each a module: the reading of a value as nodes
//! (`reading.rs`), the hypotheses given (`given.rs`), the rounds beside
//! the closure (`rounds.rs`), the search and what the closure and the
//! arithmetic tell each other (`exchange.rs`), the proof (`proof.rs`) and
//! the refutations (`refutation.rs`). Here: the goal, the reader of the
//! nodes, and the entries the driver and the arithmetic ask.
//!
//! Time: the reading of the goal and of the hypotheses that are
//! equations or differences, each value once a level, and each position
//! of a head once, with a lookup of the view of its type; a head of a
//! constructor of a `type` with an index found among those of its member
//! by the nodes of its indices; the closure; and the proof, O(its steps),
//! each a quote of the values it names, a row O(its fields). Space: the
//! nodes.

mod exchange;
mod given;
mod proof;
mod reading;
mod refutation;
mod rounds;

use exchange::*;
use luminus_checker_goals::said::NotEqual;
use proof::*;
use reading::*;
use refutation::*;
use rounds::*;

pub(crate) use exchange::Exchange;
pub(crate) use given::{given, holds_equal, instance_given};
pub(crate) use reading::intern;
pub use refutation::refuted_by_scope;
pub use rounds::{Constructed, constructed};

use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::holder::HoldsChecker;
use luminus_decision_procedures::closure::{
    By, CastNode, Closed, Closure, Conflict, Constructor, Head, HeadForm, Node, Position, Step,
};
use luminus_diagnostics::{Code, Message};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::Nesting;
use luminus_rules::Reads;
use luminus_rules::TypingReads;
use luminus_rules::terms::ConstructorNumber;
use luminus_rules::terms::{Member, Read as _, Target as Import};
use luminus_rules::{
    Budget, EliminationShape, HeadShape, Local, Numeric, ProofPart as Part, ProofStep, Shape, Value,
};

use luminus_checker_goals::answer;
use luminus_checker_goals::answer::{Answer, Failure, Proof};
use luminus_checker_goals::goal;
use luminus_checker_goals::goal::Split;
use luminus_checker_goals::view::Searching;
use luminus_checker_state::checker::{Reading as _, Stopping};
use luminus_checker_state::roles::Call;
use luminus_checker_state::roles::called;
use luminus_names::role_table::Role;
use luminus_structures::{Map, Set};

/// The form of a goal: an equation, or `Empty`, which a contradiction of
/// the hypotheses decides.
#[derive(Clone, Copy)]
enum Goal {
    Equal {
        of: Value,
        left: Value,
        right: Value,
    },
    Empty,
}

/// What a search is to prove.
struct Opened {
    goal: Goal,
}

/// A node with the value it was read from and its type, and for a call
/// the type of its head as its mention reads it.
struct Read {
    value: Value,
    type_: Value,
    callee: Option<Value>,
}

/// What a head is beside its form: what it calls, how many of its
/// arguments are parameters of a constructor, and for each argument the
/// later ones whose types read it.
struct Callee {
    kind: Calls,
    parameters: usize,
    dependents: Vec<Vec<usize>>,
}

/// Whether the argument at `position` of a call of `head` may be another
/// node of its class while every other argument stays: it is compared or
/// cast, and no later binder's type reads it. A later argument whose
/// type reads it is of its type at the argument as it was, so the call
/// on the other node alone is not one the rules type: `at_offset(at, n,
/// ..)` at another `n` holds an `at` of `Pointer(Array(T, n))`. Each
/// proposer of a call on other arguments asks this, as the congruence of
/// two calls reads the same dependents (`congruence_of_tuple`). O(1).
fn replaced_alone(reader: &Reader, head: Head, position: usize) -> bool {
    matches!(
        reader.closure.head_form(head).positions[position],
        Position::Compared { .. } | Position::Cast { .. }
    ) && reader.callees[head.0 as usize].dependents[position].is_empty()
}

/// What a head calls.
#[derive(Clone, Copy)]
enum Calls {
    /// A member, at its arguments: a definition, a member that never
    /// unfolds, a constructor of a proposition or of a quotient.
    Member(Import),
    /// A constructor of a `type` that is no proposition and whose values
    /// are one by their constructors, at its parameters and its fields,
    /// read at the indices of the type of its node where `indexed`.
    Constructor { import: Import, indexed: bool },
    /// The tuple of its arguments.
    Tuple,
    /// The field of that number of its one argument.
    Field(u32),
    /// A list of cells seen as the array of this element type and count:
    /// its one argument is the list (`language/memory.md`, Arrays).
    Seen { element: Value, count: Value },
}

/// An equation or a difference given to the closure: its proof and its
/// type, and whether its proof names a step of the proof of the goal: an
/// instance of a rule with a condition, whose conditions are steps
/// (`conditional.rs`), and which no value of the scope can name.
#[derive(Clone, Copy)]
struct Given {
    proof: Value,
    type_: Value,
    after_steps: bool,
}

/// The lemmas a proof is written with, each a mention.
struct Lemmas {
    equal: Import,
    symmetry: Value,
    transitivity: Value,
    congruence: Value,
    /// `congruence_with`, which a congruence of a call passes what it
    /// keeps of the call through (`congruence_of_call`).
    congruence_with: Value,
    empty: Value,
    /// `equal_contents_give_equal_arrays`, the congruence of a list seen
    /// as an array, where the run has it.
    equal_arrays: Option<Value>,
}

/// The head of a member read at the nodes of the indices of a type, none
/// for a member that is no constructor of a `type` with an index.
type ReadAt = (Vec<Node>, Option<Head>);

/// The values read into nodes.
pub(crate) struct Reader {
    pub(crate) closure: Closure,
    nodes: Vec<Read>,
    /// The head of each member, and of a constructor of a `type` with an
    /// index one for each run of the nodes of the indices it is read at.
    // tidy(table): an answer read again: the head of a member and the nodes it is read at, read off
    // its declaration, which the search does not change; one reader lives for one search
    heads: Map<(usize, Member), Vec<ReadAt>>,
    callees: Vec<Callee>,
    /// The leaves of each variable, one for each type it is read at that
    /// converts with no other: an equation at `List(Content(T))` says
    /// nothing of an array read at `Array(T, n)`.
    // tidy(table): no answer: the leaves made for each variable in the reader of one search
    locals: Map<Local, Vec<Node>>,
    /// The leaves that are no variable, told apart by conversion.
    others: Vec<Node>,
    /// The heads of tuples and of fields made, each with the type it reads,
    /// told apart by conversion.
    tuples: Vec<(Value, Head)>,
    fields: Vec<(u32, Value, Head)>,
    /// The heads of lists seen as arrays, each with its array type, told
    /// apart by conversion.
    seen: Vec<(Value, Head)>,
    /// The records being read as their constructor, so that one which
    /// reaches itself through its fields is read once.
    expanding: Vec<(usize, Member)>,
    /// How many times a reading met a record being expanded and read it
    /// as a leaf, which it does not read as elsewhere.
    cuts: u64,
    /// The node of each value read plain or not, with the type it was
    /// read at, where its reading met no record being expanded: a value
    /// two places share, as both operands of `self(w1) + self(w1)`, is
    /// read once, inside the expansion of a record as outside.
    // tidy(table): an answer read again: the node of a value read, by the value and whether it is
    // read plain, kept only where the reading met no record being expanded, which is what made the
    // node; one reader lives for one search, over which no unknown is solved
    interned: Map<(Value, bool), (Value, Node)>,
    /// The values as written whose calls were looked at for a rule with a
    /// condition (`written_calls`).
    // tidy(table): no answer: the values as written whose calls were looked at, so each is looked
    // at once
    written: Set<Value>,
    /// Each former whose constructors were met, numbered.
    // tidy(table): no answer: the number given each former whose constructors were met
    formers: Map<(usize, Member), u32>,
    /// The proof and the type of each equation given, by its place.
    equations: Vec<Given>,
    /// The proof and the type of each difference given, by its place.
    differences: Vec<Given>,
    /// The proof and the type of each exclusion given, by its place.
    exclusions: Vec<Given>,
}

/// The decider of `Equal` (`table.rs`): the arithmetic where it reads
/// the goal, then the closure of the equations in scope.
// tidy(waits carried): passes: arithmetic that waits answers for the goal, which waits
pub fn equal(check: &mut Searching<'_, '_>, goal: &goal::Goal<'_>) -> Stopping<Answer> {
    let arithmetic = crate::decided::arithmetic(check, goal)?;
    if matches!(arithmetic, Answer::Proved(_) | Answer::Waits(_)) || check.searching.is_closing() {
        return Ok(arithmetic);
    }
    Ok(answer::first_failure(arithmetic, closure(check, goal)?))
}

/// The type `Empty`, where the run has its role.
pub fn empty_type(check: &mut Asking<'_, '_>) -> Stopping<Option<Value>> {
    let Some(empty) = check.checker.members.offered(Role::Empty) else {
        return Ok(None);
    };
    let import = empty.target(check.checker);
    Ok(Some(
        luminus_checker_asking::unify::applied(check, luminus_rules::Callee::Member(import), &[])?
            .0,
    ))
}

/// A goal `Equal(a, b)` or `Empty` decided by the closure of the
/// equations, the differences and the exclusions of the hypotheses
/// (LUS3002 where it is not proved); not mine for any other goal.
// tidy(waits carried): passes: a closure that waits makes the goal wait
pub fn closure(check: &mut Searching<'_, '_>, goal: &goal::Goal<'_>) -> Stopping<Answer> {
    let type_ = goal.type_();
    if let Some(on) = check.checker.rules.converting().unknown_read(type_, &[])? {
        return Ok(match on == goal.hole() {
            true => Answer::NotMine,
            false => Answer::Waits(on),
        });
    }
    let opened = match check.checker.rules.converting().equal_sides(type_)? {
        Some([of, left, right]) => Opened {
            goal: Goal::Equal { of, left, right },
        },
        None if is_member(&mut check.asking(), type_, Role::Empty)? => Opened { goal: Goal::Empty },
        None => return Ok(Answer::NotMine),
    };
    let Some(lemmas) = lemmas(check)? else {
        return Ok(Answer::NotMine);
    };
    let hypotheses = goal.hypotheses(check)?;
    // The rules with a condition, matched over the closure's classes in
    // its rounds (`conditional.rs`).
    let mut matching = crate::conditional::Matching::default();
    matching.facts = crate::token_facts::Facts::default();
    let searched = check
        .nested(|check| search(check, &lemmas, &opened, &hypotheses, (goal, &mut matching)))?;
    let mut steps = matching.steps;
    if let Some(budget) = steps.stopped {
        return Ok(Answer::Fails(Failure::Stopped(budget)));
    }
    let mut conditions = Vec::new();
    steps.proof_placed(&mut conditions);
    let undecided = steps.undecided;
    Ok(match searched {
        // The proofs of the conditions the hypotheses made rest on, each
        // a step before it.
        Searched::Found(found, result) => {
            let mut steps = conditions;
            let result = Proof {
                steps: found,
                result,
            }
            .placed(&mut steps);
            Answer::Proved(Proof { steps, result })
        }
        Searched::Stopped(budget) => Answer::Fails(Failure::Stopped(budget)),
        Searched::Unproved(place, read, splits) => {
            let said = match opened.goal {
                Goal::Equal { left, right, .. } => {
                    answer::Said::NotEqual(NotEqual::new(left, right, place))
                }
                Goal::Empty => answer::Said::Made(
                    Message::new("the hypotheses in scope do not contradict each other"),
                    String::new(),
                ),
            };
            Answer::Fails(Failure::refuted_by(
                Code::EqualityHoleFails,
                "proofs.md#decided-equality",
                said,
                read,
                undecided
                    .into_iter()
                    .map(goal::Split::Condition)
                    .chain(splits)
                    .collect(),
            ))
        }
    })
}

/// The hypotheses the checker makes of the atoms of a reading by the
/// closure of the equations in scope (`language/proofs.md`, Hypotheses
/// the checker makes, group 2), each a proof and its type: of the terms
/// the closure and the arithmetic share in one class, that each is the
/// first (`shared`); of an atom whose class holds a closed number, that
/// it is that number; of a call whose arguments the closure proves equal
/// to closed values, that it is the number the call on those computes
/// to; and of a product, a quotient or a remainder the reading read
/// (`calls`), with an operand the closure proves equal to a closed
/// number, that it is the call with that number in its place.
/// Each proof is a hole the closure solves. `atoms` holds each atom with
/// whether it is of the `Integer`.
///
/// The closure is the one the rules with a condition were matched in for
/// this goal (`conditional::steps`), given the equations in scope now, so
/// the rules are matched modulo them too and no instance is read twice.
/// What its instances asked is left in `stepping` for the caller.
// tidy(decides type_of_waiting): the type of an atom of the closure
pub(crate) fn of_atoms(
    check: &mut Searching<'_, '_>,
    goal: &goal::Goal<'_>,
    (atoms, fractions, calls): ReadAtoms<'_>,
    held: &mut crate::held::Held,
    stepping: &mut crate::conditional::Stepping,
) -> Stopping<Of> {
    if (atoms.is_empty() && fractions.is_empty() && calls.is_empty())
        || check.searching.is_closing()
    {
        return Ok(Of::default());
    }
    let hypotheses = &held.hypotheses().to_vec();
    let mut equations = Vec::new();
    for &(proof, type_) in hypotheses {
        if check
            .checker
            .rules
            .converting()
            .unknown_read(type_, &[])?
            .is_none()
            && check
                .checker
                .rules
                .converting()
                .equal_sides(type_)?
                .is_some()
        {
            equations.push((proof, type_));
        }
    }
    if equations.is_empty() && !stepping.instances_given() {
        return Ok(Of::default());
    }
    let Some(lemmas) = lemmas(check)? else {
        return Ok(Of::default());
    };
    let mut types = [None, None];
    for (at, name) in [Role::Natural, Role::Integer].into_iter().enumerate() {
        if let Some(played) = check.checker.members.offered(name) {
            let import = played.target(check.checker);
            types[at] = Some(
                luminus_checker_asking::unify::applied(
                    &mut check.asking(),
                    luminus_rules::Callee::Member(import),
                    &[],
                )?
                .0,
            );
        }
    }
    let (reader, matching, exchange) = stepping.parts();
    let mut nodes = Vec::with_capacity(atoms.len());
    for &(atom, integer) in atoms {
        let Some(type_) = types[usize::from(integer)] else {
            return Ok(Of::default());
        };
        let node = intern(check, reader, atom, type_)?;
        exchange.atom_read(node);
        nodes.push(node);
    }
    for &atom in fractions {
        if let Some(type_) = check.checker.rules.converting().type_of_waiting(atom)? {
            let node = intern(check, reader, atom, type_)?;
            exchange.atom_read(node);
        }
    }
    // The products, quotients and remainders read, each of its type.
    let mut read_calls = Vec::with_capacity(calls.len());
    for &call in calls {
        if let Some(type_) = check.checker.rules.converting().type_of_waiting(call)? {
            let node = intern(check, reader, call, type_)?;
            if !read_calls.contains(&node) {
                read_calls.push(node);
            }
        }
    }
    let before = reader.closure.given_count();
    for (proof, type_) in equations {
        given(check, reader, proof, type_)?;
    }
    exchange.hypotheses_given(check, reader, before)?;
    let shared_before = exchange.shared_count();
    if !matches!(
        exchanged(
            check,
            reader,
            &lemmas,
            (hypotheses, &mut *held),
            exchange,
            None,
            (goal, Some(&mut *matching))
        )?,
        Closed::Consistent
    ) || matching.steps.stopped.is_some()
    {
        return Ok(Of::default());
    }
    shared(check, reader, &lemmas, exchange)?;
    let splits = splits_named(
        check,
        reader,
        &lemmas,
        (hypotheses, held, goal),
        exchange,
        &nodes,
    )?;
    let mut made = exchange.shared_from(shared_before).to_vec();
    matching.steps.place(exchange.take_steps());
    // Last, a product, a quotient or a remainder with an operand the
    // closure proves equal to a closed number: the call with that number
    // in its place, which the reading reads by a literal.
    for &node in &read_calls {
        let replaced = closed_arguments(&mut check.asking(), reader, node)?;
        if replaced.is_empty() {
            continue;
        }
        if let Some((given, _)) = on_values(check, reader, &lemmas, node, &replaced, false)? {
            made.push((given.proof, given.type_));
        }
    }
    Ok((made, splits))
}

/// What the closure of the arithmetic's steps proves of the terms it
/// shares with the arithmetic since it last told it (`shared`), each a
/// local and its type, and the steps that name them. O(the nodes, and the explanation of each equation
/// stated).
pub(crate) fn shared_of_atoms(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    exchange: &mut Exchange,
) -> Stopping<Stated> {
    let Some(lemmas) = lemmas(check)? else {
        return Ok((Vec::new(), Vec::new()));
    };
    let before = exchange.shared.len();
    shared(check, reader, &lemmas, exchange)?;
    Ok((exchange.shared[before..].to_vec(), exchange.take_steps()))
}

/// The equations stated to the arithmetic, each a proof and its type,
/// and the steps that name those whose proofs are steps.
type Stated = (Vec<(Value, Value)>, Vec<ProofStep>);

/// What the closure makes of the atoms of a reading: the hypotheses, and
/// the splits it names for cases.
type Of = (Vec<(Value, Value)>, Vec<Split>);

/// The atoms of a reading, each with whether it is of the `Integer`, its
/// atoms of a fraction type, and the products, quotients and remainders
/// it read.
type ReadAtoms<'a> = (&'a [(Value, bool)], &'a [Value], &'a [Value]);

/// A reader with nothing read.
pub(crate) fn new_reader() -> Reader {
    Reader {
        closure: Closure::new(),
        nodes: Vec::new(),
        heads: Map::default(),
        callees: Vec::new(),
        locals: Map::default(),
        others: Vec::new(),
        tuples: Vec::new(),
        seen: Vec::new(),
        fields: Vec::new(),
        expanding: Vec::new(),
        cuts: 0,
        interned: Map::default(),
        written: Set::default(),
        formers: Map::default(),
        equations: Vec::new(),
        differences: Vec::new(),
        exclusions: Vec::new(),
    }
}

impl Reader {
    /// The classes of the values read, for the matcher of the rules with
    /// a condition (`conditional.rs`): the value of each node a member of
    /// its class, and each value interned read as its node's class. O(the
    /// nodes and the values interned).
    pub(crate) fn classes(&self) -> luminus_rules::Classes {
        let mut classes = luminus_rules::Classes::default();
        for (at, read) in self.nodes.iter().enumerate() {
            let class = self.closure.class_name(Node(at as u32)).0;
            classes.insert(read.value, class, true);
        }
        for (&(value, _), &(_, node)) in &self.interned {
            classes.insert(value, self.closure.class_name(node).0, false);
        }
        classes
    }

    /// The node of each value read: the value of a node, or a value
    /// interned as it. O(the nodes and the values interned).
    pub(crate) fn nodes_of_values(&self) -> Map<Value, Node> {
        let mut nodes = Map::default();
        for (&(value, _), &(_, node)) in &self.interned {
            nodes.insert(value, node);
        }
        for (at, read) in self.nodes.iter().enumerate() {
            nodes.entry(read.value).or_insert(Node(at as u32));
        }
        nodes
    }

    /// The nodes that are calls, in the order they were read.
    pub(crate) fn calls(&self) -> Vec<Node> {
        (0..self.nodes.len() as u32)
            .map(Node)
            .filter(|&node| self.closure.applied(node).is_some())
            .collect()
    }

    /// How many nodes were read.
    pub(crate) fn len(&self) -> usize {
        self.nodes.len()
    }

    /// The value a node was read from and its type.
    pub(crate) fn read_at(&self, node: Node) -> (Value, Value) {
        let read = &self.nodes[node.0 as usize];
        (read.value, read.type_)
    }

    /// Whether two nodes are one class.
    pub(crate) fn same_class(&self, one: Node, other: Node) -> bool {
        self.closure.equal(one, other)
    }

    /// The value a node was read from.
    pub(crate) fn value_of(&self, node: Node) -> Value {
        self.nodes[node.0 as usize].value
    }
}
