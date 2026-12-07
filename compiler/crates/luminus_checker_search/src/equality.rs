//! Decided equality (`language/proofs.md`, Decided equality): a goal
//! `Equal(a, b)` at any type or `Empty`, under the binders of a function
//! type the driver opened as `Not(Equal(a, b))` (`deciders.rs`), decided
//! by the congruence closure of the `Equal`
//! hypotheses in scope (`luminus_decide`, `closure.rs`), and its
//! explanation written as the proof.
//!
//! **The reading.** Each side of the goal and of each hypothesis is
//! brought to its normal form by computation, one level at a time, and
//! interned as nodes of the closure: a call of a member, stuck, or a
//! member that never unfolds at its arguments, is its head applied to the
//! nodes of its arguments, a list literal read as its constructors; any
//! other value is a leaf, one leaf for values that convert at types that
//! convert, so a variable read at two types is two leaves. What congruence
//! does at each argument of a head is read off its type once: a binder the
//! result reads is fixed, a proposition is skipped, a binder whose type
//! reads an earlier one is a cast position, the others are compared,
//! numbers among them.
//! A constructor states its type and its number, and takes apart each
//! field whose type reads no other field; `.Class` of a quotient takes
//! none apart. A constructor of a proposition is a member as any other:
//! there `Equal` is `Unit`, so it is neither taken apart nor told from
//! another. Which of the three a constructor is, is the rules' reading
//! of its type (`Check::values_at`), the one the rows of `Equal` make,
//! and a goal whose sides are two proofs of one proposition is
//! `.Reflexivity`. Its fixed positions are the parameters of its type: the
//! indices its result reads are those of the type its node is read at,
//! and a constructor of a `type` with an index has a head for each run of
//! the nodes of those indices (`head_of`), as CIC^obs reads such a type by
//! Fordism, so two values of one type meet where their fields do. A value
//! of a tuple type or of a `type` of one constructor, with an index or
//! none, is read as that constructor at its fields (`eta`), as `Equal`
//! reads it. Only the searcher reads this way: the rules type the
//! proof, and reads no closure.
//!
//! **Numbers** (`language/proofs.md`, Two procedures). The closure and
//! the arithmetic tell each other what they find until neither finds
//! more (`exchanged`), as Nelson and Oppen combine two procedures. A
//! node of a number type the arithmetic reads is a term both see. A call
//! of an operation of a number is read as that call and not as what it
//! opens to, so `p + q` of a fraction type is one number of the
//! arithmetic and not the parts of the fraction (the purification of
//! Nelson and Oppen, with the node as the new name). Of each class, each
//! node the two share is stated to the arithmetic equal to the first of
//! its class, a proof the closure writes, so `Equal(.Some(a), .Some(b +
//! 1))` gives it `a == b + 1` (`shared`). Where the arithmetic read a
//! problem, the nodes it shares are its atoms, the numbers it is asked
//! of, the nodes it reads as more than an atom
//! (`Check::read_as_more_than_an_atom`) and their numbers; a call of no
//! number of its own, as a call the rules with a condition make, is the
//! closure's alone, so it is told one equation where the closure merged
//! many (`Exchange::read_by_the_arithmetic`). With no reading, every
//! number node is shared. The proof of an equation stated is a hole the
//! closure solves, or, where its explanation reads an instance of a rule
//! with a condition, a step after the conditions (`stated_equal`). Where two calls would be one but for two
//! numbers (`Closure::numbers_asked`, the care graph of cvc5), the
//! arithmetic is asked of the two, of the one problem the question holds
//! with the hypotheses in scope and what was stated (`held.rs`): a
//! solution of it that gives the two other values says they are not
//! one, one that gives them one value that they are not apart, and only
//! what it leaves open is searched. An equation it decides is proved,
//! quietly, as a goal of its own (`decided.rs`), and given back to the
//! closure. Two values of a type with a view are asked by their numbers
//! through it (`numbers_of_pair`), and an equation of the numbers the
//! arithmetic proves makes them one by the injectivity of the view
//! (`Role::ViewInjective`); two values the closure makes one are stated
//! to it as the equation of their numbers (`Role::ViewEqual`, `shared`):
//! an equation of such a type is read through the view, as Lean's
//! `grind` reads a type with `ToInt`. A member with no body, as `natural`
//! of a fixed integer, is a head as a call that does not unfold is.
//!
//! **A list seen as an array** is the list under a head of its own, one
//! for each array type, whose congruence is the prelude's
//! `equal_contents_give_equal_arrays` (`seen_node`): an equation at
//! `List(Content(T))` is then one of the arrays the lists are, and the
//! node writes back the array as written. A variable of an array type
//! is still a leaf of its own beside the list it is.
//!
//! **A call meets a constructor.** A call whose argument's class holds a
//! constructor or a closed number is equal to what the call computes to
//! at it (`reduced`), its proof a congruence the rules read by
//! conversion: `x == [a, b]` gives `contents(x) == [.Initialized(a),
//! .Initialized(b)]`.
//!
//! **A value brought to a constructor** (`constructed`): the closure of
//! the hypotheses read over the value alone, to the round that gives
//! nothing new, and a constructor of its class, with the proofs of the
//! conditions of the instances it names. A search: whoever asks proves
//! the equation as a part of its goal.
//!
//! **What it names for cases.** Where the goal is not proved, the closure
//! names the variable each inverted call in a class with a constructor
//! waits on, and the pairs of numbers the arithmetic did not decide
//! (`splits_named`), and the values it read, where cases look
//! (`calls_read`).
//!
//! **Casts.** Where two calls would be one but at a cast position, the
//! argument of the one is cast to the type the other's has there and read
//! as a node (`language/theory.md`, a field whose type mentions earlier
//! fields; observational type theory's dependent pair), and the closure
//! makes the two one where that node meets the other's argument. Its
//! proof is the congruence over the tuple of the position and the ones
//! whose types read it (`congruence_of_tuple`). A cast that does not
//! compute is no node: its term holds its proof, which the closure has
//! not found when it reads it. Lean's congruence closure for dependent
//! types (Selsam and de Moura, IJCAR 2016) lets a class hold values of
//! two types under `HEq` instead; asking the cast keeps each class at one
//! type, and the injectivity of constructors class by class.
//!
//! The hypotheses are the equations, the differences and the constructors
//! a default branch excludes in scope, a record of them by its fields. A
//! value of a record is read as its constructor at its fields, the
//! positions of a head are read off its type at its own mention, a tuple
//! is a constructor of one case, and a field of a value that waits is the
//! head of that field.
//!
//! **The proof** is a sequence of statements, one for each step of the
//! explanation, written by the rules (`luminus_rules`, `proof.rs`): a
//! hypothesis is its proof, `symmetry` and `transitivity` are calls of the
//! lemmas, a congruence of two calls of a member is over the function of
//! one argument that differs, in turn where several do
//! (`congruence_of_call`, below), a congruence of two values of one
//! constructor or two tuples is the row of their equality, the tuple of
//! the equalities of their fields, and a field of an equation of two
//! constructors is that field of its proof:
//! the row is what `Equal` at a constructor is, read both ways. At a
//! `type` with an index it is the one congruence that types: the
//! constructor over a variable would be of the type at another index. A
//! contradiction is the `match` with no branch on a proof of `Empty`: an
//! equation of two constructors of one type, a difference applied to the
//! proof of its sides, or the equation of a node with a term built over it
//! under constructors, refuted inside a function of that node, where it
//! is a variable, as the rules' unification refutes a cycle.
//! The proof is a term and not a certificate of steps checked by
//! lookups (Z3's proof DAG): injectivity and disjointness are already
//! the rows of `Equal` at constructors, so a checker of steps would
//! state them a second time. Each step is named once and mentioned
//! after, so a step two paths reach is written once.
//! A goal `Empty` is a contradiction of the hypotheses, which the driver
//! asks of any goal not proved (`deciders.rs`): two constructors that
//! meet, a value its own part, or a difference whose sides meet.
//! LUS3002 where the goal is not proved. A goal that waits on a `match`
//! is split by the driver (`cases.rs`), and each case asked here again.
//!
//! **The function of a congruence names nothing of the scope**
//! (`language/syntax.md`, What no lambda captures): the arguments of the
//! call that do not differ are passed first in a tuple, `function (held:
//! H, x: A(held)) { .. }`, by `congruence_with` of the prelude, and the
//! function reads each as a field of `held`; the types of the fields are
//! the callee's binders, and what differs and the result are typed over
//! them (`congruence_of_call`). So a proof the checker writes captures
//! nothing, and a hole decided inside a lambda mentions only what its
//! goal and its hypotheses mention. Where every argument differs, nothing
//! is held, and it is `congruence`. Lean's grind writes the same
//! congruence as `congrArg` of the call applied to the arguments before
//! (`Grind/Proof.lean`, `mkCongrDefaultProof`) or a lemma over every
//! argument (`CongrTheorems.lean`, `mkHCongrWithArity`), never a lambda
//! over the local context; a call here takes its arguments together, so
//! the arguments held are one tuple.
//!
//! Time: the reading of the goal and of the hypotheses that are
//! equations or differences, each value once a level, and each position
//! of a head once, with a lookup of the view of its type; a head of a
//! constructor of a `type` with an index found among those of its member
//! by the nodes of its indices; the closure; and the proof, O(its steps),
//! each a quote of the values it names, a row O(its fields). Space: the
//! nodes.

use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_state::checker::Checker;
use luminus_decide::closure::{
    By, Closed, Closure, Conflict, Constructor, Head, HeadForm, Node, Position, Step,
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

use crate::deciders::{self, Answer, Failure, Proof, Split};
use crate::view::Searching;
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

/// The decider of `Equal` (`deciders.rs`): the arithmetic where it reads
/// the goal, then the closure of the equations in scope.
pub(crate) fn equal(check: &mut Searching<'_, '_>, goal: &deciders::Goal<'_>) -> Stopping<Answer> {
    let arithmetic = crate::decided::arithmetic(check, goal)?;
    if matches!(arithmetic, Answer::Proved(_) | Answer::Waits(_)) || check.searching.is_closing() {
        return Ok(arithmetic);
    }
    Ok(deciders::first_failure(arithmetic, closure(check, goal)?))
}

/// The type `Empty`, where the run has its role.
pub(crate) fn empty_type(check: &mut Asking<'_, '_>) -> Stopping<Option<Value>> {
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
pub(crate) fn closure(
    check: &mut Searching<'_, '_>,
    goal: &deciders::Goal<'_>,
) -> Stopping<Answer> {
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
                    deciders::Said::NotEqual(NotEqual { left, right, place })
                }
                Goal::Empty => deciders::Said::Made(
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
                    .map(deciders::Split::Condition)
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
    goal: &deciders::Goal<'_>,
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

/// A node of the class of a node that is a closed value: a number, or a
/// constructor whose fields are closed. O(the class and what its
/// constructors hold).
fn closed_in_class(
    check: &mut Asking<'_, '_>,
    reader: &Reader,
    node: Node,
) -> Stopping<Option<Node>> {
    for &member in reader.closure.class_of(node) {
        if closed(check, reader, member)? {
            return Ok(Some(member));
        }
    }
    Ok(None)
}

/// Whether a node is a closed value: a number written in binary, or a
/// constructor at closed fields.
// tidy(decides shape): decided equality: a node of the closure that is a literal, as written
// tidy(ends): nodes of the closure, each interned after its arguments: no cycle
fn closed(check: &mut Asking<'_, '_>, reader: &Reader, node: Node) -> Stopping<bool> {
    let mut work = vec![node];
    while let Some(at) = work.pop() {
        match reader.closure.applied(at) {
            None => {
                let value = reader.nodes[at.0 as usize].value;
                if !check.typing().shape(value)?.0.literal().is_some() {
                    return Ok(false);
                }
            }
            Some((head, arguments)) => {
                let Some(constructor) = &reader.closure.head_form(head).constructor else {
                    return Ok(false);
                };
                for (position, &argument) in arguments.iter().enumerate() {
                    if constructor.fields[position] {
                        work.push(argument);
                    }
                }
            }
        }
    }
    Ok(true)
}

/// The proof of an equation of two nodes of one class the closure states
/// to the arithmetic, with its type. Where its explanation reads only
/// hypotheses of the scope, a hole the closure solves, a value any
/// question asked in the scope may read: none where the hole is not
/// solved. Where it reads an instance of a rule with a condition, whose
/// conditions are steps of the proof (`conditional.rs`), a local the last
/// of the steps written names, which stand after them in that proof, as
/// a condition does (`deciders::Goal::named_part`).
fn stated_equal(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    (left, right): (Node, Node),
    steps: &mut Vec<ProofStep>,
) -> Stopping<Option<(Value, Value)>> {
    let type_ = equation_of(&mut check.asking(), reader, lemmas, left, right)?;
    let mut writing = Writing {
        steps: Vec::new(),
        placed: Map::default(),
    };
    let place = proof_of(check, reader, lemmas, &mut writing, left, right)?;
    let after_steps = reader
        .closure
        .explain(left, right)
        .is_some_and(|(explained, _)| {
            explained.iter().any(|step| {
            matches!(step.by, By::Given(place) if reader.equations[place as usize].after_steps)
        })
        });
    if !after_steps {
        return solved_hole(&mut check.asking(), type_, &writing, place);
    }
    let value = Proof {
        steps: writing.steps,
        result: Part::Step(place),
    }
    .placed(steps);
    let named = check.checker.rules.writing().proof_binder(type_);
    steps.push(ProofStep {
        type_: Part::Value(type_),
        value,
        names: Some(named),
    });
    Ok(Some((Value::Local(named), type_)))
}

/// A hole of a type solved by the steps written, the last at `place`:
/// its value and its type, or none where the rules refuse the proof.
fn solved_hole(
    check: &mut Asking<'_, '_>,
    type_: Value,
    writing: &Writing,
    place: usize,
) -> Stopping<Option<(Value, Value)>> {
    let (hole, typed) = check.checker.rules.writing().hole_of(type_)?;
    let written = match check.checker.rules.writing().solve_proof(
        hole,
        &[],
        &writing.steps,
        &Part::Step(place),
    ) {
        Ok(written) => written.refused_as_none(),
        Err(refusal) => Err(refusal).refused_as_none(),
    };
    match written {
        Ok(Some(())) => Ok(Some((check.typing().value(&typed)?, type_))),
        // What waits passes up, once the hole is given up.
        given_up => {
            check.typing().give_up_entry(hole)?;
            given_up?;
            Ok(None)
        }
    }
}

/// The compared arguments of a call that the closure proves equal to
/// closed values, each with its position, its node and the closed node.
fn closed_arguments(
    check: &mut Asking<'_, '_>,
    reader: &Reader,
    node: Node,
) -> Stopping<Vec<(usize, Node, Node)>> {
    let Some((head, arguments)) = reader.closure.applied(node) else {
        return Ok(Vec::new());
    };
    let arguments = arguments.to_vec();
    let mut replaced = Vec::new();
    for (position, &argument) in arguments.iter().enumerate() {
        if !replaced_alone(reader, head, position) {
            continue;
        }
        if let Some(closed) = closed_in_class(check, reader, argument)?
            && closed != argument
        {
            replaced.push((position, argument, closed));
        }
    }
    Ok(replaced)
}

/// A call with arguments replaced by nodes of their classes, each a
/// position, the node and the node in its place: the proof that the call
/// is the call on those, a congruence, its type, and where `computes`
/// the node of what that call computes to, the right side of the
/// equation, which conversion reads. None where it computes to nothing
/// new, or where the rules refuse the proof.
fn on_values(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    node: Node,
    replaced: &[(usize, Node, Node)],
    computes: bool,
) -> Stopping<Option<(Given, Option<Node>)>> {
    let Some((head, arguments)) = reader.closure.applied(node) else {
        return Ok(None);
    };
    let arguments = arguments.to_vec();
    let value_of = |reader: &Reader, at: Node| reader.nodes[at.0 as usize].value;
    let left_values: Vec<Value> = arguments.iter().map(|&at| value_of(reader, at)).collect();
    let mut right_values = left_values.clone();
    let mut right_nodes = arguments.clone();
    for &(position, _, value) in replaced {
        right_values[position] = value_of(reader, value);
        right_nodes[position] = value;
    }
    let Calls::Member(import) = reader.callees[head.0 as usize].kind else {
        return Ok(None);
    };
    let on_values = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(import),
        &right_values,
    )?
    .0;
    let of = reader.nodes[node.0 as usize].type_;
    let (computed, right) = match computes {
        true => {
            let computed = intern(check, reader, on_values, of)?;
            // A call that computes to nothing new is the congruence the
            // closure takes.
            let same = reader
                .closure
                .applied(computed)
                .is_some_and(|(at, nodes)| at == head && nodes == right_nodes.as_slice());
            if same || reader.closure.equal(node, computed) {
                return Ok(None);
            }
            (Some(computed), reader.nodes[computed.0 as usize].value)
        }
        false => (None, on_values),
    };
    let read = &reader.nodes[node.0 as usize];
    let (of, atom) = (read.type_, read.value);
    let Some(callee) = read.callee else {
        return Ok(None);
    };
    let mut writing = Writing {
        steps: Vec::new(),
        placed: Map::default(),
    };
    let mut proofs = Vec::with_capacity(replaced.len());
    for &(position, argument, value) in replaced {
        let place = proof_of(check, reader, lemmas, &mut writing, argument, value)?;
        proofs.push((position as u32, place));
    }
    let called = Called {
        import,
        callee,
        result: of,
    };
    let place = congruence_over(
        check,
        lemmas,
        &mut writing,
        &called,
        (left_values, atom),
        (&right_values, on_values),
        &proofs,
    )?;
    let type_ = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, atom, right],
    )?
    .0;
    Ok(
        solved_hole(&mut check.asking(), type_, &writing, place)?.map(|(proof, type_)| {
            (
                Given {
                    proof,
                    type_,
                    after_steps: false,
                },
                computed,
            )
        }),
    )
}

/// Each call with a compared argument whose class holds a constructor or
/// a closed number, made equal to what the call computes to there
/// (`language/proofs.md`, Decided equality, Constructors): `x == [a, b]`
/// gives `contents(x) == [.Initialized(a), .Initialized(b)]`; where none
/// does, a call of the class at which a rule of computation reads the
/// call on (`stepped_in_class`). Each call with each choice of values
/// once; whether one was made. O(the calls, each argument's class, and
/// what a call made computes to).
fn reduced(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    exchange: &mut Exchange,
) -> Stopping<bool> {
    let mut new = false;
    let count = reader.nodes.len();
    for at in 0..count {
        let node = Node(at as u32);
        let Some((head, arguments)) = reader.closure.applied(node) else {
            continue;
        };
        let form = reader.closure.head_form(head);
        if form.constructor.is_some()
            || !matches!(reader.callees[head.0 as usize].kind, Calls::Member(_))
        {
            continue;
        }
        let arguments = arguments.to_vec();
        let mut replaced = Vec::new();
        // A node of the class of an argument is of its type, so a cast
        // position takes it as a compared one does.
        for (position, &argument) in arguments.iter().enumerate() {
            if !replaced_alone(reader, head, position) {
                continue;
            }
            // A closed argument is what its class can give; a closed value
            // computes the call the furthest.
            if closed(&mut check.asking(), reader, argument)? {
                continue;
            }
            let value = match closed_in_class(&mut check.asking(), reader, argument)? {
                Some(closed) => Some(closed),
                None => reader.closure.constructor_in(argument),
            };
            if let Some(value) = value
                && value != argument
            {
                replaced.push((position, argument, value));
            }
        }
        // Where no argument's class holds a value, a call in it at which
        // the call is read on by a rule of computation, as
        // `at_offset(first, 1)` where `first == at_offset(at, 0)`, which
        // the laws of addresses read as `at_offset(at, 1)`: one argument
        // at a time, the first call of its class that gives something new.
        if replaced.is_empty() {
            if let Some(made) =
                stepped_in_class(check, reader, lemmas, exchange, node, head, &arguments)?
            {
                let (given, computed) = made;
                let place = reader.closure.equation(node, computed);
                debug_assert_eq!(place as usize, reader.equations.len());
                reader.equations.push(given);
                new = true;
            }
            continue;
        }
        let key: Vec<u32> = std::iter::once(node.0)
            .chain(replaced.iter().map(|&(_, _, value)| value.0))
            .collect();
        if !exchange.reduced.insert(key) {
            continue;
        }
        if let Some((given, Some(computed))) =
            on_values(check, reader, lemmas, node, &replaced, true)?
        {
            let place = reader.closure.equation(node, computed);
            debug_assert_eq!(place as usize, reader.equations.len());
            reader.equations.push(given);
            new = true;
        }
    }
    Ok(new)
}

/// A call read at a call of the class of one of its compared arguments,
/// where what it computes to there is new: the proof and the node, as
/// `on_values` gives them. Each call with each choice once. O(the
/// compared arguments, each the calls of its class).
fn stepped_in_class(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    exchange: &mut Exchange,
    node: Node,
    head: Head,
    arguments: &[Node],
) -> Stopping<Option<(Given, Node)>> {
    for (position, &argument) in arguments.iter().enumerate() {
        if !replaced_alone(reader, head, position) {
            continue;
        }
        let members: Vec<Node> = reader.closure.class_of(argument).to_vec();
        for member in members {
            if member == argument || reader.closure.applied(member).is_none() {
                continue;
            }
            // Kept apart from the keys of the values in place (`reduced`).
            let key = vec![u32::MAX, node.0, position as u32, member.0];
            if !exchange.reduced.insert(key) {
                continue;
            }
            // Only where a rule of computation steps the call read there:
            // any other call of the class gives a congruence the closure
            // has, and reading each would make the nodes it reads again.
            if !stepped_there(&mut check.asking(), reader, node, position, member)? {
                continue;
            }
            let replaced = [(position, argument, member)];
            if let Some((given, Some(computed))) =
                on_values(check, reader, lemmas, node, &replaced, true)?
            {
                return Ok(Some((given, computed)));
            }
        }
    }
    Ok(None)
}

/// Whether a rule of computation steps the call of `node` with the
/// argument at `position` read as `member` (`Check::rule_read`). O(the
/// arguments, and one walk of the tree of the head's rules).
fn stepped_there(
    check: &mut Asking<'_, '_>,
    reader: &Reader,
    node: Node,
    position: usize,
    member: Node,
) -> Stopping<bool> {
    let Some((head, arguments)) = reader.closure.applied(node) else {
        return Ok(false);
    };
    let Calls::Member(import) = reader.callees[head.0 as usize].kind else {
        return Ok(false);
    };
    let mut values: Vec<Value> = arguments
        .iter()
        .map(|at| reader.nodes[at.0 as usize].value)
        .collect();
    values[position] = reader.nodes[member.0 as usize].value;
    let Some((value, _)) = luminus_checker_asking::unify::applied(
        check,
        luminus_rules::Callee::Member(import),
        &values,
    )
    .refused_as_none()?
    else {
        return Ok(false);
    };
    Ok(check.checker.rules.converting().rule_read(value)?.is_some())
}

/// The lemmas of the library a proof is written with; none where the
/// library has them not.
fn lemmas(check: &mut Searching<'_, '_>) -> Stopping<Option<Lemmas>> {
    let mention =
        |check: &mut Searching<'_, '_>, name: Role| -> Stopping<Option<(Import, Value)>> {
            let Some(played) = check.checker.members.offered(name) else {
                return Ok(None);
            };
            let import = played.target(check.checker);
            Ok(Some((
                import,
                luminus_checker_asking::unify::applied(
                    &mut check.asking(),
                    luminus_rules::Callee::Member(import),
                    &[],
                )?
                .0,
            )))
        };
    let (
        Some((equal, _)),
        Some((_, symmetry)),
        Some((_, transitivity)),
        Some((_, congruence)),
        Some((_, congruence_with)),
        Some((_, empty)),
    ) = (
        mention(check, Role::Equal)?,
        mention(check, Role::Symmetry)?,
        mention(check, Role::Transitivity)?,
        mention(check, Role::Congruence)?,
        mention(check, Role::CongruenceWith)?,
        mention(check, Role::Empty)?,
    )
    else {
        return Ok(None);
    };
    let equal_arrays = mention(check, Role::EqualContentsGiveEqualArrays)?.map(|(_, value)| value);
    Ok(Some(Lemmas {
        equal,
        symmetry,
        transitivity,
        congruence,
        congruence_with,
        empty,
        equal_arrays,
    }))
}

/// Whether a value is a member of the library, unapplied.
fn is_member(check: &mut Asking<'_, '_>, value: Value, name: Role) -> Stopping<bool> {
    let Some(played) = check.checker.members.offered(name) else {
        return Ok(false);
    };
    let Some((mentioned, None)) = luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        value,
    )?
    else {
        return Ok(false);
    };
    Ok(played.is(mentioned.block, mentioned.member))
}

/// What a search found.
enum Searched {
    /// The proof: its steps and its value.
    Found(Vec<ProofStep>, Part),
    /// This budget was spent: nothing is known.
    Stopped(Budget),
    /// Not proved: where the two sides differ, the
    /// values of the calls the closure read, where cases look, and the
    /// splits it names.
    Unproved(Place, Vec<Value>, Vec<Split>),
}

/// What the closure read of a scope: whether it closed, what it and the
/// arithmetic told each other, and the problem the arithmetic holds.
struct Scope {
    closed: Closed,
    exchange: Exchange,
    held: crate::held::Held,
}

/// The hypotheses given to a reader that holds the values asked of, the
/// calls those values and the equations write met as written, and the
/// closure and the arithmetic closed together with the rules with a
/// condition, until the goal, where there is one, is proved or nothing
/// is new (`exchanged`).
fn read_scope(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    hypotheses: &[(Value, Value)],
    (asked_of, goal): (&[Value], Option<(Node, Node)>),
    (asked, matching): (&deciders::Goal<'_>, &mut crate::conditional::Matching),
) -> Stopping<Scope> {
    for &(proof, type_) in hypotheses {
        given(check, reader, proof, type_)?;
    }
    // The calls the values asked of and the equations write, which the
    // rules with a condition meet as written.
    let mut sides = asked_of.to_vec();
    for &(_, type_) in hypotheses {
        if let Some([_, left, right]) = check.checker.rules.converting().equal_sides(type_)? {
            sides.extend([left, right]);
        }
    }
    for side in sides {
        written_calls(check, reader, side)?;
    }
    let mut exchange = Exchange::default();
    exchange.hypotheses_given(check, reader, 0)?;
    // The arithmetic the pairs are asked of, read where one is.
    let mut held = crate::held::Held::new();
    let closed = exchanged(
        check,
        reader,
        lemmas,
        (hypotheses, &mut held),
        &mut exchange,
        goal,
        (asked, Some(matching)),
    )?;
    Ok(Scope {
        closed,
        exchange,
        held,
    })
}

/// What the closure finds a value to be built by
/// (`language/proofs.md`, Contents: each cell read off a list of
/// contents brought to a constructor where it can).
pub(crate) enum Constructed {
    /// A value headed by a constructor that the closure, with the rules
    /// in scope, holds equal to the value asked of, and the proofs of the
    /// conditions of the instances it was read off, which it names: the
    /// steps before any that mentions it.
    Found(Value, Vec<ProofStep>),
    /// No constructor is in its class.
    None,
    /// This budget was spent: nothing is known.
    Stopped(Budget),
}

/// The value of a constructor the closure of the hypotheses of `goal`
/// holds equal to `value` of type `of`, the rules with a condition read
/// at its calls in its rounds: a search, which proposes the constructor;
/// whoever asks proves the equation as a part of its goal, so the
/// closure that decides it is the one that decides every equation.
///
/// Time: the closure's (`search`), with no goal, to the round that gives
/// nothing new; a lookup of the class of the value.
pub(crate) fn constructed(
    check: &mut Searching<'_, '_>,
    goal: &deciders::Goal<'_>,
    of: Value,
    value: Value,
) -> Stopping<Constructed> {
    let Some(lemmas) = lemmas(check)? else {
        return Ok(Constructed::None);
    };
    let hypotheses = goal.hypotheses(check)?;
    let mut matching = crate::conditional::Matching::default();
    matching.facts = crate::token_facts::Facts::default();
    let found = check.nested(|check| -> Stopping<Result<Option<Value>, Budget>> {
        let mut reader = new_reader();
        let node = intern(check, &mut reader, value, of)?;
        let Scope { closed, .. } = read_scope(
            check,
            &mut reader,
            &lemmas,
            &hypotheses,
            (&[value], None),
            (goal, &mut matching),
        )?;
        Ok(match closed {
            Closed::Stopped => Err(Budget::Merges),
            // A scope that contradicts proves the goal by its
            // contradiction, which the driver asks where this fails.
            Closed::Contradiction(_) => Ok(None),
            Closed::Consistent => Ok(reader
                .closure
                .constructor_in(node)
                .map(|found| reader.value_of(found))),
        })
    })?;
    let mut steps = matching.steps;
    if let Some(budget) = steps.stopped {
        return Ok(Constructed::Stopped(budget));
    }
    Ok(match found {
        Err(budget) => Constructed::Stopped(budget),
        Ok(None) => Constructed::None,
        Ok(Some(found)) => {
            let mut conditions = Vec::new();
            steps.proof_placed(&mut conditions);
            Constructed::Found(found, conditions)
        }
    })
}

/// The closure of the hypotheses and the goal, and the proof it finds.
// tidy(decides converts_with_parts_open): decided equality reads a goal: two sides that convert
fn search(
    check: &mut Searching<'_, '_>,
    lemmas: &Lemmas,
    opened: &Opened,
    hypotheses: &[(Value, Value)],
    rules: (&deciders::Goal<'_>, &mut crate::conditional::Matching),
) -> Stopping<Searched> {
    // Two sides that convert are one: `.Reflexivity`, as a proof written
    // by hand is, whatever the closure reads of them. So are two proofs of
    // one proposition, whatever builds them: there `Equal` is `Unit`
    // (`Check::values_at`), which the rules read `.Reflexivity` at.
    if let Goal::Equal { of, left, right } = opened.goal
        && (matches!(
            check.checker.rules.converting().values_at(of)?,
            Some(luminus_rules::ValuesAt::One)
        ) || check.asking().converts_with_parts_open(left, right)?)
    {
        return Ok(Searched::Found(
            Vec::new(),
            Part::Value(reflexivity(&mut check.asking(), lemmas, opened)?),
        ));
    }
    let mut reader = new_reader();
    let (goal, sides) = match opened.goal {
        Goal::Equal { of, left, right } => {
            let left_node = intern(check, &mut reader, left, of)?;
            let right_node = intern(check, &mut reader, right, of)?;
            (Some((left_node, right_node)), vec![left, right])
        }
        Goal::Empty => (None, Vec::new()),
    };
    let (asked, matching) = rules;
    let Scope {
        closed,
        mut exchange,
        mut held,
    } = read_scope(
        check,
        &mut reader,
        lemmas,
        hypotheses,
        (&sides, goal),
        (asked, &mut *matching),
    )?;
    if let Some(budget) = matching.steps.stopped {
        return Ok(Searched::Stopped(budget));
    }
    // What was stated to the arithmetic stands after the conditions its
    // explanations read, and before the proof that reads it.
    matching.steps.place(exchange.take_steps());
    let conflict = match closed {
        Closed::Contradiction(conflict) => Some(conflict),
        Closed::Stopped => return Ok(Searched::Stopped(Budget::Merges)),
        Closed::Consistent => None,
    };
    let mut writing = Writing {
        steps: Vec::new(),
        placed: Map::default(),
    };
    let result = match (conflict, goal) {
        (Some(conflict), _) => {
            let empty = refuted(check, &mut reader, lemmas, &mut writing, &conflict)?;
            match opened.goal {
                Goal::Empty => empty,
                Goal::Equal { of, left, right } => {
                    let motive = luminus_checker_asking::unify::applied(
                        &mut check.asking(),
                        luminus_rules::Callee::Member(lemmas.equal),
                        &[of, left, right],
                    )?
                    .0;
                    Part::NoBranch {
                        scrutinee: Box::new(empty),
                        motive: Box::new(Part::Value(motive)),
                    }
                }
            }
        }
        (None, Some((left, right))) if left == right => {
            Part::Value(reflexivity(&mut check.asking(), lemmas, opened)?)
        }
        (None, Some((left, right))) if reader.closure.equal(left, right) => {
            let (steps, last) = reader.closure.explain(left, right).expect("one class");
            let place = written(check, &reader, lemmas, &mut writing, &steps, last)?;
            Part::Step(place)
        }
        (None, Some((left, right))) => {
            let splits = splits_named(
                check,
                &reader,
                lemmas,
                (hypotheses, &mut held, asked),
                &exchange,
                &[left, right],
            )?;
            let read = calls_read(&reader);
            return Ok(Searched::Unproved(
                differ_at(&reader, left, right),
                read,
                splits,
            ));
        }
        (None, None) => {
            // A contradiction is asked of the differences and exclusions.
            let mut roots = Vec::new();
            for place in 0..reader.differences.len() as u32 {
                let (left, right) = reader.closure.difference_given(place);
                roots.extend([left, right]);
            }
            for place in 0..reader.exclusions.len() as u32 {
                roots.push(reader.closure.exclusion_given(place));
            }
            let splits = splits_named(
                check,
                &reader,
                lemmas,
                (hypotheses, &mut held, asked),
                &exchange,
                &roots,
            )?;
            let read = calls_read(&reader);
            return Ok(Searched::Unproved(Place(None), read, splits));
        }
    };
    Ok(Searched::Found(writing.steps, result))
}

/// What the closure and the arithmetic told each other in one search
/// (`language/proofs.md`, Decided equality, Two procedures).
#[derive(Default)]
pub(crate) struct Exchange {
    /// The equations of numbers stated to the arithmetic, each a local
    /// a step of `steps` names and its type.
    shared: Vec<(Value, Value)>,
    /// The steps that prove what was stated, not yet taken into the proof
    /// of the goal, which they stand before (`take_steps`).
    steps: Vec<ProofStep>,
    /// Of each node, an earlier node the arithmetic knows it equal to:
    /// a forest whose trees are what it knows, by a hypothesis it reads,
    /// an equation stated or one it proved.
    known: Vec<u32>,
    /// The nodes that are atoms the arithmetic read, or a number asked
    /// of it: with what it interprets, the terms the two share
    /// (`read_by_the_arithmetic`). None where nothing read the atoms,
    /// and every number is one.
    // tidy(table): no answer: the nodes the arithmetic read as atoms, or a number asked of it, in
    // one search
    atoms: Option<Set<Node>>,
    /// Whether the arithmetic reads each node as more than an atom
    /// (`Check::read_as_more_than_an_atom`).
    // tidy(table): an answer read again: whether the arithmetic reads a node as more than an atom,
    // by the node of the one reader of the search, whose value and type the search does not change
    interpreted: Map<Node, bool>,
    /// Each pair of numbers asked of the arithmetic, with how many
    /// equations had been stated when it was asked: asked again only once
    /// more are.
    // tidy(table): an answer read again: a pair asked of the arithmetic, with how many equations
    // were stated when it was asked: asked again once more are, so the answer stands only over what
    // it read
    asked: Map<(Node, Node), usize>,
    /// The pairs of calls asked cast.
    cast: Vec<(Node, Node)>,
    /// The pairs asked of the arithmetic that it did not prove equal.
    undecided: Vec<(Node, Node)>,
    /// Each call made equal to what it computes to, with the nodes put
    /// in place of its arguments (`reduced`).
    // tidy(table): no answer: the calls made equal to what they compute to, so each is made once
    reduced: Set<Vec<u32>>,
    /// Whether each node is of a number type the arithmetic reads.
    // tidy(table): an answer read again: whether a node is of a number type the arithmetic reads,
    // by the node of the one reader of the search, whose type the search does not change
    numbers: Map<Node, bool>,
    /// The view of the type of each node that is no number, where it has
    /// one: the arithmetic reads a value of it by its number.
    // tidy(table): an answer read again: the view of the type of a node, by the node of the one
    // reader of the search, whose type the search does not change
    views: Map<Node, Option<luminus_checker_asking::views::ViewOf>>,
}

impl Exchange {
    /// An exchange whose arithmetic reads a problem: the nodes it shares
    /// are the atoms of that problem (`atom_read`) and what it
    /// interprets.
    pub(crate) fn of_a_reading() -> Self {
        Self {
            atoms: Some(Set::default()),
            ..Self::default()
        }
    }

    /// A node the arithmetic read as an atom of its problem.
    pub(crate) fn atom_read(&mut self, node: Node) {
        if let Some(atoms) = self.atoms.as_mut() {
            atoms.insert(node);
        }
    }

    /// The equations stated to the arithmetic, from the place given on.
    fn shared_from(&self, place: usize) -> &[(Value, Value)] {
        &self.shared[place..]
    }

    /// The steps that prove the equations stated since they were last
    /// taken: they stand in the proof of the goal before what reads them.
    fn take_steps(&mut self) -> Vec<ProofStep> {
        std::mem::take(&mut self.steps)
    }

    /// How many equations were stated to the arithmetic.
    fn shared_count(&self) -> usize {
        self.shared.len()
    }

    fn root(&mut self, node: Node) -> u32 {
        while self.known.len() <= node.0 as usize {
            self.known.push(self.known.len() as u32);
        }
        let mut at = node.0;
        while self.known[at as usize] != at {
            let up = self.known[at as usize];
            self.known[at as usize] = self.known[up as usize];
            at = up;
        }
        at
    }

    /// Records that the arithmetic knows two nodes equal: whether it did
    /// not before.
    fn know(&mut self, left: Node, right: Node) -> bool {
        let (left, right) = (self.root(left), self.root(right));
        if left == right {
            return false;
        }
        let (low, high) = if left < right {
            (left, right)
        } else {
            (right, left)
        };
        self.known[high as usize] = low;
        true
    }

    /// Records that the arithmetic reads the equations given to the
    /// closure from the place given on, which are hypotheses: it knows
    /// their sides equal, those of a type with a view by their numbers
    /// (`decided.rs`, `through_views`), and is not told them again.
    fn hypotheses_given(
        &mut self,
        check: &mut Searching<'_, '_>,
        reader: &Reader,
        from: u32,
    ) -> Stopping<()> {
        for place in from..reader.closure.given_count() {
            let (left, right) = reader.closure.given(place);
            if self.is_number(check, reader, left)? || self.view(check, reader, left)?.is_some() {
                self.know(left, right);
            }
        }
        Ok(())
    }

    /// The view of the type of a node that is no number, where it has
    /// one. Asked of the table once for each node.
    fn view(
        &mut self,
        check: &mut Searching<'_, '_>,
        reader: &Reader,
        node: Node,
    ) -> Stopping<Option<luminus_checker_asking::views::ViewOf>> {
        if let Some(&view) = self.views.get(&node) {
            return Ok(view);
        }
        let view = match self.is_number(check, reader, node)? {
            true => None,
            false => luminus_checker_asking::views::view_of(
                &mut check.asking(),
                reader.nodes[node.0 as usize].type_,
            )?,
        };
        self.views.insert(node, view);
        Ok(view)
    }

    fn is_number(
        &mut self,
        check: &mut Searching<'_, '_>,
        reader: &Reader,
        node: Node,
    ) -> Stopping<bool> {
        if let Some(&number) = self.numbers.get(&node) {
            return Ok(number);
        }
        let number = is_number_type(check, reader.nodes[node.0 as usize].type_)?;
        self.numbers.insert(node, number);
        Ok(number)
    }

    /// Whether the arithmetic reads a node as more than an atom: a
    /// number, an operation, a quotient. Asked of the reading once.
    fn is_interpreted(
        &mut self,
        check: &mut Searching<'_, '_>,
        reader: &Reader,
        node: Node,
    ) -> Stopping<bool> {
        if let Some(&interpreted) = self.interpreted.get(&node) {
            return Ok(interpreted);
        }
        let read = &reader.nodes[node.0 as usize];
        let interpreted = check
            .checker
            .rules
            .converting()
            .read_as_more_than_an_atom(read.type_, read.value)?;
        self.interpreted.insert(node, interpreted);
        Ok(interpreted)
    }

    /// The terms the closure and the arithmetic share (Nelson and Oppen's
    /// shared variables, after purification): the atoms the arithmetic
    /// read, the numbers it was asked of, each node of a number it
    /// interprets, and the numbers such a node is made of, which it reads
    /// as atoms of their own. A value of a type with a view is read by its
    /// number: one asked of, and one a node read is made of, as `x` in
    /// `natural(x)`. With no reading, every number and every value of a
    /// type with a view. A node's arguments are read before it, so one
    /// walk from the last node marks them. O(the nodes), each asked of the
    /// reading and of the table of views once.
    fn read_by_the_arithmetic(
        &mut self,
        check: &mut Searching<'_, '_>,
        reader: &Reader,
    ) -> Stopping<Vec<bool>> {
        let count = reader.nodes.len();
        let mut read = vec![false; count];
        for at in (0..count).rev() {
            let node = Node(at as u32);
            let number = self.is_number(check, reader, node)?;
            if !number && self.view(check, reader, node)?.is_none() {
                read[at] = false;
                continue;
            }
            let Some(atoms) = &self.atoms else {
                read[at] = true;
                continue;
            };
            let atom = atoms.contains(&node);
            if !number {
                read[at] = read[at] || atom;
                continue;
            }
            let interpreted = self.is_interpreted(check, reader, node)?;
            read[at] = read[at] || atom || interpreted;
            let Some((_, arguments)) = reader.closure.applied(node) else {
                continue;
            };
            if read[at] {
                for &argument in arguments {
                    if interpreted || self.view(check, reader, argument)?.is_some() {
                        read[argument.0 as usize] = true;
                    }
                }
            }
        }
        Ok(read)
    }
}

/// Whether a type is a number the arithmetic reads: the `Natural`, the
/// `Integer`, a fraction type.
fn is_number_type(check: &mut Searching<'_, '_>, type_: Value) -> Stopping<bool> {
    Ok(matches!(
        check
            .checker
            .rules
            .converting()
            .numeric(type_)
            .refused_as_none()?,
        Some(Numeric::Natural | Numeric::Integer | Numeric::Part | Numeric::Rational)
    ))
}

/// Whether the arithmetic is asked of two arguments of a type where they
/// alone keep two calls apart (`Position::Compared`, `number`): a number
/// it reads, or a type with a view, whose values it reads by their
/// numbers (`language/proofs.md`, Two procedures).
fn is_asked_of_the_arithmetic(check: &mut Searching<'_, '_>, type_: Value) -> Stopping<bool> {
    Ok(is_number_type(check, type_)?
        || luminus_checker_asking::views::view_of(&mut check.asking(), type_)?.is_some())
}

/// What the arithmetic is asked of for a pair of nodes that would make
/// two calls one (`Closure::numbers_asked`): the type and the two values,
/// the nodes' own where they are numbers, and where their type has a view
/// their numbers through it, with the view (`language/proofs.md`, Two
/// procedures: an equation of a type with a view is read through the
/// view). Three lookups and two applications for a view.
fn numbers_of_pair(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    left: Node,
    right: Node,
) -> Stopping<([Value; 3], Option<luminus_checker_asking::views::ViewOf>)> {
    let (of, one, other) = (
        reader.nodes[left.0 as usize].type_,
        reader.nodes[left.0 as usize].value,
        reader.nodes[right.0 as usize].value,
    );
    if is_number_type(check, of)? {
        return Ok(([of, one, other], None));
    }
    let Some(view) = luminus_checker_asking::views::view_of(&mut check.asking(), of)? else {
        return Ok(([of, one, other], None));
    };
    let one = luminus_checker_asking::views::number(&mut check.asking(), view, one)?;
    let other = luminus_checker_asking::views::number(&mut check.asking(), view, other)?;
    Ok(([view.system, one, other], Some(view)))
}

/// The closure and the arithmetic, each told what the other found until
/// neither finds more (Nelson and Oppen, "Simplification by cooperating
/// decision procedures", TOPLAS 1(2), 1979). Where a pair is asked of
/// the arithmetic, of each class the closure makes, each node the two
/// share is stated equal to the first of its class first, a proof the
/// closure writes (`shared`), so `Equal(.Some(a), .Some(b + 1))` gives
/// the arithmetic `a == b + 1`. Each pair of numbers
/// that would make two calls one (`Closure::numbers_asked`, the care
/// graph of cvc5) is asked of the arithmetic with the hypotheses and what
/// was stated, and an equation it proves is given back to the closure
/// with its `decided` term. Arguments of two calls one but at a cast
/// position are cast (`arguments_cast`). Only equalities are shared:
/// a disjunction of them is split by cases (`cases.rs`).
///
/// Each round merges a class or ends, so the rounds are at most the
/// classes of numbers; a round is one close of the closure and one
/// search of the arithmetic for each pair asked anew or since more was
/// stated. It ends where the goal's two sides meet, at a contradiction,
/// or at the budget of merges.
fn exchanged(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    (hypotheses, held): (&[(Value, Value)], &mut crate::held::Held),
    exchange: &mut Exchange,
    goal: Option<(Node, Node)>,
    (asked, mut matching): (
        &deciders::Goal<'_>,
        Option<&mut crate::conditional::Matching>,
    ),
) -> Stopping<Closed> {
    loop {
        match reader.closure.close(check.checker.rules.limits().merges) {
            Closed::Consistent => {}
            stopped @ (Closed::Contradiction(_) | Closed::Stopped) => return Ok(stopped),
        }
        if let Some((left, right)) = goal
            && reader.closure.equal(left, right)
        {
            return Ok(Closed::Consistent);
        }
        let mut new = reduced(check, reader, lemmas, exchange)?;
        // What the arithmetic is asked of, it reads: the closure tells it
        // what it proves of the terms they share first, and only where
        // something is asked.
        let numbers_asked = reader.closure.numbers_asked();
        if !numbers_asked.is_empty() {
            for &(left, right) in &numbers_asked {
                exchange.atom_read(left);
                exchange.atom_read(right);
            }
            shared(check, reader, lemmas, exchange)?;
        }
        for (left, right) in numbers_asked {
            if exchange.asked.get(&(left, right)) == Some(&exchange.shared.len()) {
                continue;
            }
            exchange.asked.insert((left, right), exchange.shared.len());
            let pair = Pair {
                held: &mut *held,
                asked,
                hypotheses,
                shared: &exchange.shared,
            };
            if let Some(proof) = numbers_equal(check, reader, lemmas, pair, left, right)? {
                exchange.know(left, right);
                let place = reader.closure.equation(left, right);
                debug_assert_eq!(place as usize, reader.equations.len());
                reader.equations.push(proof);
                new = true;
            } else if !exchange.undecided.contains(&(left, right)) {
                exchange.undecided.push((left, right));
            }
        }
        // Two calls one but at a cast position: the argument of the one
        // cast to the type of the other's, read as a node.
        for (left, right) in reader.closure.casts_asked() {
            if exchange.cast.contains(&(left, right)) {
                continue;
            }
            exchange.cast.push((left, right));
            if let Some(casts) = arguments_cast(check, reader, left, right)? {
                reader.closure.cast_congruence(left, right, casts);
                new = true;
            }
        }
        // The rules with a condition, matched modulo the classes as they
        // stand; each instance an equation given.
        if let Some(matching) = matching.as_deref_mut() {
            if crate::conditional::instances(check, asked, reader, matching)? {
                new = true;
            }
            // What the checker knows of the tokens at the nodes read
            // (`token_facts.rs`): instances of the same rounds.
            if crate::token_facts::instances(check, reader, &mut matching.facts)? {
                new = true;
            }
            if matching.facts.tried() as u64 > check.checker.rules.limits().merges {
                matching.steps.stopped = Some(Budget::Merges);
            }
            if matching.steps.stopped.is_some() {
                return Ok(Closed::Consistent);
            }
        }
        if !new {
            return Ok(Closed::Consistent);
        }
    }
}

/// The values the closure read that are no constructor, each once: what
/// a `match` may wait on, where cases look first (`Failure::Refuted`,
/// `read`), so that they walk no term twice. O(the nodes).
fn calls_read(reader: &Reader) -> Vec<Value> {
    (0..reader.nodes.len())
        .filter(|&at| {
            reader
                .closure
                .applied(Node(at as u32))
                .is_none_or(|(head, _)| reader.closure.head_form(head).constructor.is_none())
        })
        .map(|at| reader.nodes[at].value)
        .collect()
}

/// The nodes under the roots: each node of the class of one, and each
/// argument of such a node, down. Only a pair of numbers among them can
/// make two calls one that bear on what the roots ask. O(the nodes).
// tidy(ends): each node once, by `below`
fn below_roots(reader: &Reader, roots: &[Node]) -> Vec<bool> {
    let mut below = vec![false; reader.nodes.len()];
    let mut work: Vec<Node> = roots.to_vec();
    while let Some(node) = work.pop() {
        if below[node.0 as usize] {
            continue;
        }
        for &member in reader.closure.class_of(node) {
            if below[member.0 as usize] {
                continue;
            }
            below[member.0 as usize] = true;
            if let Some((_, arguments)) = reader.closure.applied(member) {
                work.extend(arguments.iter().copied());
            }
        }
    }
    below
}

/// The splits the closure names for cases where it does not prove its
/// goal (`deciders::Split`): first the variable each inverted call waits
/// on, where the call is in a class with a constructor; then each pair
/// of numbers the arithmetic proves neither equal nor apart and the
/// closure did not make one, under the roots (`below_roots`). O(the calls in a class with a constructor, each inverted
/// once by `cases::inverse`, and the pairs).
fn splits_named(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    (hypotheses, held, asked): (
        &[(Value, Value)],
        &mut crate::held::Held,
        &deciders::Goal<'_>,
    ),
    exchange: &Exchange,
    roots: &[Node],
) -> Stopping<Vec<Split>> {
    let mut splits = Vec::new();
    let mut inverted: Vec<Local> = Vec::new();
    for at in 0..reader.nodes.len() {
        let node = Node(at as u32);
        let Some((head, _)) = reader.closure.applied(node) else {
            continue;
        };
        if reader.closure.head_form(head).constructor.is_some()
            || reader.closure.constructor_in(node).is_none()
        {
            continue;
        }
        let call = reader.nodes[at].value;
        if let Some((variable, _)) = crate::cases::inverse(check, call)?
            && !inverted.contains(&variable)
        {
            inverted.push(variable);
            splits.push(Split::Inverted(variable));
        }
    }
    let below = below_roots(reader, roots);
    for &(left, right) in &exchange.undecided {
        if reader.closure.equal(left, right) || !(below[left.0 as usize] || below[right.0 as usize])
        {
            continue;
        }
        // Two numbers the arithmetic proves apart need no split.
        let pair = Pair {
            held: &mut *held,
            asked,
            hypotheses,
            shared: &exchange.shared,
        };
        if numbers_apart(check, reader, lemmas, pair, left, right)? {
            continue;
        }
        // Two values of a type with a view are split on their numbers,
        // whose equation the arithmetic reads in each branch.
        let ([of, left, right], _) = numbers_of_pair(check, reader, left, right)?;
        splits.push(Split::Equality { of, left, right });
    }
    Ok(splits)
}

/// States to the arithmetic, of each class, each term the two share
/// (`Exchange::read_by_the_arithmetic`) it does not know equal to the
/// first of its class; of two values of a type with a view, that their
/// numbers are equal (`Role::ViewEqual`). O(the nodes, and the
/// explanation of each equation stated).
fn shared(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    exchange: &mut Exchange,
) -> Stopping<()> {
    let read = exchange.read_by_the_arithmetic(check, reader)?;
    let mut firsts: Map<Node, Node> = Map::default();
    for (at, &read) in read.iter().enumerate() {
        if !read {
            continue;
        }
        let node = Node(at as u32);
        let name = reader.closure.class_name(node);
        let Some(&first) = firsts.get(&name) else {
            firsts.insert(name, node);
            continue;
        };
        if !exchange.know(first, node) {
            continue;
        }
        let Some(proof) = stated_equal(check, reader, lemmas, (first, node), &mut exchange.steps)?
        else {
            continue;
        };
        let stated = match exchange.view(check, reader, node)? {
            None => Some(proof),
            Some(view) => luminus_checker_asking::views::lemma(
                &mut check.asking(),
                Role::ViewEqual,
                view,
                &[reader.value_of(first), reader.value_of(node), proof.0],
            )?,
        };
        exchange.shared.extend(stated);
    }
    Ok(())
}

/// The proof of a goal whose two sides are one node: `.Reflexivity`.
fn reflexivity(check: &mut Asking<'_, '_>, lemmas: &Lemmas, opened: &Opened) -> Stopping<Value> {
    let Goal::Equal { of, left, .. } = opened.goal else {
        unreachable!("an equation");
    };
    let type_ = luminus_checker_asking::unify::applied(
        check,
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, left, left],
    )?
    .0;
    Ok(luminus_checker_asking::unify::constructor_fields(
        check,
        type_,
        ConstructorNumber::ONLY,
        &[],
    )?
    .and_then(|at| at.value)
    .ok_or(luminus_rules::Wrong::malformed())?)
}

/// Whether the closure holds a node equal to a value already, read
/// without making a node: the value of a node, or a call of a head the
/// reader read whose arguments are values of nodes, found by its
/// signature (`Closure::congruent_call`). No where the value is none of
/// those, which says nothing: what is not read here is no node yet.
/// O(the arguments of the call).
// tidy(decides shape): decided equality: a call as written, rigid or waiting
pub(crate) fn holds_equal(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    node: Node,
    value: Value,
    nodes: &Map<Value, Node>,
) -> Stopping<bool> {
    let value = check.checker.rules.converting().force(value)?;
    if let Some(&other) = nodes.get(&value) {
        return Ok(reader.closure.equal(node, other));
    }
    let (shape, _) = check.typing().shape(value)?;
    let applied = match shape.member_applied() {
        Some((mentioned, arguments)) => Some((mentioned.block, mentioned.member, arguments)),
        None => match shape {
            Shape::Neutral(neutral) => called(&check.checker.rules, neutral)
                .map(|(block, member, arguments)| (block, member, Some(arguments))),
            Shape::Sort(..)
            | Shape::FunctionType
            | Shape::Function
            | Shape::TupleType
            | Shape::Tuple(_)
            | Shape::Local(_)
            | Shape::Unknown { .. }
            | Shape::Literal(_)
            | Shape::Rigid(..)
            | Shape::Constructed(..) => None,
        },
    };
    let Some((block, member, Some(arguments))) = applied else {
        return Ok(false);
    };
    let key = (
        block.map_or(0, |block| std::sync::Arc::as_ptr(block) as usize),
        member,
    );
    let Some(heads) = reader.heads.get(&key) else {
        return Ok(false);
    };
    let mut argument_nodes = Vec::with_capacity(arguments.count() as usize);
    for position in 0..arguments.count() {
        let argument = check
            .checker
            .rules
            .converting()
            .argument_at(arguments, position)?;
        let argument = check.checker.rules.converting().force(argument)?;
        let Some(&argument) = nodes.get(&argument) else {
            return Ok(false);
        };
        argument_nodes.push(argument);
    }
    // A constructor of a `type` with an index has a head for each run of
    // indices: a call of any of them at those arguments is the value.
    Ok(heads.iter().any(|&(_, head)| {
        head.and_then(|head| reader.closure.congruent_call(head, &argument_nodes))
            .is_some_and(|other| reader.closure.equal(node, other))
    }))
}

/// Gives the closure a hypothesis that is an equation or a difference.
pub(crate) fn given(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    proof: Value,
    type_: Value,
) -> Stopping<()> {
    given_after(check, reader, (proof, type_), false)
}

/// Gives the closure an instance of a rule with a condition, an
/// equation whose proof names the steps that prove its conditions.
pub(crate) fn instance_given(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    proof: Value,
    type_: Value,
) -> Stopping<()> {
    given_after(check, reader, (proof, type_), true)
}

/// Gives the closure a hypothesis, saying whether its proof names a step
/// of the proof of the goal (`Given::after_steps`).
// tidy(ends): the fields of a record of facts, where a record met again on the way down is not
// entered
fn given_after(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    (proof, type_): (Value, Value),
    after_steps: bool,
) -> Stopping<()> {
    // A record of facts is read by its fields, each a record met once on
    // the way down: a hypothesis that is a proposition is in scope whole,
    // and a lemma of several facts gives one.
    let mut work = vec![(proof, type_, Vec::new())];
    while let Some((proof, type_, inside)) = work.pop() {
        if check
            .checker
            .rules
            .converting()
            .unknown_read(type_, &[])?
            .is_some()
        {
            continue;
        }
        if let Some([of, left, right]) = check.checker.rules.converting().equal_sides(type_)? {
            let left = intern(check, reader, left, of)?;
            let right = intern(check, reader, right, of)?;
            if left != right {
                reader.closure.equation(left, right);
                reader.equations.push(Given {
                    proof,
                    type_,
                    after_steps,
                });
            }
            continue;
        }
        if let Some(equation) = check.checker.rules.converting().negated(type_)? {
            if let Some([of, left, right]) =
                check.checker.rules.converting().equal_sides(equation)?
            {
                let left = intern(check, reader, left, of)?;
                let right = intern(check, reader, right, of)?;
                reader.closure.difference(left, right);
                reader.differences.push(Given {
                    proof,
                    type_,
                    after_steps,
                });
            }
            continue;
        }
        if let Some([of, scrutinee, call]) = exclusion(check, type_)? {
            let scrutinee = intern(check, reader, scrutinee, of)?;
            let call = intern(check, reader, call, of)?;
            let excluded = reader.closure.applied(call).and_then(|(head, _)| {
                let form = reader.closure.head_form(head).constructor.as_ref()?;
                Some((form.of, form.number))
            });
            if let Some((of, number)) = excluded {
                reader.closure.excluded(scrutinee, of, number);
                reader.exclusions.push(Given {
                    proof,
                    type_,
                    after_steps,
                });
            }
            continue;
        }
        let Some((fields, _)) = luminus_checker_report::printer::field_signs(check.checker, type_)
            .refused_as_none()?
            .flatten()
        else {
            continue;
        };
        let head = luminus_checker_asking::unify::head_of(&mut check.asking(), type_)?;
        if head.is_some() && inside.contains(&head) {
            continue;
        }
        let mut inside = inside;
        inside.push(head);
        let Some(mut telescope) = fields.telescope else {
            continue;
        };
        for field in 0..fields.count {
            let field_type = check.checker.rules.converting().parameter(&telescope)?;
            let field_value = check.checker.rules.field_of(proof, field as u32)?;
            luminus_checker_asking::unify::give_fitted(
                &mut check.asking(),
                &mut telescope,
                field_value,
            )?;
            work.push((field_value, field_type, inside.clone()));
        }
    }
    Ok(())
}

/// A hypothesis of a default branch, `function (fields, Equal(s,
/// .C(fields))) -> Empty` with a field or more: the type of `s`, `s`, and
/// `.C` at new variables for its fields. With no field it is a
/// difference, read as one.
fn exclusion(check: &mut Searching<'_, '_>, type_: Value) -> Stopping<Option<[Value; 3]>> {
    if check
        .checker
        .rules
        .converting()
        .settled_head(type_)?
        .function_type()
        .is_none()
    {
        return Ok(None);
    }
    let mut telescope = check.checker.rules.converting().telescope(type_)?;
    let count = telescope.count() as usize;
    if count < 2 {
        return Ok(None);
    }
    let mut fields = Vec::with_capacity(count - 1);
    for _ in 1..count {
        fields.push(check.checker.rules.converting().bind(&mut telescope)?);
    }
    let equation = check.checker.rules.converting().parameter(&telescope)?;
    let Some([of, scrutinee, call]) = check.checker.rules.converting().equal_sides(equation)?
    else {
        return Ok(None);
    };
    // Of a `type` with an index, the equation is of the tuples of the
    // indices and the value: the scrutinee and the constructor are the
    // last fields.
    let [of, scrutinee, call] = match check
        .checker
        .rules
        .converting()
        .settled_head(of)?
        .tuple_type()
    {
        Some(_) => match indexed_last(check, [of, scrutinee, call])? {
            Some(last) => last,
            None => return Ok(None),
        },
        None => [of, scrutinee, call],
    };
    check.checker.rules.converting().bind(&mut telescope)?;
    let result = check.checker.rules.converting().result(&telescope)?;
    if !matches!(
        check.checker.rules.converting().known_head(result)?,
        Some(luminus_rules::terms::Known::Empty)
    ) {
        return Ok(None);
    }
    // The constructor at its parameters, then at the fields in order.
    let Some((_, Some(arguments))) = luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        call,
    )?
    else {
        return Ok(None);
    };
    let Some(parameters) = (arguments.count() as usize).checked_sub(fields.len()) else {
        return Ok(None);
    };
    for (position, field) in fields.iter().enumerate() {
        if check
            .checker
            .rules
            .converting()
            .argument_at(arguments, (parameters + position) as u32)?
            != Value::from(*field)
        {
            return Ok(None);
        }
    }
    Ok(Some([of, scrutinee, call]))
}

/// Of an equation of two tuples, the type of the last field and the last
/// field of each; none where the type has no field.
fn indexed_last(
    check: &mut Searching<'_, '_>,
    [of, left, right]: [Value; 3],
) -> Stopping<Option<[Value; 3]>> {
    let Some((fields, _)) = luminus_checker_report::printer::field_signs(check.checker, of)? else {
        return Ok(None);
    };
    let (Some(mut telescope), Some(last)) = (fields.telescope, fields.count.checked_sub(1)) else {
        return Ok(None);
    };
    for field in 0..last {
        let value = check.checker.rules.field_of(left, field as u32)?;
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, value)?;
    }
    let type_ = check.checker.rules.converting().parameter(&telescope)?;
    let last = last as u32;
    Ok(Some([
        type_,
        check.checker.rules.field_of(left, last)?,
        check.checker.rules.field_of(right, last)?,
    ]))
}

/// The node of a value of a type, brought to its normal form one level at
/// a time.
pub(crate) fn intern<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
) -> Stopping<Node> {
    check.nested(|check| intern_level(check, reader, value, type_, false))
}

/// The node of a value as it stands, a value of a record not read as its
/// constructor: what a field of it is the field of.
fn intern_plain<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
) -> Stopping<Node> {
    check.nested(|check| intern_level(check, reader, value, type_, true))
}

/// The node of a value, or the one it was read as before. A reading that
/// met a record being expanded read it as a leaf, which it does not read
/// as elsewhere, so that reading is not kept; any other is, inside an
/// expansion as outside.
// tidy(decides converts_with_parts_open): decided equality reads a goal: a node met again
fn intern_level<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
    plain: bool,
) -> Stopping<Node> {
    let key = (value, plain);
    if let Some(&(read_at, node)) = reader.interned.get(&key)
        && check.asking().converts_with_parts_open(read_at, type_)?
    {
        return Ok(node);
    }
    let cuts = reader.cuts;
    let node = intern_once(check, reader, value, type_, plain)?;
    if reader.cuts == cuts {
        reader.interned.insert(key, (type_, node));
    }
    Ok(node)
}

/// The calls written inside a value whose head has a rule with a
/// condition and that compute to a value form, each a node of its own as
/// it stands, given to the closure as equal to what it computes to
/// (`.Reflexivity`, the two convert). A value is interned as it
/// computes, so a call it computes past, as
/// `fixed_integer_bytes(from_numbers(s, w, values))`, which opens to its
/// bytes, would otherwise be no node, and the rules with a condition,
/// matched at the nodes that are calls (`conditional.rs`), would never
/// meet it: the terms of the problem, the sides of the goal and of the
/// equations in scope, are the triggers, as an SMT solver instantiates at
/// the terms it was given. A value is looked at once a reader. O(the
/// calls written, through the arguments of calls and constructors), in a
/// loop.
// tidy(decides shape): decided equality: the calls a goal writes, rigid or waiting
// tidy(ends): each value once, by `written`
fn written_calls(check: &mut Searching<'_, '_>, reader: &mut Reader, value: Value) -> Stopping<()> {
    let mut work = vec![value];
    while let Some(value) = work.pop() {
        let value = check.checker.rules.converting().read_through(value)?;
        if !reader.written.insert(value) {
            continue;
        }
        let arguments = {
            let shape = check.typing().shape(value)?.0;
            match shape.member_applied() {
                Some((_, Some(arguments))) => arguments,
                Some((_, None)) | None => match shape {
                    Shape::Neutral(neutral) => match called(&check.checker.rules, neutral) {
                        Some((_, _, arguments)) => arguments,
                        None => continue,
                    },
                    Shape::Sort(..)
                    | Shape::FunctionType
                    | Shape::Function
                    | Shape::TupleType
                    | Shape::Tuple(_)
                    | Shape::Rigid(..)
                    | Shape::Constructed(..)
                    | Shape::Local(_)
                    | Shape::Unknown { .. }
                    | Shape::Literal(_) => continue,
                },
            }
        };
        for position in 0..arguments.count() {
            work.push(
                check
                    .checker
                    .rules
                    .converting()
                    .argument_at(arguments, position)?,
            );
        }
        // A number the arithmetic reads by its operation stays its call
        // already (`computed`).
        if !check.checker.rules.converting().has_conditional_rule(value)
            || check
                .checker
                .rules
                .converting()
                .is_number_operation(value)?
        {
            continue;
        }
        let Some(type_) = check.typing().type_of_value(value)? else {
            continue;
        };
        // A call that stays stuck is read as the last call met, as it
        // stands, which the rules meet already (`computed`); one that
        // computes to a value form only by what a refinement in force
        // gave, as a case of a split, is read as the refinement computes
        // it, its call as written no term of the problem there: read so,
        // it named splits of numbers the cases did not end
        // (`tests/memory/cells.lus`, `stepped`).
        let start = check.checker.rules.converting().reading_starts();
        let opened = computed(&mut check.asking(), value)?;
        if check.checker.rules.converting().rests_on(start).refined
            || check
                .checker
                .rules
                .converting()
                .settled_forced(opened)?
                .neutral()
                .is_some()
        {
            continue;
        }
        let computed = intern(check, reader, value, type_)?;
        let read = reader.nodes[computed.0 as usize].value;
        let Some(call) = call_node(check, reader, value, type_)? else {
            continue;
        };
        if reader.closure.class_name(call) == reader.closure.class_name(computed) {
            continue;
        }
        let of = reader.nodes[computed.0 as usize].type_;
        let Some((proof, stated)) = crate::contents::reflexive(check, of, value, read)? else {
            continue;
        };
        let place = reader.closure.equation(call, computed);
        debug_assert_eq!(place as usize, reader.equations.len());
        reader.equations.push(Given {
            proof,
            type_: stated,
            after_steps: false,
        });
    }
    Ok(())
}

// tidy(decides shape): decided equality: a term as written, by every head the closure interns
// tidy(decides converts_with_parts_open): decided equality reads a goal: a value met again
fn intern_once<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
    plain: bool,
) -> Stopping<Node> {
    if let Some(node) = seen_node(check, reader, value, type_)? {
        return Ok(node);
    }
    let mut read = computed(&mut check.asking(), value)?;
    // A list written as a literal is its constructors, as the rules
    // read it: `[a]` is `.Prepend(a, .Nil)`. A number stays a leaf,
    // which the arithmetic reads.
    if let Some(literal) = check.typing().shape(read)?.0.literal()
        && let Some(_) = check.checker.rules.literal(literal).list()
    {
        read = check.typing().constructor_written(read)?;
    }
    let (shape, forced) = check.typing().shape(read)?;
    // A value of a record that is no constructor is read as the
    // constructor at its fields (`language/theory.md`, Eta).
    if !plain
        && !written_with_constructor(&mut check.asking(), read)?
        && let Some(node) = eta(check, reader, forced, type_)?
    {
        return Ok(node);
    }
    if let Some(arguments) = shape.tuple()
        && let Some(node) = tuple_node(check, reader, forced, type_, arguments)?
    {
        return Ok(node);
    }
    if let Some(neutral) = shape.neutral()
        && let Some(node) = field_node(check, reader, neutral, forced, type_)?
    {
        return Ok(node);
    }
    if let Some(node) = call_node(check, reader, forced, type_)? {
        return Ok(node);
    }
    if let Some(local) = shape.local() {
        let read = reader.locals.get(&local).cloned().unwrap_or_default();
        for node in read {
            if check
                .asking()
                .converts_with_parts_open(reader.nodes[node.0 as usize].type_, type_)?
            {
                return Ok(node);
            }
        }
        let node = leaf(reader, forced, type_);
        reader.locals.entry(local).or_default().push(node);
        return Ok(node);
    }
    other_leaf(check, reader, forced, type_)
}

/// Whether a value is a tuple or a constructor at its arguments, as it
/// stands.
// tidy(decides shape): decided equality: whether a value is written as a tuple or a constructor, as
// it stands
fn written_with_constructor(check: &mut Asking<'_, '_>, value: Value) -> Stopping<bool> {
    Ok(match check.typing().shape(value)?.0 {
        Shape::Tuple(_) => true,
        Shape::Rigid(mentioned, _) | Shape::Constructed(mentioned, _) => {
            let declaration = match mentioned.block {
                Some(block) => block.declaration(mentioned.member),
                None => check.checker.rules.writer().declaration(mentioned.member),
            };
            declaration
                .and_then(luminus_rules::terms::Declaration::constructor)
                .is_some()
        }
        Shape::Sort(..)
        | Shape::FunctionType
        | Shape::Function
        | Shape::TupleType
        | Shape::Local(_)
        | Shape::Unknown { .. }
        | Shape::Neutral(_)
        | Shape::Literal(_) => false,
    })
}

/// The node of a call as it stands, its arguments interned: none where
/// the value is no call the closure reads by its head.
// tidy(decides shape): decided equality: a term as written, before it is opened, interned by its
// head
fn call_node(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    forced: Value,
    type_: Value,
) -> Stopping<Option<Node>> {
    let shape = check.typing().shape(forced)?.0;
    let applied = match shape.member_applied() {
        Some((mentioned, arguments)) => Some((mentioned.block, mentioned.member, arguments)),
        None => match shape {
            Shape::Neutral(neutral) => called(&check.checker.rules, neutral)
                .or(without_body(&mut check.asking(), neutral)?)
                .map(|(block, member, arguments)| (block, member, Some(arguments))),
            Shape::Sort(..)
            | Shape::FunctionType
            | Shape::Function
            | Shape::TupleType
            | Shape::Tuple(_)
            | Shape::Local(_)
            | Shape::Unknown { .. }
            | Shape::Literal(_)
            | Shape::Rigid(..)
            | Shape::Constructed(..) => None,
        },
    };
    if let Some((block, member, arguments)) = applied {
        let values = match arguments {
            Some(arguments) => (0..arguments.count())
                .map(|position| {
                    check
                        .checker
                        .rules
                        .converting()
                        .argument_at(arguments, position)
                })
                .collect::<Result<Vec<_>, _>>()?,
            None => Vec::new(),
        };
        if let Some(callee_type) = check.checker.rules.writing().head_type(forced)?
            && let Some(head) = head_of(check, reader, (block, member), callee_type, type_)?
            && reader.closure.head_form(head).positions.len() == values.len()
        {
            let mut nodes = Vec::with_capacity(values.len());
            if !values.is_empty() {
                let mut telescope = check.checker.rules.converting().telescope(callee_type)?;
                for &argument in &values {
                    let argument_type = check.checker.rules.converting().parameter(&telescope)?;
                    nodes.push(intern(check, reader, argument, argument_type)?);
                    luminus_checker_asking::unify::give_fitted(
                        &mut check.asking(),
                        &mut telescope,
                        argument,
                    )?;
                }
            }
            let node = reader.closure.apply(head, &nodes);
            if node.0 as usize == reader.nodes.len() {
                reader.nodes.push(Read {
                    value: forced,
                    type_,
                    callee: Some(callee_type),
                });
            }
            return Ok(Some(node));
        }
    }
    Ok(None)
}

/// The leaf of a value that is no variable: one with a leaf of its type
/// it converts with.
// tidy(decides converts_with_parts_open): decided equality reads a goal: one leaf for values that
// convert
fn other_leaf(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
) -> Stopping<Node> {
    for at in 0..reader.others.len() {
        let other = reader.others[at];
        let read = &reader.nodes[other.0 as usize];
        let (other_value, other_type) = (read.value, read.type_);
        if check.asking().converts_with_parts_open(other_type, type_)?
            && check
                .asking()
                .converts_with_parts_open(other_value, value)?
        {
            return Ok(other);
        }
    }
    let node = leaf(reader, value, type_);
    reader.others.push(node);
    Ok(node)
}

/// A member with no body at its arguments, as `natural(x)` of an
/// `external`: a head the closure reads as any call that does not
/// unfold. None for any other neutral.
// tidy(decides shape): decided equality: the member at the head of a call that waits
fn without_body<'s>(
    check: &mut Asking<'_, 's>,
    neutral: luminus_rules::Neutral,
) -> Stopping<Option<Call<'s>>> {
    let shape = check.checker.rules.neutral(neutral);
    let (Some(member), Some(arguments), None) = (
        shape.head.member(),
        shape.elimination.and_then(EliminationShape::arguments),
        shape.of,
    ) else {
        return Ok(None);
    };
    let Some((mentioned, None)) = check.typing().shape(member)?.0.member_applied() else {
        return Ok(None);
    };
    Ok(Some((mentioned.block, mentioned.member, arguments)))
}

/// A value computed as far as it goes, a call opened one step at a time,
/// and a call that is stuck by a rule of computation on it, as conversion
/// steps it (`Check::rule_read`): where what a call opens to is stuck, the
/// last call met, as it stands,
/// whose arguments are then read (`language/proofs.md`, Decided
/// arithmetic, Terms: a stuck call is an atom), read as written
/// (`Check::read_through`). The rules with a condition are matched at
/// this value too (`conditional.rs`, `steps`): it is the one the closure
/// interns.
// tidy(decides unfold): a value computed a call at a time, to the last call it is stuck at: no goal
// tidy(decides shape): decided equality: a value computed as far as it goes, a literal or a
// variable
fn computed(check: &mut Asking<'_, '_>, value: Value) -> Stopping<Value> {
    let mut at = check.checker.rules.converting().read_through(value)?;
    let mut last_call = None;
    let mut operation = None;
    loop {
        match at {
            Value::Neutral(neutral) if called(&check.checker.rules, neutral).is_some() => {
                last_call = Some(at);
                if operation.is_none()
                    && check.checker.rules.converting().is_number_operation(at)?
                {
                    operation = Some(at);
                }
                // A call that is stuck is read by a rule of computation on
                // it before it is opened, as conversion reads it.
                if let Some(next) = check.checker.rules.converting().rule_read(at)? {
                    at = check.checker.rules.converting().read_through(next)?;
                    continue;
                }
                match check.typing().unfold(neutral)? {
                    Some(next) if check.checker.rules.converting().force(next)? != at => {
                        at = check.checker.rules.converting().force(next)?
                    }
                    _ => break,
                }
            }
            Value::Neutral(neutral) => {
                // One step, so that a call it opens to is met; a step that
                // gives the same stuck value again is none.
                if let Some(next) = check.typing().unfold(neutral)? {
                    let next = check.checker.rules.converting().force(next)?;
                    if !same_stuck(check.checker, at, next) {
                        at = next;
                        continue;
                    }
                }
                let weak = check.checker.rules.converting().weak_head(at)?;
                if weak == at {
                    break;
                }
                at = weak;
            }
            Value::Local(local) => {
                // A binding is its value.
                if let Some(next) = check.checker.rules.converting().local_value(local) {
                    at = check.checker.rules.converting().read_through(next)?;
                    continue;
                }
                let weak = check.checker.rules.converting().weak_head(at)?;
                if weak == at {
                    break;
                }
                at = weak;
            }
            // A call of a declared member is read by a rule of
            // computation on its head, as conversion reads it.
            Value::Rigid(_) | Value::Constructed(_) => {
                let weak = check.checker.rules.converting().weak_head(at)?;
                if weak == at {
                    break;
                }
                at = weak;
            }
            Value::Sort(..)
            | Value::FunctionType(_)
            | Value::Function(_)
            | Value::TupleType(_)
            | Value::Tuple(_)
            | Value::Unknown(_)
            | Value::Suspended(_)
            | Value::Over(_)
            | Value::Literal(_) => break,
        }
    }
    Ok(match (at, last_call, operation) {
        // A number the arithmetic reads by its operation, as `p + q` of a
        // fraction type, is not read as what it opens to: it stays the
        // call, a number the arithmetic is told of (`language/proofs.md`,
        // Two procedures: a number inside a term is named first, as Nelson
        // and Oppen purify a term). One that computes to a closed number
        // or to a variable is that.
        (_, _, Some(operation))
            if {
                let shape = check.typing().shape(at)?.0;
                shape.literal().is_none() && shape.local().is_none()
            } =>
        {
            operation
        }
        (Value::Neutral(_), Some(call), _) => call,
        _ => at,
    })
}

/// Whether a value a step gave is the stuck value it was given, made
/// again: one head, one elimination of one kind, of one value.
// tidy(as_it_stands): whether a step gave back the value it was given, made again: two values
// compared by their form
fn same_stuck(check: &Checker<'_>, before: Value, after: Value) -> bool {
    if before == after {
        return true;
    }
    // Two values compared by their form, as made.
    let (Some(before), Some(after)) = (
        before.as_it_stands().neutral(),
        after.as_it_stands().neutral(),
    ) else {
        return false;
    };
    let (one, other) = (check.rules.neutral(before), check.rules.neutral(after));
    let heads = match (one.head, other.head) {
        (HeadShape::Local(one), HeadShape::Local(other)) => one == other,
        (HeadShape::Definition(one), HeadShape::Definition(other)) => {
            one.member == other.member
                && one.block.map(std::sync::Arc::as_ptr) == other.block.map(std::sync::Arc::as_ptr)
        }
        _ => false,
    };
    heads
        && one.of == other.of
        && std::mem::discriminant(&one.elimination) == std::mem::discriminant(&other.elimination)
        && match (one.elimination, other.elimination) {
            (Some(EliminationShape::Case(..)), Some(EliminationShape::Case(..))) | (None, None) => {
                true
            }
            (Some(EliminationShape::Project(one)), Some(EliminationShape::Project(other))) => {
                one == other
            }
            (
                Some(EliminationShape::Address(_, luminus_rules::Addressed::Field(one))),
                Some(EliminationShape::Address(_, luminus_rules::Addressed::Field(other))),
            ) => one == other,
            _ => false,
        }
}

/// A value of a tuple type or of a `type` of one constructor that is not
/// written with it, read as that constructor at its fields, as `Equal`
/// reads it (`language/theory.md`, Equality, and Eta): the node of the
/// constructor's value. None for a value of any other type, of a
/// proposition, or of a record the reading is already inside, which
/// reaches itself through its fields.
fn eta<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
) -> Stopping<Option<Node>> {
    // A `type` of one constructor with an index is read so too, as
    // `Equal` reads it, whatever indices the constructor refines: its node
    // is read at the indices of its type (`head_of`).
    let fields = match check.checker.rules.fields(type_)? {
        Some(fields) => fields,
        None if check.typing().constructors_split(type_)? == Some(1) => {
            match check
                .typing()
                .fields_at_constructor(type_, ConstructorNumber::ONLY)?
            {
                Some(fields) => fields,
                None => return Ok(None),
            }
        }
        None => return Ok(None),
    };
    if check.checker.rules.converting().is_proposition(type_)? {
        return Ok(None);
    }
    let mut values = Vec::with_capacity(fields.count);
    for field in 0..fields.count {
        let Some(projected) = check
            .checker
            .rules
            .field_of(value, field as u32)
            .refused_as_none()?
        else {
            return Ok(None);
        };
        values.push(projected);
    }
    if fields.of_tuple {
        let Some(head) = tuple_head(check, reader, type_, fields.count)? else {
            return Ok(None);
        };
        let mut nodes = Vec::with_capacity(values.len());
        if let Some(mut telescope) = fields.telescope {
            for &field in &values {
                let field_type = check.checker.rules.converting().parameter(&telescope)?;
                nodes.push(intern(check, reader, field, field_type)?);
                luminus_checker_asking::unify::give_fitted(
                    &mut check.asking(),
                    &mut telescope,
                    field,
                )?;
            }
        }
        let node = reader.closure.apply(head, &nodes);
        if node.0 as usize == reader.nodes.len() {
            reader.nodes.push(Read {
                value,
                type_,
                callee: Some(type_),
            });
        }
        return Ok(Some(node));
    }
    let Some((former, _)) = luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )?
    else {
        return Ok(None);
    };
    let key = (
        former
            .block
            .map_or(0, |block| std::sync::Arc::as_ptr(block) as usize),
        former.member,
    );
    if reader.expanding.contains(&key) {
        reader.cuts += 1;
        return Ok(None);
    }
    let Some(built) = luminus_checker_asking::unify::constructor_fields(
        &mut check.asking(),
        type_,
        ConstructorNumber::ONLY,
        &values,
    )
    .refused_as_none()?
    .flatten()
    .and_then(|at| at.value) else {
        return Ok(None);
    };
    reader.expanding.push(key);
    let node = intern(check, reader, built, type_);
    reader.expanding.pop();
    let node = node?;
    // The node stands for the value as it was met, which converts with
    // the constructor at its fields.
    if reader.closure.applied(node).is_some() {
        reader.nodes[node.0 as usize].value = value;
    }
    Ok(Some(node))
}

/// The node of a tuple written out: the head of the tuples of its type
/// at the nodes of its fields. None where its type is no tuple type.
fn tuple_node<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
    arguments: luminus_rules::Arguments,
) -> Stopping<Option<Node>> {
    let Some(fields) = check.checker.rules.fields(type_)? else {
        return Ok(None);
    };
    if !fields.of_tuple || fields.count != arguments.count() as usize {
        return Ok(None);
    }
    let Some(head) = tuple_head(check, reader, type_, fields.count)? else {
        return Ok(None);
    };
    let mut nodes = Vec::with_capacity(fields.count);
    if let Some(mut telescope) = fields.telescope {
        for position in 0..fields.count {
            let field = check
                .checker
                .rules
                .converting()
                .argument_at(arguments, position as u32)?;
            let field_type = check.checker.rules.converting().parameter(&telescope)?;
            nodes.push(intern(check, reader, field, field_type)?);
            luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, field)?;
        }
    }
    let node = reader.closure.apply(head, &nodes);
    if node.0 as usize == reader.nodes.len() {
        reader.nodes.push(Read {
            value,
            type_,
            callee: Some(type_),
        });
    }
    Ok(Some(node))
}

/// The node of a list of cells seen as an array: the head of lists
/// seen at its array type applied to the node of the list, read at the
/// list's own type. So an equation of two lists is one of the arrays
/// they are, which an equation at `List(Content(T))` alone says nothing
/// of, and the value of the node is the array as written, which a proof
/// writes back where the array is asked. None for any other value, or
/// where the run has no `equal_contents_give_equal_arrays`.
// tidy(decides converts_with_parts_open): decided equality reads a goal: one head for each array
// type
fn seen_node<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    value: Value,
    type_: Value,
) -> Stopping<Option<Node>> {
    let Some(list) = check.typing().list_seen_as_array(value)? else {
        return Ok(None);
    };
    if check
        .checker
        .members
        .offered(Role::EqualContentsGiveEqualArrays)
        .is_none()
    {
        return Ok(None);
    }
    let Some(array) =
        luminus_checker_asking::library::array_type(&mut check.asking().checker.rules, type_)?
    else {
        return Ok(None);
    };
    let Some(list_type) = check.typing().type_of_value(list)? else {
        return Ok(None);
    };
    let mut head = None;
    for &(other, made) in &reader.seen {
        if check.asking().converts_with_parts_open(other, type_)? {
            head = Some(made);
            break;
        }
    }
    let head = match head {
        Some(head) => head,
        None => {
            let head = reader.closure.head(HeadForm {
                positions: vec![Position::Compared { number: false }],
                constructor: None,
            });
            debug_assert_eq!(head.0 as usize, reader.callees.len());
            reader.callees.push(Callee {
                kind: Calls::Seen {
                    element: array.held,
                    count: array.length,
                },
                parameters: 0,
                dependents: vec![Vec::new()],
            });
            reader.seen.push((type_, head));
            head
        }
    };
    let inner = intern(check, reader, list, list_type)?;
    let node = reader.closure.apply(head, &[inner]);
    if node.0 as usize == reader.nodes.len() {
        let value = check.checker.rules.converting().force(value)?;
        reader.nodes.push(Read {
            value,
            type_,
            callee: None,
        });
    }
    Ok(Some(node))
}

/// The head of the tuples of a tuple type: a constructor of one case,
/// which takes apart each field whose type reads no other; a field a
/// later one reads is fixed. One head for types that convert.
// tidy(decides converts_with_parts_open): decided equality reads a goal: one head for each tuple
// type
fn tuple_head(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    type_: Value,
    count: usize,
) -> Stopping<Option<Head>> {
    for &(other, head) in &reader.tuples {
        if check.asking().converts_with_parts_open(other, type_)? {
            return Ok(Some(head));
        }
    }
    let Some(fields) = check.checker.rules.fields(type_)? else {
        return Ok(None);
    };
    let mut types = Vec::with_capacity(count);
    let mut locals = Vec::with_capacity(count);
    if let Some(mut telescope) = fields.telescope {
        for _ in 0..count {
            types.push(check.checker.rules.converting().parameter(&telescope)?);
            locals.push(check.checker.rules.converting().bind(&mut telescope)?);
        }
    }
    let mut positions = Vec::with_capacity(count);
    let mut taken_apart = Vec::with_capacity(count);
    for position in 0..count {
        let mut read_later = false;
        for later in &types[position + 1..] {
            if check.checker.rules.converting().names_any_through(
                *later,
                &[locals[position]],
                &[],
            )? {
                read_later = true;
                break;
            }
        }
        let number = is_asked_of_the_arithmetic(check, types[position])?;
        positions.push(if read_later {
            Position::Fixed
        } else if check
            .checker
            .rules
            .converting()
            .is_proposition(types[position])?
        {
            Position::Skipped
        } else {
            Position::Compared { number }
        });
        taken_apart.push(!check.checker.rules.converting().names_any_through(
            types[position],
            &locals[..position],
            &[],
        )?);
    }
    let of = reader.formers.len() as u32 + reader.tuples.len() as u32 + (1 << 30);
    let head = reader.closure.head(HeadForm {
        positions,
        constructor: Some(Constructor {
            of,
            number: ConstructorNumber::ONLY,
            fields: vec![true; count],
            taken_apart,
        }),
    });
    debug_assert_eq!(head.0 as usize, reader.callees.len());
    reader.callees.push(Callee {
        kind: Calls::Tuple,
        parameters: 0,
        dependents: vec![Vec::new(); count],
    });
    reader.tuples.push((type_, head));
    Ok(Some(head))
}

/// The node of a field of a value that waits: the head of that field of
/// its type applied to the node of the value as it stands
/// (`language/proofs.md`, Decided equality: a field is the function that
/// takes it). None for a neutral that is no field, or a field of a value
/// whose type is not found.
// tidy(decides type_of_waiting): the record type a projection reads
fn field_node<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    neutral: luminus_rules::Neutral,
    value: Value,
    type_: Value,
) -> Stopping<Option<Node>> {
    let shape = check.checker.rules.neutral(neutral);
    let Some(field) = shape.elimination.and_then(EliminationShape::projection) else {
        return Ok(None);
    };
    let subject = match (shape.of, shape.head) {
        (Some(of), _) => Value::Neutral(of),
        (None, HeadShape::Local(local)) => Value::Local(local),
        (None, HeadShape::Member(member)) => member,
        _ => return Ok(None),
    };
    let Some(subject_type) = check.checker.rules.converting().type_of_waiting(subject)? else {
        return Ok(None);
    };
    let Some(head) = field_head(check, reader, field, subject_type)? else {
        return Ok(None);
    };
    let subject = intern_plain(check, reader, subject, subject_type)?;
    let node = reader.closure.apply(head, &[subject]);
    if node.0 as usize == reader.nodes.len() {
        reader.nodes.push(Read {
            value,
            type_,
            callee: Some(subject_type),
        });
    }
    Ok(Some(node))
}

/// The head of a field of a record type: one argument, compared where the
/// field's type reads no field before it, so that it does not read the
/// value. One head for types that convert.
// tidy(decides converts_with_parts_open): decided equality reads a goal: one head for each field
fn field_head(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    field: u32,
    type_: Value,
) -> Stopping<Option<Head>> {
    for &(number, other, head) in &reader.fields {
        if number == field && check.asking().converts_with_parts_open(other, type_)? {
            return Ok(Some(head));
        }
    }
    let Some(fields) = check.checker.rules.fields(type_)? else {
        return Ok(None);
    };
    let Some(mut telescope) = fields.telescope else {
        return Ok(None);
    };
    // The parameters of a constructor are given already: the binders left
    // are its fields.
    let mut locals = Vec::new();
    let mut reads_value = false;
    for at in 0..fields.count {
        let binder_type = check.checker.rules.converting().parameter(&telescope)?;
        if at == field as usize {
            reads_value =
                check
                    .checker
                    .rules
                    .converting()
                    .names_any_through(binder_type, &locals, &[])?;
            break;
        }
        locals.push(check.checker.rules.converting().bind(&mut telescope)?);
    }
    let position = if reads_value {
        Position::Fixed
    } else {
        Position::Compared { number: false }
    };
    let head = reader.closure.head(HeadForm {
        positions: vec![position],
        constructor: None,
    });
    debug_assert_eq!(head.0 as usize, reader.callees.len());
    reader.callees.push(Callee {
        kind: Calls::Field(field),
        parameters: 0,
        dependents: vec![Vec::new()],
    });
    reader.fields.push((field, type_, head));
    Ok(Some(head))
}

fn leaf(reader: &mut Reader, value: Value, type_: Value) -> Node {
    let node = reader.closure.leaf();
    debug_assert_eq!(node.0 as usize, reader.nodes.len());
    reader.nodes.push(Read {
        value,
        type_,
        callee: None,
    });
    node
}

/// The head of a member, read off its type once: none where it is no
/// head the closure reads, whose calls are then leaves. A constructor of
/// a `type` with an index has a head for each run of indices of the
/// type `of` its node is read at, as CIC^obs reads such a type by
/// Fordism (`language/theory.md`, Two applications of one `type`): its
/// indices are fixed by the head, so its fields are compared as those of
/// a record are, and two values of one type meet where their fields do.
fn head_of<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    (block, member): (
        Option<&'s std::sync::Arc<luminus_rules::terms::Block>>,
        Member,
    ),
    type_: Value,
    of: Value,
) -> Stopping<Option<Head>> {
    let address = block.map_or(0, |block| std::sync::Arc::as_ptr(block) as usize);
    let declaration = match block {
        Some(block) => block.declaration(member),
        None => check.checker.rules.writer().declaration(member),
    };
    let indices = match declaration {
        Some(luminus_rules::terms::Declaration::Constructor { former, .. }) => {
            let former_declaration = match block {
                Some(block) => block.declaration(former),
                None => check.checker.rules.writer().declaration(former),
            };
            match former_declaration {
                Some(luminus_rules::terms::Declaration::Former { parameters, .. }) => {
                    indices_read(check, reader, (block, former), parameters as usize, of)?
                }
                _ => Vec::new(),
            }
        }
        _ => Vec::new(),
    };
    let indexed = !indices.is_empty();
    if let Some(&(_, head)) = reader
        .heads
        .get(&(address, member))
        .and_then(|heads| heads.iter().find(|(read_at, _)| *read_at == indices))
    {
        return Ok(head);
    }
    let import = match block {
        Some(block) => check.checker.rules.import(block, member),
        None => Import::Own(member),
    };
    let head = match declaration {
        Some(declaration) => read_head(
            check,
            reader,
            (import, block, (address, member)),
            declaration,
            type_,
            indexed,
        )?,
        None => None,
    };
    reader
        .heads
        .entry((address, member))
        .or_default()
        .push((indices, head));
    Ok(head)
}

/// The nodes of the indices of a type of the former `former`, each read
/// at its type: the arguments of the former past its parameters. None for
/// a type with no index, and for one whose weak head shows not that
/// former applied, whose constructors are then read with the fields their
/// result reads fixed. O(the indices).
fn indices_read(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    (block, former): (Option<&std::sync::Arc<luminus_rules::terms::Block>>, Member),
    parameters: usize,
    of: Value,
) -> Stopping<Vec<Node>> {
    let of = check.checker.rules.converting().weak_head(of)?;
    let Some((mentioned, Some(arguments))) = luminus_checker_asking::shapes::called(
        &mut check.asking(),
        luminus_checker_asking::shapes::Stands::AsItStands,
        of,
    )?
    else {
        return Ok(Vec::new());
    };
    let address = |block: Option<&std::sync::Arc<luminus_rules::terms::Block>>| {
        block.map(std::sync::Arc::as_ptr)
    };
    if mentioned.member != former
        || address(mentioned.block) != address(block)
        || arguments.count() as usize <= parameters
    {
        return Ok(Vec::new());
    }
    let Some(former_type) = check.checker.rules.writing().head_type(of)? else {
        return Ok(Vec::new());
    };
    let mut telescope = check.checker.rules.converting().telescope(former_type)?;
    let mut nodes = Vec::with_capacity(arguments.count() as usize - parameters);
    for position in 0..arguments.count() {
        let argument = check
            .checker
            .rules
            .converting()
            .argument_at(arguments, position)?;
        let type_ = check.checker.rules.converting().parameter(&telescope)?;
        if position as usize >= parameters {
            nodes.push(intern(check, reader, argument, type_)?);
        }
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, argument)?;
    }
    Ok(nodes)
}

fn read_head<'s>(
    check: &mut Searching<'_, 's>,
    reader: &mut Reader,
    (import, block, key): (
        Import,
        Option<&'s std::sync::Arc<luminus_rules::terms::Block>>,
        (usize, Member),
    ),
    declaration: luminus_rules::terms::Declaration,
    type_: Value,
    indexed: bool,
) -> Stopping<Option<Head>> {
    let mut types = Vec::new();
    let mut locals = Vec::new();
    let mut result = type_;
    if check
        .checker
        .rules
        .converting()
        .settled_head(type_)?
        .function_type()
        .is_some()
    {
        let mut telescope = check.checker.rules.converting().telescope(type_)?;
        for _ in 0..telescope.count() {
            types.push(check.checker.rules.converting().parameter(&telescope)?);
            locals.push(check.checker.rules.converting().bind(&mut telescope)?);
        }
        result = check.checker.rules.converting().result(&telescope)?;
    }
    // A constructor: its type, its number and how many of its binders are
    // the parameters of its type.
    let constructor = match declaration.constructor() {
        Some((_, former, number, _)) => {
            let former_declaration = match block {
                Some(block) => block.declaration(former),
                None => check.checker.rules.writer().declaration(former),
            };
            let Some((_, count, _)) =
                former_declaration.and_then(luminus_rules::terms::Declaration::former)
            else {
                return Ok(None);
            };
            Some((former, number, (count as usize).min(types.len())))
        }
        None => None,
    };
    // A binder the result reads is fixed: of a constructor read at the
    // indices of its type, the parameters of its type alone, since the
    // indices its result reads are those its head holds (`head_of`). Where
    // the type its node is read at shows no index, as one that waits, the
    // fields its result reads stay fixed, so no two values at two indices
    // meet. One that later binders read is compared, and those are its
    // dependents, which a congruence takes with it: a proposition is
    // skipped, and a binder whose type reads earlier ones that are not
    // fixed is a cast position, where the argument of one call is cast to
    // the type of the other's (`language/theory.md`, the field whose type
    // mentions earlier fields).
    let mut propositions = Vec::with_capacity(types.len());
    let mut fixed = Vec::with_capacity(types.len());
    for (position, type_) in types.iter().enumerate() {
        propositions.push(check.checker.rules.converting().is_proposition(*type_)?);
        fixed.push(match constructor {
            Some((_, _, parameters)) if indexed => position < parameters,
            _ => check.checker.rules.converting().names_any_through(
                result,
                &[locals[position]],
                &[],
            )?,
        });
    }
    let mut positions = Vec::with_capacity(types.len());
    let mut dependents = vec![Vec::new(); types.len()];
    let mut reads = vec![Vec::new(); types.len()];
    for position in 0..types.len() {
        for later in position + 1..types.len() {
            if check.checker.rules.converting().names_any_through(
                types[later],
                &[locals[position]],
                &[],
            )? {
                dependents[position].push(later);
                if !fixed[position] {
                    reads[later].push(position as u32);
                }
            }
        }
    }
    for position in 0..types.len() {
        positions.push(if fixed[position] {
            Position::Fixed
        } else if !propositions[position] && !reads[position].is_empty() {
            Position::Cast {
                reads: std::mem::take(&mut reads[position]),
            }
        } else if propositions[position] {
            Position::Skipped
        } else {
            let number = is_asked_of_the_arithmetic(check, types[position])?;
            Position::Compared { number }
        });
    }
    let parameters = constructor.map_or(0, |(_, _, count)| count);
    let mut kind = Calls::Member(import);
    // How two values of its type are one, as the rows of `Equal` read
    // them (`Check::values_at`): a constructor of a proposition is a
    // member to the closure, which neither takes it apart nor tells it
    // from another, since every two proofs are one.
    let values = match constructor {
        Some(_) => match check.checker.rules.converting().values_at(result)? {
            Some(luminus_rules::ValuesAt::Former(values)) => Some(values),
            Some(luminus_rules::ValuesAt::One) | None => None,
        },
        None => None,
    };
    let constructor = match (constructor, values) {
        (Some((former, number, _)), Some(values)) => {
            let former_key = (key.0, former);
            let next = reader.formers.len() as u32;
            let of = *reader.formers.entry(former_key).or_insert(next);
            // The congruence of two values of a constructor is the row of
            // their equality where the row is the tuple of their fields:
            // not of a quotient, whose classes are one by its relation.
            let by_constructors = values.by_constructors().is_some();
            if by_constructors {
                kind = Calls::Constructor { import, indexed };
            }
            let fields: Vec<bool> = (0..types.len()).map(|at| at >= parameters).collect();
            let mut taken_apart = Vec::with_capacity(types.len());
            for at in 0..types.len() {
                let apart = by_constructors
                    && at >= parameters
                    && !check.checker.rules.converting().names_any_through(
                        types[at],
                        &locals[parameters..at],
                        &[],
                    )?;
                taken_apart.push(apart);
            }
            Some(Constructor {
                of,
                number,
                fields,
                taken_apart,
            })
        }
        (Some(_) | None, _) => None,
    };
    let head = reader.closure.head(HeadForm {
        positions,
        constructor,
    });
    debug_assert_eq!(head.0 as usize, reader.callees.len());
    reader.callees.push(Callee {
        kind,
        parameters,
        dependents,
    });
    Ok(Some(head))
}

/// The arguments of `left` at its cast positions where `right` has
/// others, each cast to the type of `right`'s there and read as a node,
/// with its position. None where a cast does not compute: a cast holds
/// its proof as a term, and the node of one that waits would hold none.
fn arguments_cast(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    left: Node,
    right: Node,
) -> Stopping<Option<Vec<(u32, Node)>>> {
    let (head, left_arguments) = reader.closure.applied(left).expect("a call");
    let (_, right_arguments) = reader.closure.applied(right).expect("a call");
    let (left_arguments, right_arguments) = (left_arguments.to_vec(), right_arguments.to_vec());
    let positions = reader.closure.head_form(head).positions.clone();
    let (Some(left_callee), Some(right_callee)) = (
        reader.nodes[left.0 as usize].callee,
        reader.nodes[right.0 as usize].callee,
    ) else {
        return Ok(None);
    };
    let value_of = |reader: &Reader, at: Node| reader.nodes[at.0 as usize].value;
    let mut from = check.checker.rules.converting().telescope(left_callee)?;
    let mut to = check.checker.rules.converting().telescope(right_callee)?;
    let mut casts = Vec::new();
    for (position, kind) in positions.iter().enumerate() {
        let (one, other) = (left_arguments[position], right_arguments[position]);
        let (from_type, to_type) = (
            check.checker.rules.converting().parameter(&from)?,
            check.checker.rules.converting().parameter(&to)?,
        );
        if matches!(kind, Position::Cast { .. }) && one != other {
            let Some(value) = check.checker.rules.converting().cast_opened(
                from_type,
                to_type,
                value_of(reader, one),
            )?
            else {
                return Ok(None);
            };
            casts.push((position as u32, intern(check, reader, value, to_type)?));
        }
        luminus_checker_asking::unify::give_fitted(
            &mut check.asking(),
            &mut from,
            value_of(reader, one),
        )?;
        luminus_checker_asking::unify::give_fitted(
            &mut check.asking(),
            &mut to,
            value_of(reader, other),
        )?;
    }
    Ok(Some(casts))
}

/// What a pair of numbers is asked under: the problem the question
/// holds, the goal of the question, its hypotheses and the equations the
/// closure shared with the arithmetic.
struct Pair<'p, 'g> {
    held: &'p mut crate::held::Held,
    asked: &'p deciders::Goal<'g>,
    hypotheses: &'p [(Value, Value)],
    shared: &'p [(Value, Value)],
}

/// A proof that two numbers are equal, which the arithmetic decides,
/// quietly, from the hypotheses: none where it does not. The problem the
/// question holds is asked first (`held.rs`): where a solution of it
/// gives the two other values, or it does not refute their difference,
/// they are not proved one, and nothing more is asked; otherwise the
/// goal is asked as one of its own, whose proof is the closure's. Two
/// values of a type with a view are asked by their numbers, and the
/// proof of their equation is the injectivity of the view at it.
fn numbers_equal(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    pair: Pair<'_, '_>,
    left: Node,
    right: Node,
) -> Stopping<Option<Given>> {
    let ([of, one, other], view) = numbers_of_pair(check, reader, left, right)?;
    let goal = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, one, other],
    )?
    .0;
    // The arithmetic alone: the closure in work asks it.
    let decided = luminus_structures::setting::with(check, crate::view::Closing(true), |check| {
        let Pair {
            held,
            asked,
            hypotheses,
            shared,
        } = pair;
        held.given(check, asked, hypotheses, shared)?;
        if held.pair(check, asked, of, (one, other))? == Some(false)
            || !held.refutes(check, asked, goal)?
        {
            return Ok(None);
        }
        let known: Vec<(Value, Value)> = hypotheses.iter().chain(shared).copied().collect();
        crate::decided::from_given(check, goal, &known).map(Some)
    });
    let Some(deciders::Quietly::Proved(proof)) = decided? else {
        return Ok(None);
    };
    let Some(view) = view else {
        return Ok(Some(Given {
            proof,
            type_: goal,
            after_steps: false,
        }));
    };
    let (one, other) = (
        reader.nodes[left.0 as usize].value,
        reader.nodes[right.0 as usize].value,
    );
    Ok(luminus_checker_asking::views::lemma(
        &mut check.asking(),
        Role::ViewInjective,
        view,
        &[one, other, proof],
    )?
    .map(|(proof, type_)| Given {
        proof,
        type_,
        after_steps: false,
    }))
}

/// Whether the arithmetic decides, quietly, from the hypotheses, that two
/// numbers differ: where a solution of the problem the question holds
/// gives them one value they do not, and otherwise where the problem
/// refutes their equation. Two values of a type with a view are apart
/// where their numbers are.
fn numbers_apart(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    pair: Pair<'_, '_>,
    left: Node,
    right: Node,
) -> Stopping<bool> {
    let ([of, one, other], _) = numbers_of_pair(check, reader, left, right)?;
    let equation = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, one, other],
    )?
    .0;
    let Some(goal) = luminus_checker_asking::library::offered_applied(
        &mut check.asking(),
        Role::Not,
        &[equation],
    )?
    else {
        return Ok(false);
    };
    luminus_structures::setting::with(check, crate::view::Closing(true), |check| {
        let Pair {
            held,
            asked,
            hypotheses,
            shared,
        } = pair;
        held.given(check, asked, hypotheses, shared)?;
        if held.pair(check, asked, of, (one, other))? == Some(true) {
            return Ok(false);
        }
        held.refutes(check, asked, goal)
    })
}

/// The steps written so far, and the place each step of the closure's
/// explanation was written at.
struct Writing {
    steps: Vec<ProofStep>,
    // tidy(table): no answer: the place each step of the closure's explanation was written at
    placed: Map<u32, usize>,
}

impl Writing {
    fn push(&mut self, type_: Value, value: Part) -> usize {
        self.steps.push(ProofStep {
            type_: Part::Value(type_),
            value,
            names: None,
        });
        self.steps.len() - 1
    }
}

/// Writes the steps of an explanation up to `last`, each once, and gives
/// the place of the last.
fn written(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    steps: &[Step],
    last: u32,
) -> Stopping<usize> {
    for place in 0..=last {
        if writing.placed.contains_key(&place) {
            continue;
        }
        let at = written_step(check, reader, lemmas, writing, steps, place)?;
        writing.placed.insert(place, at);
    }
    Ok(writing.placed[&last])
}

/// The type of an equation of two nodes, at the type of the first.
fn equation_of(
    check: &mut Asking<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    left: Node,
    right: Node,
) -> Stopping<Value> {
    let node = |at: Node| &reader.nodes[at.0 as usize];
    let (of, left, right) = (node(left).type_, node(left).value, node(right).value);
    Ok(luminus_checker_asking::unify::applied(
        check,
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, left, right],
    )?
    .0)
}

/// Writes one step of an explanation, every step it names written.
fn written_step(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    steps: &[Step],
    place: u32,
) -> Stopping<usize> {
    let step = &steps[place as usize];
    let value_of = |at: Node| reader.nodes[at.0 as usize].value;
    let of = reader.nodes[step.left.0 as usize].type_;
    Ok(match &step.by {
        By::Given(given) => {
            let given = reader.equations[*given as usize];
            writing.push(given.type_, Part::Value(given.proof))
        }
        By::Symmetry(before) => {
            let type_ = equation_of(&mut check.asking(), reader, lemmas, step.left, step.right)?;
            let value = Part::Apply(
                Box::new(Part::Value(lemmas.symmetry)),
                vec![
                    Part::Value(of),
                    Part::Value(value_of(step.right)),
                    Part::Value(value_of(step.left)),
                    Part::Step(writing.placed[before]),
                ],
            );
            writing.push(type_, value)
        }
        By::Transitivity(first, second) => {
            let middle = steps[*first as usize].right;
            let type_ = equation_of(&mut check.asking(), reader, lemmas, step.left, step.right)?;
            let value = Part::Apply(
                Box::new(Part::Value(lemmas.transitivity)),
                vec![
                    Part::Value(of),
                    Part::Value(value_of(step.left)),
                    Part::Value(value_of(middle)),
                    Part::Value(value_of(step.right)),
                    Part::Step(writing.placed[first]),
                    Part::Step(writing.placed[second]),
                ],
            );
            writing.push(type_, value)
        }
        By::Congruence(proofs) => {
            let proofs: Vec<(u32, usize)> = proofs
                .iter()
                .map(|(position, at)| (*position, writing.placed[at]))
                .collect();
            congruence(
                check, reader, lemmas, writing, step.left, step.right, &proofs,
            )?
        }
        By::Converts => {
            // `.Reflexivity` at the left side, of the type of the step:
            // the two sides convert.
            let type_ = equation_of(&mut check.asking(), reader, lemmas, step.left, step.right)?;
            let reflexive = luminus_checker_asking::unify::applied(
                &mut check.asking(),
                luminus_rules::Callee::Member(lemmas.equal),
                &[of, value_of(step.left), value_of(step.left)],
            )?
            .0;
            let reflexivity = luminus_checker_asking::unify::constructor_fields(
                &mut check.asking(),
                reflexive,
                ConstructorNumber::ONLY,
                &[],
            )?
            .and_then(|at| at.value)
            .ok_or(luminus_rules::Wrong::malformed())?;
            writing.push(type_, Part::Value(reflexivity))
        }
        By::Field {
            step: before,
            position,
        } => {
            let calls = steps[*before as usize].left;
            let (constructor, _) = reader.closure.applied(calls).expect("a call");
            let parameters = reader.callees[constructor.0 as usize].parameters as u32;
            let type_ = equation_of(&mut check.asking(), reader, lemmas, step.left, step.right)?;
            writing.push(
                type_,
                Part::Field(
                    Box::new(Part::Step(writing.placed[before])),
                    position - parameters,
                ),
            )
        }
    })
}

/// The congruence of two calls of one head whose arguments differ at the
/// positions of `proofs`, each with the place of the step that proves
/// its two arguments equal: of two values of one constructor or two
/// tuples, the row of their equality (`congruence_of_fields`); of a call
/// of a member, `congruence` over the function of one argument, in turn
/// for each, joined by `transitivity`.
fn congruence(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    left: Node,
    right: Node,
    proofs: &[(u32, usize)],
) -> Stopping<usize> {
    let (head, left_arguments) = reader.closure.applied(left).expect("a call");
    let (_, right_arguments) = reader.closure.applied(right).expect("a call");
    let import = match reader.callees[head.0 as usize].kind {
        Calls::Member(import) => import,
        Calls::Constructor { .. } | Calls::Tuple => {
            return congruence_of_fields(
                &mut check.asking(),
                reader,
                lemmas,
                writing,
                (left, right),
                proofs,
            );
        }
        Calls::Seen { element, count } => {
            return congruence_of_seen(
                &mut check.asking(),
                reader,
                lemmas,
                writing,
                (left, right),
                [element, count],
                proofs,
            );
        }
        Calls::Field(field) => {
            return congruence_of_field(
                &mut check.asking(),
                reader,
                lemmas,
                writing,
                (left, right),
                field,
                proofs,
            );
        }
    };
    let dependents = &reader.callees[head.0 as usize].dependents;
    if proofs
        .iter()
        .any(|&(position, _)| !dependents[position as usize].is_empty())
    {
        return congruence_of_tuple(check, reader, lemmas, writing, left, right, proofs);
    }
    let value_of = |at: Node| reader.nodes[at.0 as usize].value;
    let called = Called {
        import,
        callee: reader.nodes[left.0 as usize]
            .callee
            .ok_or(luminus_rules::Wrong::malformed())?,
        result: reader.nodes[left.0 as usize].type_,
    };
    let left_values: Vec<Value> = left_arguments.iter().map(|&at| value_of(at)).collect();
    let right_values: Vec<Value> = right_arguments.iter().map(|&at| value_of(at)).collect();
    congruence_over(
        check,
        lemmas,
        writing,
        &called,
        (left_values, value_of(left)),
        (&right_values, value_of(right)),
        proofs,
    )
}

/// The congruence of two lists seen as arrays of one type, from the
/// equation of the lists: `equal_contents_give_equal_arrays` at them.
fn congruence_of_seen(
    check: &mut Asking<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    (left, right): (Node, Node),
    [element, count]: [Value; 2],
    proofs: &[(u32, usize)],
) -> Stopping<usize> {
    let (Some(lemma), [(_, proof)]) = (lemmas.equal_arrays, proofs) else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let value_of = |at: Node| reader.nodes[at.0 as usize].value;
    let type_ = equation_of(check, reader, lemmas, left, right)?;
    let value = Part::Apply(
        Box::new(Part::Value(lemma)),
        vec![
            Part::Value(element),
            Part::Value(count),
            Part::Value(value_of(left)),
            Part::Value(value_of(right)),
            Part::Step(*proof),
        ],
    );
    Ok(writing.push(type_, value))
}

/// The congruence of two calls of one member where a proposition among
/// its arguments reads an argument that differs (`language/proofs.md`,
/// Decided equality: `nth(items, i, p)` and `nth(items, j, q)` are equal
/// where `i` and `j` are): `congruence` over the function of the tuple
/// of the arguments that differ and the propositions that read them, the
/// equality of the tuples being the proof of each argument that differs
/// and the value of `Unit` for each proposition, whose equality it is.
fn congruence_of_tuple(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    left: Node,
    right: Node,
    proofs: &[(u32, usize)],
) -> Stopping<usize> {
    let (head, left_arguments) = reader.closure.applied(left).expect("a call");
    let (_, right_arguments) = reader.closure.applied(right).expect("a call");
    let callee = &reader.callees[head.0 as usize];
    let Calls::Member(import) = callee.kind else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let callee_type = reader.nodes[left.0 as usize]
        .callee
        .ok_or(luminus_rules::Wrong::malformed())?;
    let value_of = |at: Node| reader.nodes[at.0 as usize].value;
    let result_type = reader.nodes[left.0 as usize].type_;
    let mut fields: Vec<usize> = proofs.iter().map(|&(at, _)| at as usize).collect();
    for &(position, _) in proofs {
        fields.extend(callee.dependents[position as usize].iter().copied());
    }
    fields.sort_unstable();
    fields.dedup();
    let left_values: Vec<Value> = left_arguments.iter().map(|&at| value_of(at)).collect();
    let head_value = head_alone(check, value_of(left), import)?;
    // The equality of each field: the proof of an argument that differs,
    // and of a proposition `.Reflexivity` at the right side's, since two
    // proofs of one proposition are one.
    let right_values: Vec<Value> = right_arguments.iter().map(|&at| value_of(at)).collect();
    let mut right_types = Vec::with_capacity(right_values.len());
    let mut telescope = check.checker.rules.converting().telescope(callee_type)?;
    for &argument in &right_values {
        right_types.push(check.checker.rules.converting().parameter(&telescope)?);
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, argument)?;
    }
    let mut equalities = Vec::with_capacity(fields.len());
    for &position in &fields {
        match proofs.iter().find(|&&(at, _)| at as usize == position) {
            Some(&(_, proof)) => equalities.push(Part::Step(proof)),
            None => {
                let (of, proof) = (right_types[position], right_values[position]);
                let type_ = luminus_checker_asking::unify::applied(
                    &mut check.asking(),
                    luminus_rules::Callee::Member(lemmas.equal),
                    &[of, proof, proof],
                )?
                .0;
                let reflexivity = luminus_checker_asking::unify::constructor_fields(
                    &mut check.asking(),
                    type_,
                    ConstructorNumber::ONLY,
                    &[],
                )?
                .and_then(|at| at.value)
                .ok_or(luminus_rules::Wrong::malformed())?;
                equalities.push(Part::Value(reflexivity));
            }
        }
    }
    let left_tuple = Part::Tuple(
        fields
            .iter()
            .map(|&position| Part::Value(left_values[position]))
            .collect(),
    );
    let right_tuple = Part::Tuple(
        fields
            .iter()
            .map(|&position| Part::Value(right_values[position]))
            .collect(),
    );
    let type_ = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(lemmas.equal),
        &[result_type, value_of(left), value_of(right)],
    )?
    .0;
    let value = congruence_of_call(
        &mut check.asking(),
        lemmas,
        (head_value, callee_type),
        &left_values,
        &fields,
        [left_tuple, right_tuple, Part::Tuple(equalities)],
    )?;
    Ok(writing.push(type_, value))
}

/// The congruence of two values of one constructor, or of two tuples of
/// one tuple type: the row of their equality, the tuple of the
/// equalities of their fields, each under the fields before it
/// (`language/theory.md`, Equality). Each is the proof of two fields that
/// differ, or `.Reflexivity` at the right side's field: the same field,
/// or two proofs of one proposition, whose equality is `Unit`. The
/// parameters of a constructor are its type's, and no field. This is the
/// one congruence that types at a `type` with an index: the constructor
/// over a variable would be a value of the type at another index. A side
/// that is not written with the constructor is read by its fields; where
/// neither is and the type reaches itself the row stays closed, so the
/// left side of a `type` with no index is stated as its constructor at
/// its fields, which it converts with (Eta). O(the fields).
fn congruence_of_fields(
    check: &mut Asking<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    (left, right): (Node, Node),
    proofs: &[(u32, usize)],
) -> Stopping<usize> {
    let (head, left_arguments) = reader.closure.applied(left).expect("a call");
    let (_, right_arguments) = reader.closure.applied(right).expect("a call");
    let callee = &reader.callees[head.0 as usize];
    let parameters = callee.parameters;
    let value_of = |at: Node| reader.nodes[at.0 as usize].value;
    let mut fields = Vec::with_capacity(left_arguments.len() - parameters);
    for position in parameters..left_arguments.len() {
        match proofs.iter().find(|&&(at, _)| at as usize == position) {
            Some(&(_, proof)) => fields.push(Part::Step(proof)),
            None => {
                let read = &reader.nodes[right_arguments[position].0 as usize];
                let (of, value) = (read.type_, read.value);
                fields.push(Part::Value(reflexivity_at(check, lemmas, of, value)?));
            }
        }
    }
    // The type the row is of: where the left side is written, the type its
    // constructor gives at its arguments, since the type a node is read at
    // may wait on an unknown that the proof is to fix, as where a cast is
    // proposed; a value read by its fields was read at a type known.
    let mut left_value = value_of(left);
    let written = written_with_constructor(check, left_value)?;
    let of = match (callee.kind, reader.nodes[left.0 as usize].callee) {
        (Calls::Constructor { .. }, Some(constructor)) if written => {
            let mut telescope = check.checker.rules.converting().telescope(constructor)?;
            for &argument in left_arguments {
                luminus_checker_asking::unify::give_fitted(
                    check,
                    &mut telescope,
                    value_of(argument),
                )?;
            }
            check.checker.rules.converting().result(&telescope)?
        }
        _ => reader.nodes[left.0 as usize].type_,
    };
    if let Calls::Constructor { indexed: false, .. } = callee.kind
        && !written
    {
        let number = reader
            .closure
            .head_form(head)
            .constructor
            .as_ref()
            .ok_or(luminus_rules::Wrong::malformed())?
            .number;
        let field_values: Vec<Value> = left_arguments[parameters..]
            .iter()
            .map(|&at| value_of(at))
            .collect();
        left_value =
            luminus_checker_asking::unify::constructor_fields(check, of, number, &field_values)?
                .and_then(|at| at.value)
                .ok_or(luminus_rules::Wrong::malformed())?;
    }
    let type_ = luminus_checker_asking::unify::applied(
        check,
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, left_value, value_of(right)],
    )?
    .0;
    Ok(writing.push(type_, Part::Tuple(fields)))
}

/// `.Reflexivity` of a value at its type.
fn reflexivity_at(
    check: &mut Asking<'_, '_>,
    lemmas: &Lemmas,
    of: Value,
    value: Value,
) -> Stopping<Value> {
    let type_ = luminus_checker_asking::unify::applied(
        check,
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, value, value],
    )?
    .0;
    Ok(luminus_checker_asking::unify::constructor_fields(
        check,
        type_,
        ConstructorNumber::ONLY,
        &[],
    )?
    .and_then(|at| at.value)
    .ok_or(luminus_rules::Wrong::malformed())?)
}

/// The congruence of a field of two values: `congruence` over the
/// function that takes the field.
fn congruence_of_field(
    check: &mut Asking<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    (left, right): (Node, Node),
    field: u32,
    proofs: &[(u32, usize)],
) -> Stopping<usize> {
    let [(_, proof)] = proofs else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let (_, left_subject) = reader.closure.applied(left).expect("a field");
    let (_, right_subject) = reader.closure.applied(right).expect("a field");
    let read = &reader.nodes[left.0 as usize];
    let (result_type, record) = (
        read.type_,
        read.callee.ok_or(luminus_rules::Wrong::malformed())?,
    );
    let variable = check.checker.rules.writing().proof_binder(record);
    let type_ = equation_of(check, reader, lemmas, left, right)?;
    let value = Part::Apply(
        Box::new(Part::Value(lemmas.congruence)),
        vec![
            Part::Value(record),
            Part::Value(result_type),
            Part::Function {
                kind: luminus_rules::terms::Kind::Erased,
                binders: vec![(variable, Part::Value(record), None)],
                body: Box::new(Part::Field(
                    Box::new(Part::Value(Value::Local(variable))),
                    field,
                )),
            },
            Part::Value(reader.nodes[left_subject[0].0 as usize].value),
            Part::Value(reader.nodes[right_subject[0].0 as usize].value),
            Part::Step(*proof),
        ],
    );
    Ok(writing.push(type_, value))
}

/// The head of a call alone, unapplied: for a call of a definition the
/// mention the call holds, which is no new mention; for any other head
/// the closure reads as a member, its mention: a member that never
/// unfolds at its arguments, and a constructor of a proposition or of a
/// quotient.
fn head_alone(check: &mut Searching<'_, '_>, call: Value, import: Import) -> Stopping<Value> {
    if let Some(neutral) = check
        .checker
        .rules
        .converting()
        .settled_forced(call)?
        .neutral()
        && let Some(of) = check.checker.rules.neutral(neutral).of
    {
        return Ok(Value::Neutral(of));
    }
    Ok(luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(import),
        &[],
    )?
    .0)
}

/// A call as a congruence reads it: its member, the type of its head at
/// its mention, and the type of its result.
struct Called {
    import: Import,
    callee: Value,
    result: Value,
}

/// The congruence of a call of `head`, of type `callee`, at `arguments`,
/// over the function of those at `differing`: of the one argument where
/// one differs, of the tuple of them where several do. `ends` are the two
/// values of what differs and the proof that they are equal. The
/// function names nothing of the scope a lambda does not capture
/// (`language/syntax.md`, What no lambda captures): the arguments that do
/// not differ are passed first in a tuple, by `congruence_with`, and the
/// function reads each as a field of it, its binder `held`. The types of
/// the tuple's fields are those of the callee's binders, each under the
/// fields before it; what differs and the call's result are typed over
/// them, as a function of `held` too. Where every argument differs,
/// nothing is held and it is `congruence`. O(the arguments), each type
/// written three times.
fn congruence_of_call(
    check: &mut Asking<'_, '_>,
    lemmas: &Lemmas,
    (head, callee): (Value, Value),
    arguments: &[Value],
    differing: &[usize],
    ends: [Part; 3],
) -> Stopping<Part> {
    let held = check.checker.rules.writing().proof_name();
    let whole = (differing.len() > 1).then(|| check.checker.rules.writing().proof_name());
    let mut telescope = check.checker.rules.converting().telescope(callee)?;
    // The binders of the tuple held, and of what differs; each kept
    // argument named in a function by a step that reads its field.
    let mut kept: Vec<luminus_rules::PartBinder> = Vec::new();
    let mut kept_values = Vec::new();
    let mut fields = Vec::new();
    let mut apart: Vec<luminus_rules::PartBinder> = Vec::new();
    let mut call = Vec::with_capacity(arguments.len());
    for (position, &argument) in arguments.iter().enumerate() {
        let type_ = check.checker.rules.converting().parameter(&telescope)?;
        let variable = check.checker.rules.writing().proof_binder(type_);
        luminus_checker_asking::unify::give_fitted(check, &mut telescope, Value::Local(variable))?;
        match differing.iter().position(|&at| at == position) {
            Some(field) => {
                apart.push((variable, Part::Value(type_), None));
                call.push(match whole {
                    Some(whole) => {
                        Part::Field(Box::new(Part::Value(Value::Local(whole))), field as u32)
                    }
                    None => Part::Value(Value::Local(variable)),
                });
            }
            None => {
                fields.push(ProofStep {
                    type_: Part::Value(type_),
                    value: Part::Field(
                        Box::new(Part::Value(Value::Local(held))),
                        kept.len() as u32,
                    ),
                    names: Some(variable),
                });
                kept.push((variable, Part::Value(type_), None));
                kept_values.push(Part::Value(argument));
                call.push(Part::Value(Value::Local(variable)));
            }
        }
    }
    let result = Part::Value(check.checker.rules.converting().result(&telescope)?);
    let over = match (whole, apart.as_slice()) {
        (None, [(_, type_, _)]) => type_.clone(),
        (None | Some(_), _) => Part::TupleType {
            binders: apart.clone(),
        },
    };
    let argument = match (whole, apart.as_slice()) {
        (None, [(variable, _, _)]) => *variable,
        (Some(whole), _) => whole,
        (None, _) => return Err(luminus_rules::Wrong::malformed().into()),
    };
    let body = Part::Apply(Box::new(Part::Value(head)), call);
    let erased = luminus_rules::terms::Kind::Erased;
    let [left, right, equal] = ends;
    if kept.is_empty() {
        return Ok(Part::Apply(
            Box::new(Part::Value(lemmas.congruence)),
            vec![
                over.clone(),
                result,
                Part::Function {
                    kind: erased,
                    binders: vec![(argument, over, None)],
                    body: Box::new(body),
                },
                left,
                right,
                equal,
            ],
        ));
    }
    // A part read under the fields of `held`, each named as its binder.
    let under_held = |part: Part| Part::Sequence {
        steps: fields.clone(),
        result: Box::new(part),
    };
    let tuple_type = Part::TupleType { binders: kept };
    let of_held = |part: Part| Part::Function {
        kind: erased,
        binders: vec![(held, tuple_type.clone(), None)],
        body: Box::new(under_held(part)),
    };
    Ok(Part::Apply(
        Box::new(Part::Value(lemmas.congruence_with)),
        vec![
            tuple_type.clone(),
            of_held(over.clone()),
            of_held(result),
            Part::Function {
                kind: erased,
                binders: vec![
                    (held, tuple_type.clone(), None),
                    (argument, under_held(over), None),
                ],
                body: Box::new(under_held(body)),
            },
            Part::Tuple(kept_values),
            left,
            right,
            equal,
        ],
    ))
}

/// The congruence of a call at the arguments `left`, whose value it is,
/// and the same call at `right`, whose arguments differ at the positions
/// of `proofs`.
fn congruence_over(
    check: &mut Searching<'_, '_>,
    lemmas: &Lemmas,
    writing: &mut Writing,
    called: &Called,
    (left_arguments, left_value): (Vec<Value>, Value),
    (right_arguments, right_value): (&[Value], Value),
    proofs: &[(u32, usize)],
) -> Stopping<usize> {
    let (import, callee_type, result_type) = (called.import, called.callee, called.result);
    let head = head_alone(check, left_value, import)?;
    let mut current = left_arguments;
    let mut current_value = left_value;
    let mut chain: Option<usize> = None;
    for (turn, &(position, proof)) in proofs.iter().enumerate() {
        let position = position as usize;
        let mut next = current.clone();
        next[position] = right_arguments[position];
        let next_value = if turn + 1 == proofs.len() {
            right_value
        } else {
            luminus_checker_asking::unify::applied(
                &mut check.asking(),
                luminus_rules::Callee::Member(import),
                &next,
            )?
            .0
        };
        let type_ = luminus_checker_asking::unify::applied(
            &mut check.asking(),
            luminus_rules::Callee::Member(lemmas.equal),
            &[result_type, current_value, next_value],
        )?
        .0;
        let value = congruence_of_call(
            &mut check.asking(),
            lemmas,
            (head, callee_type),
            &current,
            &[position],
            [
                Part::Value(current[position]),
                Part::Value(next[position]),
                Part::Step(proof),
            ],
        )?;
        let step = writing.push(type_, value);
        chain = Some(match chain {
            None => step,
            Some(before) => {
                let start = left_value;
                let type_ = luminus_checker_asking::unify::applied(
                    &mut check.asking(),
                    luminus_rules::Callee::Member(lemmas.equal),
                    &[result_type, start, next_value],
                )?
                .0;
                let value = Part::Apply(
                    Box::new(Part::Value(lemmas.transitivity)),
                    vec![
                        Part::Value(result_type),
                        Part::Value(start),
                        Part::Value(current_value),
                        Part::Value(next_value),
                        Part::Step(before),
                        Part::Step(step),
                    ],
                );
                writing.push(type_, value)
            }
        });
        current = next;
        current_value = next_value;
    }
    Ok(chain.expect("a congruence where an argument differs"))
}

/// The refutation of the innermost value in scope whose type no
/// constructor of which can be built (rule 5 of `language/theory.md`,
/// Rules), at the type `motive`: the `match` with no branch on the
/// value, which coverage accepts since each constructor that fits is
/// never built (`language/syntax.md`, `match`), or, of a tuple type,
/// which no `match` takes apart, the refutation of its field of such a
/// type. None where no value in scope is of such a type. O(the depth of
/// the tuples around the value refuted, each field's type asked once).
pub(crate) fn refuted_by_scope(
    check: &mut Searching<'_, '_>,
    motive: Value,
) -> Stopping<Option<Part>> {
    let Some((value, type_)) =
        luminus_checker_asking::unify::never_built_here(&mut check.asking())?
    else {
        return Ok(None);
    };
    let motive = Box::new(Part::Value(motive));
    check.nested(|check| {
        let (mut value, mut part, mut type_) = (value, Part::Value(value), type_);
        'tuples: loop {
            let weak = check.checker.rules.converting().weak_head(type_)?;
            let called = luminus_checker_asking::shapes::called(
                &mut check.asking(),
                luminus_checker_asking::shapes::Stands::AsItStands,
                weak,
            )?;
            if let Some((mentioned, _)) = called
                && check
                    .checker
                    .members
                    .constructors(mentioned.block, mentioned.member)
                    .is_some()
            {
                return Ok(Some(Part::NoBranch {
                    scrutinee: Box::new(part),
                    motive,
                }));
            }
            let Some((fields, _)) =
                luminus_checker_report::printer::field_signs(check.checker, type_)?
            else {
                return Ok(None);
            };
            let Some(mut telescope) = fields.telescope else {
                return Ok(None);
            };
            for field in 0..fields.count as u32 {
                let field_type = check.checker.rules.converting().parameter(&telescope)?;
                let field_value = check.checker.rules.field_of(value, field)?;
                luminus_checker_asking::unify::give_fitted(
                    &mut check.asking(),
                    &mut telescope,
                    field_value,
                )?;
                let never = matches!(
                    check
                        .checker
                        .rules
                        .converting()
                        .built(field_type)
                        .refused_as_none()?,
                    Some(luminus_rules::Built::Never)
                );
                if never {
                    (value, part, type_) =
                        (field_value, Part::Field(Box::new(part), field), field_type);
                    continue 'tuples;
                }
            }
            return Ok(None);
        }
    })
}

/// The proof of `Empty` from a contradiction the closure found.
fn refuted(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    conflict: &Conflict,
) -> Stopping<Part> {
    match conflict {
        Conflict::Disjoint(one, other) => {
            let place = proof_of(check, reader, lemmas, writing, *one, *other)?;
            Ok(Part::NoBranch {
                scrutinee: Box::new(Part::Step(place)),
                motive: Box::new(Part::Value(lemmas.empty)),
            })
        }
        Conflict::Differs(place) => {
            let (left, right) = reader.closure.difference_given(*place);
            let difference = reader.differences[*place as usize];
            let proof = proof_of(check, reader, lemmas, writing, left, right)?;
            Ok(Part::Apply(
                Box::new(Part::Value(difference.proof)),
                vec![Part::Step(proof)],
            ))
        }
        Conflict::Excluded(place, call) => {
            let scrutinee = reader.closure.exclusion_given(*place);
            let exclusion = reader.exclusions[*place as usize];
            let proof = proof_of(check, reader, lemmas, writing, scrutinee, *call)?;
            // The hypothesis at the fields of the call and the proof that
            // the scrutinee is it.
            let (head, arguments) = reader
                .closure
                .applied(*call)
                .ok_or(luminus_rules::Wrong::malformed())?;
            let constructor = reader
                .closure
                .head_form(head)
                .constructor
                .as_ref()
                .ok_or(luminus_rules::Wrong::malformed())?;
            let fields: Vec<Value> = arguments
                .iter()
                .zip(&constructor.fields)
                .filter(|(_, field)| **field)
                .map(|(node, _)| reader.nodes[node.0 as usize].value)
                .collect();
            let equality =
                excluded_equality(check, reader, lemmas, writing, exclusion, &fields, proof)?;
            let mut parts: Vec<Part> = fields.into_iter().map(Part::Value).collect();
            parts.push(equality);
            Ok(Part::Apply(Box::new(Part::Value(exclusion.proof)), parts))
        }
        Conflict::Cycle(cycle) => cycle_refuted(check, reader, lemmas, writing, cycle),
    }
}

/// The proof of the equation an exclusion takes at the fields of a value
/// of its constructor, given the step that proves the scrutinee that
/// value: that step itself, or of a `type` with an index the tuple of
/// the equalities of the indices and that step, the value cast along
/// indices that convert being the value. Each index is proved as the
/// closure proves its two sides equal, or by `.Reflexivity` where they
/// convert.
fn excluded_equality(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    exclusion: Given,
    fields: &[Value],
    proof: usize,
) -> Stopping<Part> {
    let mut telescope = check
        .checker
        .rules
        .converting()
        .telescope(exclusion.type_)?;
    for &field in fields {
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut telescope, field)?;
    }
    let equation = check.checker.rules.converting().parameter(&telescope)?;
    let Some([of, left, right]) = check.checker.rules.converting().equal_sides(equation)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    if check
        .checker
        .rules
        .converting()
        .settled_head(of)?
        .tuple_type()
        .is_none()
    {
        return Ok(Part::Step(proof));
    }
    let Some((signs, _)) = luminus_checker_report::printer::field_signs(check.checker, of)? else {
        return Err(luminus_rules::Wrong::malformed().into());
    };
    let mut tuple = signs.telescope.ok_or(luminus_rules::Wrong::malformed())?;
    let mut equalities = Vec::with_capacity(signs.count);
    for field in 0..signs.count.saturating_sub(1) as u32 {
        let type_ = check.checker.rules.converting().parameter(&tuple)?;
        let (one, other) = (
            check.checker.rules.field_of(left, field)?,
            check.checker.rules.field_of(right, field)?,
        );
        luminus_checker_asking::unify::give_fitted(&mut check.asking(), &mut tuple, one)?;
        let (one_node, other_node) = (
            intern(check, reader, one, type_)?,
            intern(check, reader, other, type_)?,
        );
        if reader.closure.equal(one_node, other_node) {
            let step = proof_of(check, reader, lemmas, writing, one_node, other_node)?;
            equalities.push(Part::Step(step));
        } else {
            let reflexive = luminus_checker_asking::unify::applied(
                &mut check.asking(),
                luminus_rules::Callee::Member(lemmas.equal),
                &[type_, one, one],
            )?
            .0;
            let reflexivity = luminus_checker_asking::unify::constructor_fields(
                &mut check.asking(),
                reflexive,
                ConstructorNumber::ONLY,
                &[],
            )?
            .and_then(|at| at.value)
            .ok_or(luminus_rules::Wrong::malformed())?;
            equalities.push(Part::Value(reflexivity));
        }
    }
    equalities.push(Part::Step(proof));
    Ok(Part::Tuple(equalities))
}

/// The step that proves two nodes of one class equal, written with the
/// steps it needs.
fn proof_of(
    check: &mut Searching<'_, '_>,
    reader: &Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    left: Node,
    right: Node,
) -> Stopping<usize> {
    if left == right {
        // One node: `.Reflexivity`.
        let node = &reader.nodes[left.0 as usize];
        let (of, value) = (node.type_, node.value);
        let type_ = luminus_checker_asking::unify::applied(
            &mut check.asking(),
            luminus_rules::Callee::Member(lemmas.equal),
            &[of, value, value],
        )?
        .0;
        let proof = luminus_checker_asking::unify::constructor_fields(
            &mut check.asking(),
            type_,
            ConstructorNumber::ONLY,
            &[],
        )?
        .and_then(|at| at.value)
        .ok_or(luminus_rules::Wrong::malformed())?;
        return Ok(writing.push(type_, Part::Value(proof)));
    }
    let (steps, last) = reader.closure.explain(left, right).expect("one class");
    // A fresh explanation numbers its steps from zero.
    writing.placed.clear();
    written(check, reader, lemmas, writing, &steps, last)
}

/// A cycle refuted: with `x` the field the last constructor of the cycle
/// leads back by, and `t` the first constructor with each field of the
/// cycle replaced by the next constructor, down to `x`, the steps prove
/// `x == t`; `t` holds `x` under constructors only, and the function
/// `function (z, same: Equal(z, t[z])) -> Empty { match same { } }`,
/// whose `z` is a variable, is applied to `x` and that proof.
fn cycle_refuted(
    check: &mut Searching<'_, '_>,
    reader: &mut Reader,
    lemmas: &Lemmas,
    writing: &mut Writing,
    cycle: &[(Node, u32)],
) -> Stopping<Part> {
    let value_of = |reader: &Reader, at: Node| reader.nodes[at.0 as usize].value;
    let &(last, last_position) = cycle.last().expect("a cycle of one constructor or more");
    let x = reader.closure.applied(last).expect("a constructor").1[last_position as usize];
    let of = reader.nodes[x.0 as usize].type_;
    // The term over `x`, built from the last constructor inwards: each
    // constructor's value with its field replaced by the term so far.
    let variable = check.checker.rules.writing().proof_binder(of);
    let (mut over_x, mut over_z) = (value_of(reader, x), Value::Local(variable));
    let mut terms = Vec::with_capacity(cycle.len());
    for &(constructor, position) in cycle.iter().rev() {
        let (head, arguments) = reader.closure.applied(constructor).expect("a constructor");
        let (Calls::Member(import) | Calls::Constructor { import, .. }) =
            reader.callees[head.0 as usize].kind
        else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        let mut values: Vec<Value> = arguments.iter().map(|&at| value_of(reader, at)).collect();
        values[position as usize] = over_x;
        over_x = luminus_checker_asking::unify::applied(
            &mut check.asking(),
            luminus_rules::Callee::Member(import),
            &values,
        )?
        .0;
        values[position as usize] = over_z;
        over_z = luminus_checker_asking::unify::applied(
            &mut check.asking(),
            luminus_rules::Callee::Member(import),
            &values,
        )?
        .0;
        terms.push(over_x);
    }
    terms.reverse();
    // `x == c0`, then `c_k == t_k` by congruence at the field of the
    // cycle, from `arg == c_(k+1)` and `c_(k+1) == t_(k+1)`.
    let first = cycle[0].0;
    let mut proof = if x == first {
        None
    } else {
        Some(proof_of(check, reader, lemmas, writing, x, first)?)
    };
    let mut inner: Option<usize> = None;
    for at in (0..cycle.len()).rev() {
        let (constructor, position) = cycle[at];
        let (head, arguments) = reader.closure.applied(constructor).expect("a constructor");
        let field = arguments[position as usize];
        let next_term = if at + 1 == cycle.len() {
            None
        } else {
            Some((cycle[at + 1].0, terms[at + 1]))
        };
        let Some((next_constructor, next_term)) = next_term else {
            // The last constructor is its own term: `t_last` is `c_last`.
            continue;
        };
        // `field == next_term`: `field == c_(k+1)`, then `c_(k+1) ==
        // t_(k+1)` where that is no one node.
        let to_constructor = if field == next_constructor {
            None
        } else {
            Some(proof_of(
                check,
                reader,
                lemmas,
                writing,
                field,
                next_constructor,
            )?)
        };
        let field_type = reader.nodes[field.0 as usize].type_;
        let field_proof = match (to_constructor, inner) {
            (Some(one), Some(two)) => {
                let type_ = luminus_checker_asking::unify::applied(
                    &mut check.asking(),
                    luminus_rules::Callee::Member(lemmas.equal),
                    &[field_type, value_of(reader, field), next_term],
                )?
                .0;
                let value = Part::Apply(
                    Box::new(Part::Value(lemmas.transitivity)),
                    vec![
                        Part::Value(field_type),
                        Part::Value(value_of(reader, field)),
                        Part::Value(value_of(reader, next_constructor)),
                        Part::Value(next_term),
                        Part::Step(one),
                        Part::Step(two),
                    ],
                );
                writing.push(type_, value)
            }
            (Some(one), None) => one,
            (None, Some(two)) => two,
            (None, None) => {
                // The field is the next constructor, which is its own
                // term: so is this constructor.
                inner = None;
                continue;
            }
        };
        // `c_k == t_k`, by congruence at the field.
        let (Calls::Member(import) | Calls::Constructor { import, .. }) =
            reader.callees[head.0 as usize].kind
        else {
            return Err(luminus_rules::Wrong::malformed().into());
        };
        let callee_type = reader.nodes[constructor.0 as usize]
            .callee
            .ok_or(luminus_rules::Wrong::malformed())?;
        let values: Vec<Value> = arguments
            .iter()
            .map(|&node| value_of(reader, node))
            .collect();
        let head_value = head_alone(check, value_of(reader, constructor), import)?;
        let result_type = reader.nodes[constructor.0 as usize].type_;
        let type_ = luminus_checker_asking::unify::applied(
            &mut check.asking(),
            luminus_rules::Callee::Member(lemmas.equal),
            &[result_type, value_of(reader, constructor), terms[at]],
        )?
        .0;
        let value = congruence_of_call(
            &mut check.asking(),
            lemmas,
            (head_value, callee_type),
            &values,
            &[position as usize],
            [
                Part::Value(value_of(reader, field)),
                Part::Value(next_term),
                Part::Step(field_proof),
            ],
        )?;
        inner = Some(writing.push(type_, value));
    }
    // `x == t0`.
    let t0 = terms[0];
    let to_term = match (proof.take(), inner) {
        (Some(one), Some(two)) => {
            let type_ = luminus_checker_asking::unify::applied(
                &mut check.asking(),
                luminus_rules::Callee::Member(lemmas.equal),
                &[of, value_of(reader, x), t0],
            )?
            .0;
            let value = Part::Apply(
                Box::new(Part::Value(lemmas.transitivity)),
                vec![
                    Part::Value(of),
                    Part::Value(value_of(reader, x)),
                    Part::Value(value_of(reader, first)),
                    Part::Value(t0),
                    Part::Step(one),
                    Part::Step(two),
                ],
            );
            writing.push(type_, value)
        }
        (Some(one), None) => one,
        (None, Some(two)) => two,
        (None, None) => unreachable!("a node is not its own constructor"),
    };
    // The refutation, over `z`.
    let same_type = luminus_checker_asking::unify::applied(
        &mut check.asking(),
        luminus_rules::Callee::Member(lemmas.equal),
        &[of, Value::Local(variable), over_z],
    )?
    .0;
    let same = check.checker.rules.writing().proof_binder(same_type);
    let function = Part::Function {
        kind: luminus_rules::terms::Kind::Erased,
        binders: vec![
            (variable, Part::Value(of), None),
            (same, Part::Value(same_type), None),
        ],
        body: Box::new(Part::NoBranch {
            scrutinee: Box::new(Part::Value(Value::Local(same))),
            motive: Box::new(Part::Value(lemmas.empty)),
        }),
    };
    let function_type = Part::FunctionType {
        binders: vec![
            (variable, Part::Value(of), None),
            (same, Part::Value(same_type), None),
        ],
        result: Box::new(Part::Value(lemmas.empty)),
    };
    writing.steps.push(ProofStep {
        type_: function_type,
        value: function,
        names: None,
    });
    let refutation = writing.steps.len() - 1;
    Ok(Part::Apply(
        Box::new(Part::Step(refutation)),
        vec![Part::Value(value_of(reader, x)), Part::Step(to_term)],
    ))
}

/// What the message of two terms not proved equal is made from
/// (`deciders::Said`): the two, printed only when the message is made,
/// and where they differ (`differ_at`).
pub(crate) struct NotEqual {
    left: Value,
    right: Value,
    place: Place,
}

impl NotEqual {
    /// The message, the two sides printed where the walk stands.
    pub(crate) fn message(&self, check: &mut Checker<'_>) -> Message {
        let left = luminus_checker_report::printer::printed(check, self.left);
        let right = luminus_checker_report::printer::printed(check, self.right);
        Message::new(
            "`{left}` and `{right}` are not proved equal by the equations in scope: they differ {place}",
        )
        .with("left", luminus_diagnostics::Value::Text(left))
        .with("right", luminus_diagnostics::Value::Text(right))
        .with("place", luminus_diagnostics::Value::Text(self.place.said()))
    }
}

/// Where the two sides of a goal not proved differ: the argument taken
/// at each head, outermost first, empty where they differ at their
/// heads; or nothing said of where.
struct Place(Option<Vec<usize>>);

impl Place {
    /// As a message says it.
    fn said(&self) -> String {
        let Some(path) = &self.0 else {
            return String::new();
        };
        if path.is_empty() {
            return "at their heads".to_string();
        }
        let places: Vec<String> = path
            .iter()
            .rev()
            .map(|at| format!("argument {at}"))
            .collect();
        format!("at {}", places.join(" of "))
    }
}

/// Where the two sides of a goal not proved differ: down the arguments
/// of one head while all but one are equal.
fn differ_at(reader: &Reader, left: Node, right: Node) -> Place {
    let mut path = Vec::new();
    let (mut one, mut other) = (left, right);
    while let (Some((head, one_arguments)), Some((other_head, other_arguments))) =
        (reader.closure.applied(one), reader.closure.applied(other))
    {
        if head != other_head {
            break;
        }
        let form = reader.closure.head_form(head);
        let differing: Vec<usize> = (0..one_arguments.len())
            .filter(|&at| {
                !matches!(form.positions[at], Position::Skipped)
                    && !reader.closure.equal(one_arguments[at], other_arguments[at])
            })
            .collect();
        let [at] = differing.as_slice() else {
            break;
        };
        path.push(*at + 1);
        one = one_arguments[*at];
        other = other_arguments[*at];
    }
    Place(Some(path))
}
