//! The decision tree of patterns (`language/syntax.md`, `match`: Rows, The
//! motive; Patterns in a binding; Lambdas): the one mechanism a `match`
//! (`matches.rs`), a binding by a pattern with or without `else` and a
//! lambda's parameter that is a pattern (`functions.rs`) are each written
//! by.
//!
//! - **The subject** is a hole for the scrutinee's node, read with no type
//!   expected; its type is the checker's `Infer` of it, where nothing
//!   runs.
//! - **The motive** is a hole of the scope of the `match`, made where the
//!   tree takes a place apart by a `match` of the core, of the sort
//!   written at the `match`, mentioned under the scrutinee's binder and
//!   not naming it: the type expected decides it, where the checker's
//!   rule requires it to fit before any branch is checked
//!   (`luminus_checker`, `check_match`), and a branch's type where none is
//!   expected. A branch is checked where its refinement is in force, so
//!   the type expected reads the scrutinee as the branch's constructor
//!   without the motive naming it.
//! - **The rows** are the branches, tried in order. A row is the
//!   patterns it still has to test, each a constructor's or a tuple's, on
//!   a place,
//!   and the names it has bound, each to a place. A place is the subject,
//!   or a field a split bound, by the level of its variable.
//! - **The tree** tests, at each step, the first place in reading order
//!   where the first row has a constructor. Where the first row has no
//!   test left, it is the row taken: a leaf, its body a hole for the
//!   branch's block, under the names the row bound. Otherwise the place is
//!   taken apart by a `match` of the core: the branch of each constructor
//!   a row names holds the rows that name it, each testing the fields its
//!   pattern places on the constructor's fields (`entries.rs`, `placed`),
//!   and the rows that test nothing there; the default branch holds the
//!   rows that test nothing there alone, and stands where a constructor
//!   is named by no row. A row after one with no test left is never taken
//!   in that branch. Which constructor a branch's unification omits, the
//!   context its fields are bound in, with what it solved in force, and
//!   how many hypotheses it states are the checker's (`branching`).
//! - **A tuple pattern** (`language/syntax.md`, Tuple types) opens its
//!   place (`opened`): a statement of the core binds a variable for each
//!   field, in the context the checker says (`opening`), and each row
//!   that tests the place tests the fields its pattern places on them, as
//!   a tuple's entries are placed. A tuple has one value of its shape, so
//!   the step has one branch. One entry that is a bare name names a field,
//!   never a place.
//!
//! This is the compilation to decision trees with the default matrix
//! (Maranget, "Compiling pattern matching to good decision trees", 2008,
//! section 3), the column chosen by the first row (its heuristic `f`;
//! Lean's `Meta/Match`, row-major; Cockx and Abel, "Elaborating dependent
//! (co)pattern matching", 2018, section 5.2). A constructor no row names
//! is never looked at: it goes to the default branch.
//!
//! **A binding by a pattern** (`bound`), `pattern = e; rest` or with
//! `else`, is a row whose body is the rest of its block, before the
//! branches after `else`, and its tree is written along the path to that
//! row's leaf (`along`): each split there is a statement of the block that
//! takes the place apart (`Take`), of the binding's constructor, the rest
//! of the block its branch and the trees of the other rows its other
//! branches, or that opens a tuple (`Open`); the type of the rest is a
//! hole of the sort written at the statement.
//! **A lambda's parameter that is a pattern** is a binder with no name,
//! taken apart the same way at the head of the body
//! (`parameter_taken`), from the binder's variable.
//!
//! The tree is walked whole before a term is written, as one decision:
//! the walk asks what the checker says of each split, and counts the
//! leaves that are code each row's body is taken at. A body taken at two
//! is one body called at each, a join point (`joins.rs`, `rows_joined`)
//! bound in front of the tree, of the type of the form's hole, which the
//! type expected tells before the tree is read: the tree is walked again
//! under the join points, since which leaves take a body is known only
//! once it is walked, and the tree must stand under the names its leaves
//! call (`walked_joined`). That the subject is none of each earlier row
//! made only of constructors is a binder of it, `= _` (`facts_told`),
//! which each call leaves out and the stages after unification find where
//! the leaf stands. Then each leaf's body hole is made, in the order of
//! the walk, and the terms are written from the leaves up.
//!
//! Time: each split reads every row once, O(rows × their tests), and a
//! row is copied into the branch of each constructor it does not rule
//! out, so rows of wildcards over `n` places may cost exponentially in
//! `n`, as any decision tree does (Maranget 2008, section 9); beside, for
//! each split, the checker's question of its place and one unification
//! for each constructor with rows. Space: the steps of the tree.

use luminus_checker::{
    Branching, EntriesWrong, Former, Scope, TupleExpected, Wrong, branching, builds_erased,
    opening, taken_former, tuple_expected, value_at,
};
use luminus_names::Role;
use luminus_rules::{Acting, Array, Hole, Refusal, ask, indices, waits};
use luminus_syntax::{Node, Pattern, StatementForm, Token};
use luminus_terms::{Branch, Default, Name, Term};

use crate::Elaborating;
use crate::features::entries::{
    Callee, Leaving, One, Place as EntryPlace, Sign, applied, applied_to, built, called, placed,
};
use crate::features::functions::{Sequenced, Taking};
use crate::features::names::{constructor_in, role_written};
use crate::features::{At, joins, left_out, part};
use crate::holes::{Locals, Reading, Stands, TypeOfHole, made, place_of};

/// A value a pattern looks at: the subject, or a field a split bound, by
/// the level of its variable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Place {
    Subject,
    Field(u32),
}

/// A branch of the source as the tree reads it.
#[derive(Clone, Copy, Debug)]
struct Row {
    /// The patterns left to test, in reading order, each a constructor's,
    /// on a place.
    tests: Array<(Place, Node)>,
    /// The names bound, each to a place.
    names: Array<(Token, Place)>,
    /// The branch it is, by its place among the branches.
    branch: u32,
}

/// A step of the tree, as the walk finds it. A step is numbered by its
/// place in the walk, which goes by levels, so a step's branches come
/// after it.
#[derive(Clone, Copy, Debug)]
enum Step {
    /// The row of the branch taken here, at a scope as deep as `depth`.
    Leaf {
        branch: u32,
        names: Array<(Token, Place)>,
        scope: Scope,
        depth: u32,
    },
    /// The place taken apart, at a scope as deep as `depth`.
    Split {
        place: Place,
        depth: u32,
        branches: Array<Taken>,
        /// The step of the default branch, where it stands.
        default: Option<u32>,
    },
    /// The place, a tuple, opened into its fields, named `names`, at a
    /// scope as deep as `depth`; `step` is the step under them.
    Open {
        place: Place,
        depth: u32,
        names: Array<Option<Token>>,
        step: u32,
    },
}

/// The branch of a constructor a split writes.
#[derive(Clone, Copy, Debug)]
struct Taken {
    number: u32,
    /// The name of each field, then of each hypothesis.
    names: Array<Option<Token>>,
    /// The type of each hypothesis, under the names before it.
    hypotheses: Array<Term>,
    step: u32,
}

/// A step to walk: its rows, its scope, how deep it is, and whether code
/// runs there.
#[derive(Clone, Copy, Debug)]
struct Pending {
    rows: Array<Row>,
    scope: Scope,
    depth: u32,
    code: bool,
}

/// The term the tree of `rows`, the branches of the `match` of `at` as
/// (pattern, body), writes: the subject a hole mentioned where the
/// `match` stands, with the node it stands for. The motive is a hole of
/// its scope, made where the tree takes a place apart by a `match` of the
/// core, the one term that mentions it. A body taken at two leaves that
/// are code is a join point bound around the `match`, which each of those
/// leaves calls.
#[waits]
pub(crate) fn tree<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (subject, scrutinee): (Term, Node),
    rows: Array<(Node, Node)>,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let outer = world.locals(at.locals).len() as u32;
    let mut first: Array<Row> = Array::new();
    for branch in 0..rows.len() {
        let (pattern, _) = rows.read(world)[branch];
        let row = Row {
            tests: Array::new(),
            names: Array::new(),
            branch: branch as u32,
        };
        let tested = tested(at, row, (Place::Subject, pattern), world)?;
        first = first.extended(tested.read(world).iter().copied(), world);
    }
    let root = Pending {
        rows: first,
        scope: at.scope,
        depth: outer,
        code: true,
    };
    let tree = walk((at, acting), (subject, scrutinee), root, world).await?;
    let motive = match split_in(tree, world) {
        true => Some(motive_made((at, acting), world).await?),
        false => None,
    };
    let shared = shared_bodies(at, (tree, rows), world)?;
    if !shared.is_empty() && at.reading.ends().is_some() {
        let wrong = Wrong::Unwritten("a row reached on two paths at an end of a loop");
        return Err(at.fault(world, wrong));
    }
    if shared.is_empty() {
        let tree = (subject, motive, outer, tree);
        return written_tree((at, acting), tree, rows, Array::new(), world).await;
    }
    // A body taken at two leaves follows a split.
    let motive = motive.ok_or_else(|| at.fault(world, Wrong::Malformed))?;
    let shared_at = (shared, motive);
    let tree_at = (rows, first);
    let joined = walked_joined(
        (at, acting),
        (subject, scrutinee),
        tree_at,
        shared_at,
        world,
    )
    .await?;
    let tree = (joined.subject, Some(motive), outer, joined.walked);
    let term = written_tree((joined.at, acting), tree, rows, joined.joins, world).await?;
    let bounds: Vec<luminus_terms::Bound> = joined
        .statements
        .read(world)
        .iter()
        .map(|&(type_, value)| luminus_terms::Bound::Join {
            type_,
            value,
            ends: luminus_terms::JoinEnds::Order(Vec::new()),
        })
        .collect();
    let names = vec![None; bounds.len()];
    Ok(world.world.growing().sequence(&bounds, &names, term))
}

/// The tree of the rows `first` walked again under the join points of the
/// bodies `shared` it takes at two leaves that are code, bound where `at`
/// stands (`joins.rs`, `rows_joined`), each to the type of `at`'s hole, or
/// `result` where it has none: which leaves take a body is known only once
/// the tree is walked, and the tree must stand under the names of the join
/// points its leaves call. The second walk asks the questions of the first
/// at scopes one variable deeper for each join point.
#[waits]
fn walked_joined<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (subject, scrutinee): (Term, Node),
    (rows, first): (Array<(Node, Node)>, Array<Row>),
    (shared, result): (Array<joins::Shared>, Hole),
    world: &'w Elaborating<'b>,
) -> Result<Joined<'b>, Refusal> {
    let outer = world.locals(at.locals).len() as u32;
    // The join points are bound where the tree stands.
    if world.world.scope_depth(at.scope) != outer {
        return Err(at.fault(world, Wrong::Malformed));
    }
    let mut with_facts = Array::new();
    for index in indices(0..shared.len()) {
        let one = shared.read(world)[index];
        let facts = facts_told((at, acting), (subject, rows), one.branch, world).await?;
        with_facts = with_facts.with(joins::Shared { facts, ..one }, world);
    }
    let shared = with_facts;
    let (statements, joins, scope, locals) =
        joins::rows_joined((at, acting), (shared, result), world).await?;
    let under = At {
        scope,
        locals,
        ..at
    };
    let depth = outer + shared.len() as u32;
    // The subject, written before the join points, is mentioned under
    // them.
    let subject = {
        let written = world.world.growing();
        let luminus_terms::Form::Unknown { unknown, .. } = written.form(subject) else {
            return Err(at.fault(world, Wrong::Malformed));
        };
        let renaming: Vec<u32> = (0..outer).map(|level| depth - 1 - level).collect();
        written
            .unknown(depth, unknown, &renaming)
            .map_err(|_| at.fault(world, Wrong::Malformed))?
    };
    let root = Pending {
        rows: first,
        scope,
        depth,
        code: true,
    };
    let walked = walk((under, acting), (subject, scrutinee), root, world).await?;
    Ok(Joined {
        statements,
        joins,
        at: under,
        subject,
        walked,
    })
}

/// A tree walked under the join points of the bodies it takes at two
/// leaves: their types and functions, each join point, where the tree
/// stands under them, its subject there, and the tree.
#[derive(Clone, Copy)]
struct Joined<'b> {
    statements: Array<(Term, Term)>,
    joins: Array<joins::RowJoin>,
    at: At<'b>,
    subject: Term,
    walked: Walked,
}

/// The type of each fact a body of the branch `branch` of `rows` reached
/// on two paths has on each path (`language/syntax.md`, Rows): for each
/// row before it made only of constructors, that the subject is none of
/// it, `function (Equal(subject, row)) -> Empty`, the row read as a value,
/// each a hole told it where `at` stands. None where the run plays no
/// `Equal` or no `Empty`.
#[waits]
fn facts_told<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (subject, rows): (Term, Array<(Node, Node)>),
    branch: u32,
    world: &'w Elaborating<'b>,
) -> Result<Array<Hole>, Refusal> {
    let (Some(equal), Some(empty)) = (
        role_written(at, Role::Equal, world),
        role_written(at, Role::Empty, world),
    ) else {
        return Ok(Array::new());
    };
    let sides = {
        let earlier = rows.read(world)[..branch as usize].iter();
        let sides = earlier.flat_map(|&(pattern, _)| closed_sides(at.statement, pattern));
        Array::of(sides.collect::<Vec<Node>>(), world)
    };
    let checker = &world.world;
    let mut facts = Array::new();
    for index in indices(0..sides.len()) {
        let side = sides.read(world)[index];
        let side_at = At { node: side, ..at };
        let (_, row) = part(
            (at, acting),
            (side, Reading::Value),
            (at.scope, at.locals, TypeOfHole::Made),
            world,
        )
        .await?;
        let called = called((side_at, acting), equal, world).await?;
        let given = Array::of([("", subject), ("", row)], world);
        let equation = applied_to((side_at, acting), (called, given), world).await?;
        let binder = luminus_terms::Binder {
            type_: equation,
            name: None,
            mark: None,
            constant: false,
            default: Default::Written,
        };
        let written = checker.growing();
        let fact = written.function_type(luminus_terms::Kind::Erased, &[binder], empty);
        // A told hole answers its type alone: the fact is checked here,
        // which decides the parts it holds.
        ask(checker.infer(checker.asked_at(at.scope, fact))).await?;
        let of = Stands::Node {
            statement: at.index,
            node: side,
            reading: Reading::Value,
            locals: at.locals,
        };
        let place = place_of(at.index, side);
        let hole = crate::holes::told(acting, (of, place), (at.scope, fact), world).await?;
        facts = facts.with(hole, world);
    }
    Ok(facts)
}

/// Whether `walked` takes a place apart by a `match` of the core.
fn split_in(walked: Walked, world: &Elaborating<'_>) -> bool {
    (walked.steps.read(world).iter()).any(|step| matches!(step, Step::Split { .. }))
}

/// The motive of the `match` of `at`: a hole of its scope, of the sort
/// written at the `match`, mentioned under the scrutinee's binder and not
/// naming it, which the type expected decides, or a branch's type where
/// none is expected.
#[waits]
fn motive_made<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    world: &'w Elaborating<'b>,
) -> Result<Hole, Refusal> {
    let of = world.stands.intern(Stands::Node {
        statement: at.index,
        node: at.node,
        reading: at.reading,
        locals: at.locals,
    });
    let unwritten = Stands::Unwritten {
        of,
        place: at.place(),
        told: false,
    };
    made(acting, unwritten, (at.scope, TypeOfHole::None), world).await
}

/// The steps of a tree, as the walk finds them, and the leaves it
/// reaches, each with whether code runs there, in the order of its leaf
/// steps.
#[derive(Clone, Copy)]
struct Walked {
    steps: Array<Step>,
    leaves: Array<(u32, bool)>,
}

/// The bodies `walked` takes at two leaves that are code, each a join point
/// (`language/syntax.md`, Rows), of the branches `rows`: each with the
/// names its row binds, as its first such leaf binds them. Every such leaf
/// binds the same names (LUS2056). What each has on each path is its
/// join point's (`walked_joined`).
fn shared_bodies(
    at: At<'_>,
    (walked, rows): (Walked, Array<(Node, Node)>),
    world: &Elaborating<'_>,
) -> Result<Array<joins::Shared>, Refusal> {
    let statement = at.statement;
    // The names of each leaf that is code, by branch.
    let mut taken: Vec<Vec<Array<(Token, Place)>>> = vec![Vec::new(); rows.len()];
    let leaves = walked.leaves.read(world);
    let mut leaf = 0;
    for step in walked.steps.read(world) {
        if let Step::Leaf { branch, names, .. } = *step {
            if leaves[leaf].1 {
                taken[branch as usize].push(names);
            }
            leaf += 1;
        }
    }
    let mut shared = Array::new();
    for (branch, paths) in taken.iter().enumerate() {
        if paths.len() < 2 {
            continue;
        }
        let (pattern, body) = rows.read(world)[branch];
        let texts = |names: Array<(Token, Place)>| -> Vec<&str> {
            let mut texts: Vec<&str> = names
                .read(world)
                .iter()
                .map(|&(name, _)| statement.token_text(name))
                .collect();
            texts.sort_unstable();
            texts.dedup();
            texts
        };
        let first = texts(paths[0]);
        if paths[1..].iter().any(|&names| texts(names) != first) {
            return Err(at.fault_at(world, pattern, Wrong::NamesDisagree));
        }
        let mut names: Vec<Token> = Vec::new();
        for &(name, _) in paths[0].read(world) {
            let text = statement.token_text(name);
            if !names
                .iter()
                .any(|&known| statement.token_text(known) == text)
            {
                names.push(name);
            }
        }
        shared = shared.with(
            joins::Shared {
                branch: branch as u32,
                body,
                pattern,
                names: Array::of(names, world),
                facts: Array::new(),
            },
            world,
        );
    }
    Ok(shared)
}

/// The patterns made only of constructors, each field placed by its place,
/// that `pattern` is: itself, or of an or-pattern each such side. Each is a
/// value of its type, which a later row reached on two paths has that the
/// subject is not. O(its nodes).
fn closed_sides(statement: luminus_syntax::Statement<'_>, pattern: Node) -> Vec<Node> {
    let mut work = vec![pattern];
    let mut found = Vec::new();
    while let Some(node) = work.pop() {
        match statement.pattern(node) {
            Pattern::Alternatives(sides) => work.extend(sides),
            _ if closed(statement, node) => found.push(node),
            _ => {}
        }
    }
    found
}

/// Whether a pattern is a constructor whose fields are placed by their
/// places, each a pattern of the same kind. O(its nodes).
fn closed(statement: luminus_syntax::Statement<'_>, pattern: Node) -> bool {
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        let Pattern::Constructor { fields, .. } = statement.pattern(node) else {
            return false;
        };
        for field in fields.into_iter().flatten() {
            let entry = statement.entry(field);
            if entry.name.is_some() {
                return false;
            }
            work.push(entry.value);
        }
    }
    true
}

/// The tree of `rows` walked from the step `root`: its steps and the leaves
/// it reaches, the subject a hole mentioned where `at` stands, with the
/// node it stands for.
#[waits]
fn walk<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (subject, scrutinee): (Term, Node),
    root: Pending,
    world: &'w Elaborating<'b>,
) -> Result<Walked, Refusal> {
    // The walk, by levels: `pending` holds every step found, and the step
    // at `walked` is the next to walk.
    let mut pending: Array<Pending> = Array::of([root], world);
    let mut steps: Array<Step> = Array::new();
    let mut leaves: Array<(u32, bool)> = Array::new();
    while steps.len() < pending.len() {
        let Pending {
            rows: walked,
            scope,
            depth,
            code,
        } = pending.read(world)[steps.len()];
        let (place, blamed) = match walked.read(world).first() {
            None => (Place::Subject, scrutinee),
            Some(row) => match row.tests.read(world).first() {
                None => {
                    leaves = leaves.with((row.branch, code), world);
                    let leaf = Step::Leaf {
                        branch: row.branch,
                        names: row.names,
                        scope,
                        depth,
                    };
                    steps = steps.with(leaf, world);
                    continue;
                }
                Some(&(Place::Subject, _)) => (Place::Subject, scrutinee),
                Some(&(place, pattern)) => (place, pattern),
            },
        };
        let place_term = place_written(at, (subject, place), depth, world)?;
        if a_tuple(at, walked, world) {
            let opened = opened((at, acting), (place, place_term), walked, scope, world).await?;
            let first = opened.rows.read(world).first().copied();
            let names = Array::of(
                (0..opened.count).map(|field| {
                    first.and_then(|row| named_at(row, Place::Field(depth + field), world))
                }),
                world,
            );
            let step = Step::Open {
                place,
                depth,
                names,
                step: pending.len() as u32,
            };
            let next = Pending {
                rows: opened.rows,
                scope: opened.scope,
                depth: depth + opened.count,
                code,
            };
            pending = pending.with(next, world);
            steps = steps.with(step, world);
            continue;
        }
        let split = split(
            (at, acting),
            (place, place_term, blamed),
            walked,
            scope,
            world,
        )
        .await?;
        let mut branches = Array::new();
        for index in 0..split.constructors.len() {
            let Entered {
                number,
                fits,
                scope: inside,
                hypotheses,
                rows: specialized,
            } = split.constructors.read(world)[index];
            let bound = world.world.scope_depth(inside) - depth;
            let first = specialized.read(world).first().copied();
            let names = Array::of(
                (0..bound).map(|field| {
                    let place = Place::Field(depth + field);
                    first.and_then(|row| named_at(row, place, world))
                }),
                world,
            );
            let step = pending.len() as u32;
            branches = branches.with(
                Taken {
                    number,
                    names,
                    hypotheses,
                    step,
                },
                world,
            );
            let next = Pending {
                rows: specialized,
                scope: inside,
                depth: depth + bound,
                code: code && fits,
            };
            pending = pending.with(next, world);
        }
        let default = split.default.map(|others| {
            let step = pending.len() as u32;
            let next = Pending {
                rows: others,
                scope,
                depth,
                code,
            };
            pending = pending.with(next, world);
            step
        });
        let step = Step::Split {
            place,
            depth,
            branches,
            default,
        };
        steps = steps.with(step, world);
    }
    Ok(Walked { steps, leaves })
}

/// The term the tree `walked` writes, its subject `subject` and its motive
/// `motive`, a hole of a scope of `motive_depth` variables where the tree
/// splits, each leaf the body of its branch of `rows`, or the call of the
/// join point of its body where `joins` binds one.
#[waits]
fn written_tree<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    tree: (Term, Option<Hole>, u32, Walked),
    rows: Array<(Node, Node)>,
    joins: Array<joins::RowJoin>,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let terms = written_steps((at, acting), tree, (rows, joins), Array::new(), world).await?;
    terms
        .first()
        .copied()
        .flatten()
        .ok_or_else(|| at.fault(world, Wrong::Malformed))
}

/// The term of each step of the tree `walked`, as `written_tree` writes it,
/// but for the steps `path` marks, which the caller writes: none for each,
/// and no body for a leaf among them.
#[waits]
fn written_steps<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (subject, motive, motive_depth, walked): (Term, Option<Hole>, u32, Walked),
    (rows, joins): (Array<(Node, Node)>, Array<joins::RowJoin>),
    path: Array<bool>,
    world: &'w Elaborating<'b>,
) -> Result<Vec<Option<Term>>, Refusal> {
    let outer = world.locals(at.locals).len() as u32;
    let steps = walked.steps;
    let on_path = move |step: u32| path.read(world).get(step as usize) == Some(&true);
    // The body of each leaf, in the order of the branches.
    let ordered = {
        let mut ordered: Vec<(u32, u32)> = (0..steps.len() as u32)
            .filter(|&step| !on_path(step))
            .filter_map(|step| match steps.read(world)[step as usize] {
                Step::Leaf { branch, .. } => Some((branch, step)),
                Step::Split { .. } | Step::Open { .. } => None,
            })
            .collect();
        ordered.sort_unstable();
        Array::of(ordered, world)
    };
    let mut bodies: Array<(u32, Term)> = Array::new();
    // The branches whose join point a leaf that is code calls already.
    let mut called: Array<u32> = Array::new();
    for index in indices(0..ordered.len()) {
        let (branch, step) = ordered.read(world)[index];
        let Step::Leaf {
            names,
            scope,
            depth,
            ..
        } = steps.read(world)[step as usize]
        else {
            continue;
        };
        if names
            .read(world)
            .iter()
            .any(|&(_, place)| place == Place::Subject)
        {
            let wrong = Wrong::Unwritten("a name of the value a `match` takes apart");
            return Err(at.fault(world, wrong));
        }
        let locals = {
            let row = Row {
                tests: Array::new(),
                names,
                branch,
            };
            let bound: Vec<Option<Token>> = (outer..depth)
                .map(|level| named_at(row, Place::Field(level), world))
                .collect();
            world.locals_with(at.locals, &bound)
        };
        let (_, body) = rows.read(world)[branch as usize];
        if let Some(&join) = joins.read(world).iter().find(|join| join.branch == branch) {
            let leaf = (body, scope, locals);
            let call = join_called((at, acting), (join, names, depth), leaf, world).await?;
            // The type of each binder is what the first leaf that is code
            // gives it: said here, before the join point's type is read,
            // which reads the class of each.
            if code_at(walked, step, world) && !called.read(world).contains(&branch) {
                called = called.with(branch, world);
                arguments_fit(at, (join, call, scope), world).await?;
            }
            bodies = bodies.with((step, call), world);
            continue;
        }
        // A branch of an end is an end, and so is a branch after `else`
        // of a binding in the rest of a block that is one.
        let reading = match at.reading.ends() {
            Some(ends) => Reading::End(ends),
            None => Reading::Value,
        };
        let (_, term) = part(
            (at, acting),
            (body, reading),
            (scope, locals, TypeOfHole::Made),
            world,
        )
        .await?;
        bodies = bodies.with((step, term), world);
    }
    let mut terms: Vec<Option<Term>> = vec![None; steps.len()];
    for &(step, term) in bodies.read(world) {
        terms[step as usize] = Some(term);
    }
    written_up(
        at,
        (subject, motive, motive_depth),
        (steps, terms),
        path,
        world,
    )
}

/// The call of the join point `join` at a leaf that binds `names`, as deep
/// as `depth`, at `scope` with the names `locals`: with the place each name
/// of its row is bound to there, each value used once it carries, and a
/// hole for each fact, which the call leaves out (`= _`), found where the
/// leaf stands; the body of its row is the node the call is written at.
#[waits]
fn join_called<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (join, names, depth): (joins::RowJoin, Array<(Token, Place)>, u32),
    (body, scope, locals): (Node, Scope, Locals),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let written = world.world.growing();
    let malformed = move || at.fault(world, Wrong::Malformed);
    let variable = move |level: u32| {
        written
            .variable(depth, depth - 1 - level)
            .map_err(|_| malformed())
    };
    let mut arguments = Array::new();
    for &name in join.names.read(world) {
        let text = at.statement.token_text(name);
        let place = names
            .read(world)
            .iter()
            .rev()
            .find(|&&(bound, _)| at.statement.token_text(bound) == text)
            .map(|&(_, place)| place);
        match place {
            Some(Place::Field(level)) => arguments = arguments.with(variable(level)?, world),
            Some(Place::Subject) => {
                let wrong = Wrong::Unwritten("a name of the value a `match` takes apart");
                return Err(at.fault(world, wrong));
            }
            None => return Err(at.fault(world, Wrong::NamesDisagree)),
        }
    }
    for &level in join.carried.read(world) {
        arguments = arguments.with(variable(level)?, world);
    }
    let function = variable(join.level)?;
    let written_binders = arguments.len() as u32;
    for fact in indices(0..join.facts) {
        let left = crate::holes::Left::Binder {
            index: written_binders + fact,
            within: at.hole,
        };
        let found = left_out((at, acting), (body, left), (scope, locals), world).await?;
        arguments = arguments.with(found, world);
    }
    Ok(written.application(function, arguments.read(world)))
}

/// Whether the leaf step `step` of `walked` is code.
fn code_at(walked: Walked, step: u32, world: &Elaborating<'_>) -> bool {
    let leaf = walked.steps.read(world)[..step as usize]
        .iter()
        .filter(|step| matches!(step, Step::Leaf { .. }))
        .count();
    walked.leaves.read(world)[leaf].1
}

/// That each argument of `call`, the call of `join` at a leaf of `scope`,
/// fits its binder's type, as the checker's rule of the call requires.
#[waits]
fn arguments_fit<'w, 'b>(
    at: At<'b>,
    (join, call, scope): (joins::RowJoin, Term, Scope),
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    let written = checker.growing();
    let luminus_terms::Form::Application { arguments, .. } = written.form(call) else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let arguments = Array::of(arguments.iter(), world);
    let depth = checker.scope_depth(scope);
    // The level each argument, a variable, stands at.
    let levels = Array::of(
        (0..arguments.len()).map(|index| match written.form(arguments.read(world)[index]) {
            luminus_terms::Form::Variable(variable) => depth - 1 - variable,
            _ => 0,
        }),
        world,
    );
    // A fact's argument is found where it stands, at its binder's type.
    let written_binders = arguments.len() - join.facts as usize;
    for index in indices(0..written_binders) {
        let argument = arguments.read(world)[index];
        let asked = at.standing(world, checker.asked_at(scope, argument));
        let found = checker.type_found(ask(checker.infer(asked)).await?);
        let binder = {
            let renaming: Vec<u32> = (0..join.level + index as u32)
                .map(|level| match level < join.level {
                    true => depth - 1 - level,
                    false => depth - 1 - levels.read(world)[(level - join.level) as usize],
                })
                .collect();
            written
                .unknown(depth, join.holes.read(world)[index], &renaming)
                .map_err(|_| at.fault(world, Wrong::Malformed))?
        };
        let binder = value_at(checker.asked_at(scope, binder), binder, checker).await?;
        let fits = (
            asked.context(),
            found,
            binder,
            luminus_checker::Comparison::Fits,
        );
        luminus_rules::require(checker.converts(asked, fits), ()).await;
    }
    Ok(())
}

/// The name `row` binds to `place`, the last it binds there.
fn named_at(row: Row, place: Place, world: &Elaborating<'_>) -> Option<Token> {
    row.names
        .read(world)
        .iter()
        .rev()
        .find(|&&(_, bound)| bound == place)
        .map(|&(name, _)| name)
}

/// The term of each step of `steps` but those `path` marks, written from
/// the leaves up, each leaf's body in `terms`: a step's branches come after
/// it.
fn written_up(
    at: At<'_>,
    (subject, motive, outer): (Term, Option<Hole>, u32),
    (steps, mut terms): (Array<Step>, Vec<Option<Term>>),
    path: Array<bool>,
    world: &Elaborating<'_>,
) -> Result<Vec<Option<Term>>, Refusal> {
    let written = world.world.growing();
    let malformed = || at.fault(world, Wrong::Malformed);
    let name = |token: Option<Token>| -> Option<Name> {
        token.map(|token| written.name(at.statement.token_text(token)))
    };
    for index in (0..steps.len()).rev() {
        if path.read(world).get(index) == Some(&true) {
            continue;
        }
        let (place, depth, branches, default) = match steps.read(world)[index] {
            Step::Leaf { .. } => continue,
            Step::Open {
                place,
                depth,
                names,
                step,
            } => {
                let value = place_written(at, (subject, place), depth, world)?;
                let body = terms[step as usize].ok_or_else(malformed)?;
                let count = names.len() as u32;
                let names: Vec<Option<Name>> =
                    names.read(world).iter().map(|&token| name(token)).collect();
                let open = luminus_terms::Bound::Open { value, count };
                terms[index] = Some(written.sequence(&[open], &names, body));
                continue;
            }
            Step::Split {
                place,
                depth,
                branches,
                default,
            } => (place, depth, branches, default),
        };
        let place_term = place_written(at, (subject, place), depth, world)?;
        // The motive, under the scrutinee's binder, names no variable the
        // splits around bound.
        let inside = depth + 1;
        let renaming: Vec<u32> = (0..outer).map(|level| inside - 1 - level).collect();
        let motive = motive.ok_or_else(malformed)?;
        let motive_term = written
            .unknown(inside, motive, &renaming)
            .map_err(|_| malformed())?;
        let motive_branch = written.branch(&[None], &[], motive_term);
        let mut written_branches: Vec<(u32, Branch)> = Vec::new();
        for taken in branches.read(world) {
            let names: Vec<Option<Name>> = taken
                .names
                .read(world)
                .iter()
                .map(|&token| name(token))
                .collect();
            let body = terms[taken.step as usize].ok_or_else(malformed)?;
            let hypotheses = taken.hypotheses.read(world);
            written_branches.push((taken.number, written.branch(&names, hypotheses, body)));
        }
        let default = match default {
            Some(step) => {
                Some(written.branch(&[], &[], terms[step as usize].ok_or_else(malformed)?))
            }
            None => None,
        };
        terms[index] =
            Some(written.match_(place_term, motive_branch, &written_branches, default, None));
    }
    Ok(terms)
}

/// `row` once it tests `pattern` on `place`: a name binds the place, `_`
/// tests nothing, `p as name` binds the place and tests `p`, and a
/// constructor is a test. An or-pattern is a row for each of its sides,
/// in order (`language/syntax.md`, Rows).
fn tested<'b>(
    at: At<'b>,
    row: Row,
    (place, pattern): (Place, Node),
    world: &Elaborating<'b>,
) -> Result<Array<Row>, Refusal> {
    let mut rows = Array::new();
    let mut work = vec![(row, pattern)];
    while let Some((mut row, mut pattern)) = work.pop() {
        loop {
            match at.statement.pattern(pattern) {
                Pattern::Name(name) => {
                    row.names = row.names.with((name, place), world);
                    rows = rows.with(row, world);
                    break;
                }
                Pattern::Hole => {
                    rows = rows.with(row, world);
                    break;
                }
                Pattern::As {
                    pattern: inner,
                    name,
                } => {
                    row.names = row.names.with((name, place), world);
                    pattern = inner;
                }
                Pattern::Constructor { .. }
                | Pattern::UnnamedConstructor { .. }
                | Pattern::Tuple { .. } => {
                    row.tests = row.tests.with((place, pattern), world);
                    rows = rows.with(row, world);
                    break;
                }
                Pattern::Alternatives(sides) => {
                    let sides: Vec<Node> = sides.collect();
                    // Its sides bind the same names (LUS2056).
                    let first = sides.first().map(|&side| bound_names(at.statement, side));
                    if sides
                        .iter()
                        .any(|&side| Some(bound_names(at.statement, side)) != first)
                    {
                        return Err(at.fault_at(world, pattern, Wrong::NamesDisagree));
                    }
                    work.extend(sides.into_iter().rev().map(|side| (row, side)));
                    break;
                }
                Pattern::Error => return Err(at.fault_at(world, pattern, Wrong::Malformed)),
            }
        }
    }
    Ok(rows)
}

/// The names a pattern binds, sorted, each once; of an or-pattern, its
/// first side's. O(its nodes).
fn bound_names<'s>(statement: luminus_syntax::Statement<'s>, pattern: Node) -> Vec<&'s str> {
    let mut names = Vec::new();
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        match statement.pattern(node) {
            Pattern::Name(name) => names.push(statement.token_text(name)),
            Pattern::As { pattern, name } => {
                names.push(statement.token_text(name));
                work.push(pattern);
            }
            Pattern::Alternatives(mut sides) => work.extend(sides.next()),
            Pattern::Constructor { fields, .. } => {
                work.extend(
                    fields
                        .into_iter()
                        .flatten()
                        .map(|entry| statement.entry(entry).value),
                );
            }
            Pattern::UnnamedConstructor { fields } | Pattern::Tuple { fields } => {
                work.extend(fields.map(|entry| statement.entry(entry).value));
            }
            Pattern::Hole | Pattern::Error => {}
        }
    }
    names.sort_unstable();
    names.dedup();
    names
}

/// The term of `place` at a scope as deep as `depth`: the subject's hole
/// mentioned where the `match` stands, or the field's variable.
fn place_written(
    at: At<'_>,
    (subject, place): (Term, Place),
    depth: u32,
    world: &Elaborating<'_>,
) -> Result<Term, Refusal> {
    let malformed = || at.fault(world, Wrong::Malformed);
    match place {
        Place::Subject if depth == world.locals(at.locals).len() as u32 => Ok(subject),
        Place::Subject => Err(malformed()),
        Place::Field(level) => world
            .world
            .growing()
            .variable(depth, depth - 1 - level)
            .map_err(|_| malformed()),
    }
}

/// What a split of a place writes: the branch of each constructor a row
/// names, in the order of the numbers; and the rows of the default
/// branch, where it stands.
#[derive(Clone, Copy)]
struct Split {
    constructors: Array<Entered>,
    default: Option<Array<Row>>,
}

/// The branch of a constructor: its number, whether code runs there, its
/// scope (its fields and hypotheses bound, with what its unification
/// solved in force), the type of each hypothesis, and the rows it holds.
#[derive(Clone, Copy)]
struct Entered {
    number: u32,
    fits: bool,
    scope: Scope,
    hypotheses: Array<Term>,
    rows: Array<Row>,
}

/// The split of `place`, whose term is `place_term`, among `rows`, at
/// `scope`. That the place has no constructors to look at is said at
/// `blamed`: the scrutinee, or the pattern that tests a field.
#[waits]
fn split<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (place, place_term, blamed): (Place, Term, Node),
    rows: Array<Row>,
    scope: Scope,
    world: &'w Elaborating<'b>,
) -> Result<Split, Refusal> {
    let checker = &world.world;
    let asked = checker.asked_at(scope, place_term);
    let type_ = checker.type_found(ask(checker.infer(asked)).await?);
    let former: Former = taken_former(asked, type_, checker)
        .await
        .map_err(|refused| checker.placed_at_node(refused, place_of(at.index, blamed)))?;
    if former.quotient {
        let wrong = Wrong::Unwritten("a `match` on a class of a quotient");
        return Err(at.fault(world, wrong));
    }
    // The constructor each row names at the place, by its number, with
    // where its test stands among the row's; and the pattern of the first
    // row that names each.
    let (named, numbers) = {
        let mut named = Array::new();
        let mut numbers: Vec<u32> = Vec::new();
        for row in rows.read(world) {
            let tests = row.tests.read(world);
            let Some(test) = tests.iter().position(|&(tested, _)| tested == place) else {
                named = named.with(None, world);
                continue;
            };
            let pattern = tests[test].1;
            let name = match at.statement.pattern(pattern) {
                Pattern::Constructor { name, .. } => Some(name),
                Pattern::UnnamedConstructor { .. } => None,
                // A tuple pattern on a value of a `type`.
                Pattern::Tuple { .. } => {
                    let wrong = Wrong::Mismatch {
                        found: None,
                        expected: type_,
                    };
                    return Err(at.fault_at(world, pattern, wrong));
                }
                _ => return Err(at.fault_at(world, pattern, Wrong::Malformed)),
            };
            let pattern_at = At {
                node: pattern,
                ..at
            };
            let (_, _, member) = constructor_in(pattern_at, (former.former, name), world)?;
            let number = checker
                .constructor_number(former.former, member)
                .ok_or_else(|| at.fault_at(world, pattern, Wrong::Malformed))?;
            named = named.with(Some((test as u32, number)), world);
            if !numbers.contains(&number) {
                numbers.push(number);
            }
        }
        numbers.sort_unstable();
        (named, Array::of(numbers, world))
    };
    let depth = checker.scope_depth(scope);
    let mut constructors = Array::new();
    for at_number in indices(0..numbers.len()) {
        let number = numbers.read(world)[at_number];
        let branching: Branching = branching(asked, (type_, number), checker).await?;
        // The pattern of the first row that names the constructor.
        let named_by = {
            let first = (0..rows.len()).find_map(|at_row| match named.read(world)[at_row] {
                Some((test, other)) if other == number => {
                    Some(rows.read(world)[at_row].tests.read(world)[test as usize].1)
                }
                _ => None,
            });
            first.ok_or_else(|| at.fault(world, Wrong::Malformed))?
        };
        let (inside, hypotheses) = stated(
            (at, acting),
            named_by,
            (
                checker.scope_under(scope, branching.context),
                branching.equations.len() as u32,
            ),
            world,
        )
        .await?;
        let mut specialized: Array<Row> = Array::new();
        for at_row in indices(0..rows.len()) {
            let row = rows.read(world)[at_row];
            let row: Result<Row, Array<Row>> = match named.read(world)[at_row] {
                None => Ok(row),
                Some((_, other)) if other != number => continue,
                Some((test, _)) => Err({
                    let pattern = row.tests.read(world)[test as usize].1;
                    let fields =
                        fields_placed((at, acting), (pattern, former), scope, world).await?;
                    entered_rows(at, (row, test), (fields, depth), world)?
                }),
            };
            let rows_here = match row {
                Ok(row) => Array::of([row], world),
                Err(rows) => rows,
            };
            let mut ended = false;
            for &row in rows_here.read(world) {
                specialized = specialized.with(row, world);
                // A row after one with no test left is never taken here.
                if row.tests.is_empty() {
                    ended = true;
                    break;
                }
            }
            if ended {
                break;
            }
        }
        let entered = Entered {
            number,
            fits: branching.fits,
            scope: inside,
            hypotheses,
            rows: specialized,
        };
        constructors = constructors.with(entered, world);
    }
    let others = {
        let mut others = Array::new();
        for (row, named) in rows.read(world).iter().zip(named.read(world)) {
            if named.is_none() {
                others = others.with(*row, world);
                if row.tests.is_empty() {
                    break;
                }
            }
        }
        others
    };
    let default =
        (!others.is_empty() && numbers.len() < former.constructors as usize).then_some(others);
    Ok(Split {
        constructors,
        default,
    })
}

/// The rows `row` is where the place of its test `test` is taken apart
/// into fields whose variables start at the level `depth`, its pattern
/// placing `fields` on them: the test is a test of each field placed, in
/// its place among the row's.
fn entered_rows(
    at: At<'_>,
    (row, test): (Row, u32),
    (fields, depth): (Array<Option<Node>>, u32),
    world: &Elaborating<'_>,
) -> Result<Array<Row>, Refusal> {
    let test = test as usize;
    let before = row.tests.read(world)[..test].iter().copied();
    let mut inner = Array::of(
        [Row {
            tests: Array::of(before, world),
            ..row
        }],
        world,
    );
    for (field, &sub) in fields.read(world).iter().enumerate() {
        let Some(sub) = sub else {
            continue;
        };
        let place = Place::Field(depth + field as u32);
        let mut sides = Array::new();
        for &side in inner.read(world) {
            let tested = tested(at, side, (place, sub), world)?;
            sides = sides.extended(tested.read(world).iter().copied(), world);
        }
        inner = sides;
    }
    let after = &row.tests.read(world)[test + 1..];
    Ok(Array::of(
        inner.read(world).iter().map(|&side| Row {
            tests: side.tests.extended(after.iter().copied(), world),
            ..side
        }),
        world,
    ))
}

/// Whether the first of `rows` tests a tuple pattern first: its place is
/// opened, not split.
fn a_tuple(at: At<'_>, rows: Array<Row>, world: &Elaborating<'_>) -> bool {
    let first = rows.read(world).first();
    let test = first.and_then(|row| row.tests.read(world).first().copied());
    test.is_some_and(|(_, pattern)| matches!(at.statement.pattern(pattern), Pattern::Tuple { .. }))
}

/// What opening a tuple writes: how many fields it binds, the scope under
/// them, and the rows there.
#[derive(Clone, Copy)]
struct Opened {
    count: u32,
    scope: Scope,
    rows: Array<Row>,
}

/// The opening of `place`, whose term is `place_term`, a value of a tuple
/// type, among `rows`, at `scope` (`language/syntax.md`, Tuple types): the
/// checker says the context of its fields (`opening`); each row that tests
/// the place tests the fields its tuple pattern places on them, and each
/// other stays. A place of a type of no tuple is a mismatch, said at the
/// tuple pattern of the first row, as a constructor pattern on a tuple is
/// at its pattern.
#[waits]
fn opened<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (place, place_term): (Place, Term),
    rows: Array<Row>,
    scope: Scope,
    world: &'w Elaborating<'b>,
) -> Result<Opened, Refusal> {
    let checker = &world.world;
    let asked = checker.asked_at(scope, place_term);
    let type_ = checker.type_found(ask(checker.infer(asked)).await?);
    let mismatch = move |node: Node| {
        let wrong = Wrong::Mismatch {
            found: None,
            expected: type_,
        };
        at.fault_at(world, node, wrong)
    };
    // The tuple pattern the first row tests (`a_tuple`).
    let first = rows.read(world).first();
    let blamed = (first.and_then(|row| row.tests.read(world).first()))
        .map(|&(_, pattern)| pattern)
        .ok_or_else(|| at.fault(world, Wrong::Malformed))?;
    let binders = match tuple_expected(asked, type_, checker).await? {
        // Its fields are named where the type is written.
        TupleExpected::Tuple(binders) => {
            crate::holes::binders_written(acting, (scope, type_), at.place(), world)
                .await?
                .unwrap_or(crate::holes::Binders::of(binders))
        }
        TupleExpected::Row => {
            let wrong = Wrong::Unwritten("a tuple pattern on a proof of an equality");
            return Err(at.fault_at(world, blamed, wrong));
        }
        TupleExpected::Neither => return Err(mismatch(blamed)),
    };
    let count = binders.each(world).count() as u32;
    let context = opening(asked, (type_, count), checker).await?;
    let inside = checker.scope_under(scope, context);
    let depth = checker.scope_depth(scope);
    let mut entered: Array<Row> = Array::new();
    for at_row in indices(0..rows.len()) {
        let row = rows.read(world)[at_row];
        let test = (row.tests.read(world).iter()).position(|&(tested, _)| tested == place);
        let rows_here = match test {
            None => Array::of([row], world),
            Some(test) => {
                let pattern = row.tests.read(world)[test].1;
                let Pattern::Tuple { fields } = at.statement.pattern(pattern) else {
                    return Err(mismatch(pattern));
                };
                let entries = Array::of(fields, world);
                let fields =
                    tuple_fields_placed((at, acting), (pattern, entries), (asked, binders), world)
                        .await?;
                entered_rows(at, (row, test as u32), (fields, depth), world)?
            }
        };
        let mut ended = false;
        for &row in rows_here.read(world) {
            entered = entered.with(row, world);
            // A row after one with no test left is never taken here.
            if row.tests.is_empty() {
                ended = true;
                break;
            }
        }
        if ended {
            break;
        }
    }
    Ok(Opened {
        count,
        scope: inside,
        rows: entered,
    })
}

/// The sub-pattern of each field of the tuple type whose binders are
/// `binders`, read where `asked` stands, that the tuple pattern `pattern`
/// with the entries `entries` places on it, read as a tuple's entries
/// (`entries.rs`); none for a field it leaves out. One entry that is a bare
/// name names a field, never a place: a tuple of named fields with none of
/// that name has no such field (LUS2011).
#[waits]
fn tuple_fields_placed<'w, 'b>(
    (at, _): (At<'b>, Acting),
    (pattern, entries): (Node, Array<Node>),
    (asked, binders): (luminus_checker::Asked, crate::holes::Binders),
    world: &'w Elaborating<'b>,
) -> Result<Array<Option<Node>>, Refusal> {
    let checker = &world.world;
    let statement = at.statement;
    let by_place = entries
        .read(world)
        .iter()
        .any(|&entry| statement.entry(entry).name.is_none());
    let callee = match by_place && !builds_erased(asked, binders.of, checker).await? {
        true => Callee::Counted,
        false => Callee::Erased,
    };
    let signs: Vec<Sign<'_>> = binders
        .each(world)
        .map(|(binder, name)| Sign {
            name,
            implicit: binder.default != Default::Written,
        })
        .collect();
    if let [entry] = entries.read(world) {
        let written = statement.entry(*entry);
        if let (None, Pattern::Name(name)) = (written.name, statement.pattern(written.value)) {
            let text = statement.token_text(name);
            let named = signs.iter().any(|sign| sign.name.is_some());
            if named && !signs.iter().any(|sign| sign.name == Some(text)) {
                return Err(at.fault_at_token(world, name, Wrong::NoSuchField));
            }
        }
    }
    let pattern_at = At {
        node: pattern,
        ..at
    };
    let filled = placed(
        pattern_at,
        entries.read(world),
        &signs,
        (callee, One::Field),
    )
    .map_err(|(wrong, place)| {
        let wrong = Wrong::Entries(wrong);
        match place {
            EntryPlace::Node(node) => at.fault_at(world, node, wrong),
            EntryPlace::Name(name) => at.fault_at_token(world, name, wrong),
        }
    })?;
    Ok(Array::of(filled, world))
}

/// The hypotheses of the branch the pattern `pattern` names, `count` of
/// them, the first at `scope`: each the `Equal` of its role with every
/// binder left out (`entries.rs`, `applied`), which the checker's rule
/// requires to be an equation its unification left, so unification
/// decides each part. The scope with them bound, and the type of each.
#[waits]
fn stated<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    pattern: Node,
    (scope, count): (Scope, u32),
    world: &'w Elaborating<'b>,
) -> Result<(Scope, Array<Term>), Refusal> {
    let checker = &world.world;
    let outer = world.locals(at.locals).len() as u32;
    let mut scope = scope;
    let mut hypotheses = Array::new();
    for _ in indices(0..count) {
        let locals = {
            let unnamed = vec![None; (checker.scope_depth(scope) - outer) as usize];
            world.locals_with(at.locals, &unnamed)
        };
        let stated_at = At {
            node: pattern,
            scope,
            locals,
            ..at
        };
        let equal = role_written(stated_at, Role::Equal, world).ok_or_else(|| {
            at.fault_at(
                world,
                pattern,
                Wrong::Unwritten("a hypothesis where no Equal is played"),
            )
        })?;
        let called = called((stated_at, acting), equal, world).await?;
        let type_ = applied(
            (stated_at, acting),
            (called, Array::new(), 0),
            (Callee::Erased, One::ByPlace, Leaving::Found),
            world,
        )
        .await?;
        let value = value_at(checker.asked_at(scope, type_), type_, checker).await?;
        hypotheses = hypotheses.with(type_, world);
        scope = checker.scope_bound(scope, value, None);
    }
    Ok((scope, hypotheses))
}

/// The sub-pattern of each field of its constructor, of `former`, that
/// `pattern` places on it, read as the entries of a call to the
/// constructor; none for a field it leaves out.
#[waits]
fn fields_placed<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (pattern, former): (Node, Former),
    scope: Scope,
    world: &'w Elaborating<'b>,
) -> Result<Array<Option<Node>>, Refusal> {
    let (name, entries) = match at.statement.pattern(pattern) {
        Pattern::Constructor { name, fields } => {
            (Some(name), Array::of(fields.into_iter().flatten(), world))
        }
        Pattern::UnnamedConstructor { fields } => (None, Array::of(fields, world)),
        _ => return Err(at.fault_at(world, pattern, Wrong::Malformed)),
    };
    let pattern_at = At {
        node: pattern,
        scope,
        ..at
    };
    let (mention, parameters, _) = constructor_in(pattern_at, (former.former, name), world)?;
    let called = called((pattern_at, acting), mention, world).await?;
    let callee = built(pattern_at, (called, entries), world).await?;
    let Some(type_) = called.type_ else {
        let wrong = Wrong::Entries(EntriesWrong::NotAFunction);
        return match entries.is_empty() {
            true => Ok(Array::new()),
            false => Err(at.fault_at(world, pattern, wrong)),
        };
    };
    let checker = &world.world;
    let signs: Vec<Sign<'_>> = type_
        .binders()
        .each(checker)
        .skip(parameters as usize)
        .map(|(binder, name)| Sign {
            name,
            implicit: binder.default != Default::Written,
        })
        .collect();
    let filled = placed(
        pattern_at,
        entries.read(world),
        &signs,
        (callee, One::Field),
    )
    .map_err(|(wrong, place)| {
        let wrong = Wrong::Entries(wrong);
        match place {
            EntryPlace::Node(node) => at.fault_at(world, node, wrong),
            EntryPlace::Name(name) => at.fault_at_token(world, name, wrong),
        }
    })?;
    Ok(Array::of(filled, world))
}

/// What a statement that binds by a pattern writes in front of the rest of
/// its block: the statements, the names they bind, in order, and the scope
/// after them.
#[derive(Clone, Copy)]
pub(crate) struct TakenApart {
    pub statements: Array<Sequenced>,
    pub names: Array<Option<Token>>,
    pub scope: Scope,
}

/// A binding by a pattern, `pattern = e; rest` or `pattern = e else {
/// branch* }; rest` (`language/syntax.md`, Patterns in a binding), the
/// statement `item` of the block of `at`, at `scope` with the names
/// `locals`. The binding is
/// a row whose body is the rest of the block, before the branches after
/// `else`, and the tree is walked along its path: each split there is a
/// statement that takes the place apart (`Take`), whose constructor is the
/// binding's, the rest of the block its branch, and the trees of the
/// branches after `else` its other branches. The type of the rest is a hole
/// of the sort written at the statement, which the block's decides.
#[waits]
pub(crate) fn bound<'w, 'b>(
    (block, acting): (At<'b>, Acting),
    item: Node,
    (scope, locals): (Scope, Locals),
    world: &'w Elaborating<'b>,
) -> Result<TakenApart, Refusal> {
    let (
        true,
        StatementForm::Binding {
            pattern,
            value,
            exits,
        },
    ) = (
        by_pattern(block.statement, item),
        block.statement.statement(item),
    )
    else {
        return Err(block.fault_at(world, item, Wrong::Malformed));
    };
    // The type hole of the block, which the type expected tells before
    // its statements are read, is the type of a join point bound in front.
    let at = At {
        node: item,
        scope,
        locals,
        ..block
    };
    // The binding's row first, whose body is the rest of the block, then
    // the branches after `else`.
    let rows = {
        let mut rows = Array::of([(pattern, item)], world);
        for branch in exits.into_iter().flatten() {
            let Some(branch) = block.statement.branch(branch) else {
                return Err(at.fault(world, Wrong::Malformed));
            };
            rows = rows.with((branch.pattern, branch.body), world);
        }
        rows
    };
    let (_, subject) = part(
        (at, acting),
        (value, Reading::Subject),
        (scope, locals, TypeOfHole::Made),
        world,
    )
    .await?;
    // The type of the rest of the block, a type no statement writes that
    // stands within the block: the type asked of the block where one is.
    let of = world
        .stands
        .intern(crate::holes::entry(block.hole, world).await.stands);
    let rest = made(
        acting,
        Stands::Unwritten {
            of,
            place: at.place(),
            told: false,
        },
        (scope, TypeOfHole::None),
        world,
    )
    .await?;
    let mut walked: Array<Row> = Array::new();
    for branch in 0..rows.len() {
        let (pattern, _) = rows.read(world)[branch];
        let row = Row {
            tests: Array::new(),
            names: Array::new(),
            branch: branch as u32,
        };
        let tested = tested(at, row, (Place::Subject, pattern), world)?;
        walked = walked.extended(tested.read(world).iter().copied(), world);
    }
    let subject = (subject, value);
    along((at, acting), (subject, rest), (rows, walked), scope, world).await
}

/// Whether the statement `item` binds by a pattern that takes a value
/// apart: one that is no name and no `_`, or one with `else`.
pub(crate) fn by_pattern(statement: luminus_syntax::Statement<'_>, item: Node) -> bool {
    match statement.statement(item) {
        StatementForm::Binding { pattern, exits, .. } => {
            exits.is_some()
                || !matches!(statement.pattern(pattern), Pattern::Name(_) | Pattern::Hole)
        }
        _ => false,
    }
}

/// A lambda's parameter that is a pattern, the binder at `level`: a
/// binding by the pattern at the head of the body (`language/syntax.md`,
/// Lambdas), at `scope`, the scope of the body, where `at` stands; `rest`
/// the hole of the type of the body there.
#[waits]
pub(crate) fn parameter_taken<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (level, pattern): (u32, Node),
    (scope, rest): (Scope, Hole),
    world: &'w Elaborating<'b>,
) -> Result<TakenApart, Refusal> {
    let rows = Array::of([(pattern, at.node)], world);
    let row = Row {
        tests: Array::new(),
        names: Array::new(),
        branch: 0,
    };
    let walked = tested(at, row, (Place::Field(level), pattern), world)?;
    let depth = world.world.scope_depth(scope);
    let variable = world
        .world
        .growing()
        .variable(depth, depth - 1 - level)
        .map_err(|_| at.fault(world, Wrong::Malformed))?;
    along(
        (at, acting),
        ((variable, pattern), rest),
        (rows, walked),
        scope,
        world,
    )
    .await
}

/// The statements a binding by a pattern writes along its path, its row the
/// first of `walked`, the rows of `rows` tested, from `scope`: its whole
/// tree is walked, then each step on the path to its row's leaf is a
/// statement that takes the place apart, the trees of the other rows its
/// other branches, or that opens a tuple; the subject the value taken
/// apart where it stands, with its node, and `rest` the hole of the type
/// of the rest. A body of a branch after `else` taken at two leaves that
/// are code is a join point bound in front of those statements, which
/// each such leaf calls, of the type of `at`'s hole, or `rest` where it
/// has none.
#[waits]
fn along<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    ((subject, value), rest): ((Term, Node), Hole),
    (rows, walked): (Array<(Node, Node)>, Array<Row>),
    scope: Scope,
    world: &'w Elaborating<'b>,
) -> Result<TakenApart, Refusal> {
    // The sides of an or-pattern of the binding meet at the rest of the
    // block, a label (`language/values.md`, `loop`, The translation).
    if walked
        .read(world)
        .iter()
        .filter(|row| row.branch == 0)
        .count()
        > 1
    {
        return Err(at.fault(world, Wrong::Unwritten("an or-pattern in a binding")));
    }
    let outer = world.locals(at.locals).len() as u32;
    let root = Pending {
        rows: walked,
        scope,
        depth: world.world.scope_depth(scope),
        code: true,
    };
    let tree = walk((at, acting), (subject, value), root, world).await?;
    let shared = shared_bodies(at, (tree, rows), world)?;
    if !shared.is_empty() && at.reading.ends().is_some() {
        let wrong = Wrong::Unwritten("a row reached on two paths at an end of a loop");
        return Err(at.fault(world, wrong));
    }
    if shared.is_empty() {
        let tree = (subject, rest, outer, tree);
        return taken_along((at, acting), tree, rows, Array::new(), world).await;
    }
    let shared_at = (shared, rest);
    let tree_at = (rows, walked);
    let joined = walked_joined((at, acting), (subject, value), tree_at, shared_at, world).await?;
    let tree = (joined.subject, rest, outer, joined.walked);
    let taken = taken_along((joined.at, acting), tree, rows, joined.joins, world).await?;
    let joins = joined.statements.read(world).iter();
    let statements = Array::of(
        joins.map(|&(type_, value)| Sequenced::Join { type_, value }),
        world,
    );
    let names = Array::of(std::iter::repeat_n(None, statements.len()), world);
    Ok(TakenApart {
        statements: statements.extended(taken.statements.read(world).iter().copied(), world),
        names: names.extended(taken.names.read(world).iter().copied(), world),
        scope: taken.scope,
    })
}

/// The statements on the path of the tree `walked` to the leaf of the
/// binding's row, its subject `subject` and `rest` the hole of the type of
/// the rest, of a scope of `outer` variables: at each split a statement
/// that takes the place apart, of the constructor the path goes on by, the
/// other steps the terms of its other branches; at each opening, the
/// statement that opens the tuple. Each other leaf is the body of its
/// branch of `rows`, or the call of its join point of `joins`.
#[waits]
fn taken_along<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    (subject, rest, outer, walked): (Term, Hole, u32, Walked),
    rows: Array<(Node, Node)>,
    joins: Array<joins::RowJoin>,
    world: &'w Elaborating<'b>,
) -> Result<TakenApart, Refusal> {
    let checker = &world.world;
    let malformed = move || at.fault(world, Wrong::Malformed);
    let steps = walked.steps;
    let path = Array::of(on_path(steps, world).ok_or_else(malformed)?, world);
    let tree = (subject, Some(rest), outer, walked);
    let terms = written_steps((at, acting), tree, (rows, joins), path, world).await?;
    let written = checker.growing();
    let name = |token: Option<Token>| -> Option<Name> {
        token.map(|token| written.name(at.statement.token_text(token)))
    };
    let mut statements: Array<Sequenced> = Array::new();
    let mut names: Array<Option<Token>> = Array::new();
    let mut index = 0;
    let scope = loop {
        match steps.read(world)[index] {
            Step::Leaf {
                names: bound,
                scope,
                ..
            } => {
                if bound
                    .read(world)
                    .iter()
                    .any(|&(_, place)| place == Place::Subject)
                {
                    let wrong = Wrong::Unwritten("a name of the value a binding takes apart");
                    return Err(at.fault(world, wrong));
                }
                break scope;
            }
            Step::Open {
                place,
                depth,
                names: fields,
                step,
            } => {
                let value = place_written(at, (subject, place), depth, world)?;
                let count = fields.len() as u32;
                statements = statements.with(Sequenced::Open { value, count }, world);
                names = names.extended(fields.read(world).iter().copied(), world);
                index = step as usize;
            }
            Step::Split {
                place,
                depth,
                branches,
                default,
            } => {
                let value = place_written(at, (subject, place), depth, world)?;
                let on = |step: u32| path.read(world)[step as usize];
                let own = (branches.read(world).iter())
                    .find(|taken| on(taken.step))
                    .copied()
                    .ok_or_else(malformed)?;
                let mut others: Array<(u32, Branch)> = Array::new();
                for taken in branches.read(world).iter().filter(|taken| !on(taken.step)) {
                    let fields: Vec<Option<Name>> = taken
                        .names
                        .read(world)
                        .iter()
                        .map(|&token| name(token))
                        .collect();
                    let body = terms[taken.step as usize].ok_or_else(malformed)?;
                    let hypotheses = taken.hypotheses.read(world);
                    let branch = written.branch(&fields, hypotheses, body);
                    others = others.with((taken.number, branch), world);
                }
                let default = match default {
                    Some(step) => {
                        let body = terms[step as usize].ok_or_else(malformed)?;
                        Some(written.branch(&[], &[], body))
                    }
                    None => None,
                };
                let type_ = {
                    let renaming: Vec<u32> = (0..outer).map(|level| depth - 1 - level).collect();
                    written
                        .unknown(depth, rest, &renaming)
                        .map_err(|_| malformed())?
                };
                let taking = Taking {
                    value,
                    type_,
                    constructor: own.number,
                    count: own.names.len() as u32,
                    hypotheses: own.hypotheses,
                    others,
                    default,
                };
                statements = statements.with(Sequenced::Take(taking), world);
                names = names.extended(own.names.read(world).iter().copied(), world);
                index = own.step as usize;
            }
        }
    };
    if statements.is_empty() {
        let wrong = Wrong::Unwritten("a binding by a pattern that tests nothing");
        return Err(at.fault(world, wrong));
    }
    Ok(TakenApart {
        statements,
        names,
        scope,
    })
}

/// Which steps of `steps` are on the path from the root to the leaf of the
/// first row, the binding's: none where no leaf takes it. O(the steps).
fn on_path(steps: Array<Step>, world: &Elaborating<'_>) -> Option<Vec<bool>> {
    let steps = steps.read(world);
    // The step each step is a branch of.
    let mut parent: Vec<Option<usize>> = vec![None; steps.len()];
    let mut leaf = None;
    for (index, step) in steps.iter().enumerate() {
        match *step {
            Step::Leaf { branch: 0, .. } if leaf.is_none() => leaf = Some(index),
            Step::Leaf { .. } => {}
            Step::Open { step, .. } => parent[step as usize] = Some(index),
            Step::Split {
                branches, default, ..
            } => {
                for taken in branches.read(world) {
                    parent[taken.step as usize] = Some(index);
                }
                if let Some(step) = default {
                    parent[step as usize] = Some(index);
                }
            }
        }
    }
    let mut path = vec![false; steps.len()];
    let mut at = leaf;
    while let Some(index) = at {
        path[index] = true;
        at = parent[index];
    }
    leaf.is_some().then_some(path)
}
