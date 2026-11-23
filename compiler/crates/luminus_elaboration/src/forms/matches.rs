//! The decision tree of patterns (`language/syntax.md`, `match`: Rows, The
//! motive; Patterns in a binding; Lambdas): a `match`, a binding by a
//! pattern with or without `else`, and a lambda's parameter that is a
//! pattern, each written once here.
//!
//! - **The subject** is a hole for the scrutinee's node, read with no type
//!   expected; its type is the checker's `Infer` of it, where nothing
//!   runs.
//! - **The motive** is a hole made outside the `match`, of the sort
//!   written at the `match`, mentioned under the scrutinee's binder and
//!   not naming it: the type expected decides it, where the checker's
//!   rule requires it to fit before any branch is checked
//!   (`luminus_checker`, `check_match`), and a branch's type where none is
//!   expected. A branch is checked where its refinement is in force, so
//!   the type expected reads the scrutinee as the branch's constructor
//!   without the motive naming it.
//! - **The rows** are the branches, tried in order. A row is the
//!   patterns it still has to test, each a constructor's, on a place,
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
//! branches after `else`, and the tree is walked along its path
//! (`along`): each split there is a statement of the block that takes the
//! place apart (`Take`), of the binding's constructor, the rest of the
//! block its branch and the trees of the other rows its other branches;
//! the type of the rest is a hole of the sort written at the statement.
//! **A lambda's parameter that is a pattern** is a binder with no name,
//! taken apart the same way at the head of the body
//! (`parameter_taken`), from the binder's variable.
//!
//! The tree is walked whole before a term is written, as one decision:
//! the walk asks what the checker says of each split, and counts the
//! leaves that are code each row's body is taken at. A body taken at two
//! is one body called at each, a join point (the fourth mechanism of
//! `scratchpad/kernel-on-machine/design.md`, step 8.4), counted apart.
//! Then each leaf's body hole is made, in the order of the walk, and the
//! terms are written from the leaves up.
//!
//! Time: each split reads every row once, O(rows × their tests), and a
//! row is copied into the branch of each constructor it does not rule
//! out, so rows of wildcards over `n` places may cost exponentially in
//! `n`, as any decision tree does (Maranget 2008, section 9); beside, for
//! each split, the checker's question of its place and one unification
//! for each constructor with rows. Space: the steps of the tree.

use luminus_checker::{
    Branching, EntriesWrong, Former, Scope, Wrong, branching, taken_former, value_at,
};
use luminus_elaborator::Role;
use luminus_rules::{Acting, Array, Cell, Feature, Refusal, Rules, Within, ask, indices, waits};
use luminus_syntax::{Expression, Node, Pattern, StatementForm, Token};
use luminus_terms::{Branch, Default, Name, Term};

use crate::Elaborating;
use crate::forms::calls::constructor_in;
use crate::forms::entries::{
    Callee, One, Place as EntryPlace, Sign, applied, built, called, placed,
};
use crate::forms::functions::{Sequenced, Taking};
use crate::forms::roles::role_written;
use crate::forms::{At, at, node_kinds, part, written};
use crate::holes::{Elaborate, Locals, Reading, Stands, TypeOfHole, made, place_of};

pub struct Matches;
impl Feature for Matches {}

node_kinds!(Matches: MatchForm);

pub(crate) fn listed<'w, 'b: 'w, R: Rules<'w, Elaborating<'b>>>(
    feature: Within<'w, Elaborating<'b>, Matches, R>,
) -> Within<'w, Elaborating<'b>, Matches, impl Rules<'w, Elaborating<'b>>> {
    feature.perform_for::<MatchForm, _, _, _>(match_form)
}

#[waits]
pub(crate) fn match_form<'w, 'b>(
    action: Elaborate,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let at = at(action, world).await?;
    let Expression::Match {
        scrutinee,
        branches,
    } = at.statement.expression(at.node)
    else {
        return Err(at.fault(world, Wrong::Malformed));
    };
    let rows = {
        let mut rows = Array::new();
        for branch in branches {
            let Some(branch) = at.statement.branch(branch) else {
                return Err(at.fault(world, Wrong::Malformed));
            };
            rows = rows.with((branch.pattern, branch.body), world);
        }
        rows
    };
    // The subject is read with no type expected: its type is found from
    // it.
    let (_, subject) = part(
        (at, acting),
        (scrutinee, Reading::Subject),
        (at.scope, at.locals, TypeOfHole::Made),
        world,
    )
    .await?;
    let of = world.stands.intern(Stands::Node {
        statement: at.index,
        node: at.node,
        reading: at.reading,
        locals: at.locals,
    });
    let motive = made(
        acting,
        Stands::Unwritten {
            of,
            place: at.place(),
        },
        (at.scope, TypeOfHole::None),
        world,
    )
    .await?;
    let subject = (subject, scrutinee);
    let term = tree((at, acting), (subject, motive), rows, world).await?;
    written(at, term, acting, world).await
}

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
/// `match` stands, with the node it stands for, and the motive a hole of
/// its scope.
#[waits]
fn tree<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    ((subject, scrutinee), motive): ((Term, Node), Cell),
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
        first = first.with(tested(at, row, (Place::Subject, pattern), world)?, world);
    }
    let root = Pending {
        rows: first,
        scope: at.scope,
        depth: outer,
        code: true,
    };
    let (term, leaves) = tree_from(
        (at, acting),
        ((subject, scrutinee), motive),
        rows,
        root,
        world,
    )
    .await?;
    if shared(leaves, rows.len(), world) {
        return Err(at.fault(world, Wrong::Unwritten("a row reached on two paths")));
    }
    Ok(term)
}

/// Whether a body, of one of `count` branches, is taken at two leaves of
/// `leaves` that are code: a join point.
fn shared(leaves: Array<(u32, bool)>, count: usize, world: &Elaborating<'_>) -> bool {
    let mut taken = vec![0u32; count];
    for &(branch, code) in leaves.read(world) {
        taken[branch as usize] += u32::from(code);
    }
    taken.iter().any(|&count| count > 1)
}

/// The term the tree of `rows` writes from the step `root`, and the leaves
/// it reaches, each with whether code runs there: the subject a hole
/// mentioned where `at` stands, and the motive a hole of its scope.
#[waits]
fn tree_from<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    ((subject, scrutinee), motive): ((Term, Node), Cell),
    rows: Array<(Node, Node)>,
    root: Pending,
    world: &'w Elaborating<'b>,
) -> Result<(Term, Array<(u32, bool)>), Refusal> {
    let outer = world.locals(at.locals).len() as u32;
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
    // A body two leaves that are code take is a join point.
    if shared(leaves, rows.len(), world) {
        return Err(at.fault(world, Wrong::Unwritten("a row reached on two paths")));
    }
    // The body of each leaf, in the order of the branches.
    let ordered = {
        let mut ordered: Vec<(u32, u32)> = (0..steps.len() as u32)
            .filter_map(|step| match steps.read(world)[step as usize] {
                Step::Leaf { branch, .. } => Some((branch, step)),
                Step::Split { .. } => None,
            })
            .collect();
        ordered.sort_unstable();
        Array::of(ordered, world)
    };
    let mut bodies: Array<(u32, Term)> = Array::new();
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
        let (_, term) = part(
            (at, acting),
            (body, Reading::Value),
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
    Ok((
        written_up(at, (subject, motive), (steps, terms), world)?,
        leaves,
    ))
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

/// The term of the root of `steps`, written from the leaves up, each
/// leaf's body in `terms`: a step's branches come after it.
fn written_up(
    at: At<'_>,
    (subject, motive): (Term, Cell),
    (steps, mut terms): (Array<Step>, Vec<Option<Term>>),
    world: &Elaborating<'_>,
) -> Result<Term, Refusal> {
    let outer = world.locals(at.locals).len() as u32;
    let written = world.world.growing();
    let malformed = || at.fault(world, Wrong::Malformed);
    let name = |token: Option<Token>| -> Option<Name> {
        token.map(|token| written.name(at.statement.token_text(token)))
    };
    for index in (0..steps.len()).rev() {
        let Step::Split {
            place,
            depth,
            branches,
            default,
        } = steps.read(world)[index]
        else {
            continue;
        };
        let place_term = place_written(at, (subject, place), depth, world)?;
        // The motive, under the scrutinee's binder, names no variable the
        // splits around bound.
        let inside = depth + 1;
        let renaming: Vec<u32> = (0..outer).map(|level| inside - 1 - level).collect();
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
    terms.first().copied().flatten().ok_or_else(malformed)
}

/// `row` once it tests `pattern` on `place`: a name binds the place, `_`
/// tests nothing, `p as name` binds the place and tests `p`, and a
/// constructor is a test.
fn tested<'b>(
    at: At<'b>,
    mut row: Row,
    (place, pattern): (Place, Node),
    world: &Elaborating<'b>,
) -> Result<Row, Refusal> {
    let mut pattern = pattern;
    loop {
        match at.statement.pattern(pattern) {
            Pattern::Name(name) => {
                row.names = row.names.with((name, place), world);
                return Ok(row);
            }
            Pattern::Hole => return Ok(row),
            Pattern::As {
                pattern: inner,
                name,
            } => {
                row.names = row.names.with((name, place), world);
                pattern = inner;
            }
            Pattern::Constructor { .. } => {
                row.tests = row.tests.with((place, pattern), world);
                return Ok(row);
            }
            Pattern::UnnamedConstructor { .. } => {
                row.tests = row.tests.with((place, pattern), world);
                return Ok(row);
            }
            Pattern::Tuple { .. } => {
                return Err(at.fault_at(world, pattern, Wrong::Unwritten("a tuple pattern")));
            }
            Pattern::Alternatives(_) => {
                return Err(at.fault_at(world, pattern, Wrong::Unwritten("an or-pattern")));
            }
            Pattern::Error => return Err(at.fault_at(world, pattern, Wrong::Malformed)),
        }
    }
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
                branching.hypotheses,
            ),
            world,
        )
        .await?;
        let mut specialized: Array<Row> = Array::new();
        for at_row in indices(0..rows.len()) {
            let row = rows.read(world)[at_row];
            let row = match named.read(world)[at_row] {
                None => row,
                Some((_, other)) if other != number => continue,
                Some((test, _)) => {
                    let test = test as usize;
                    let pattern = row.tests.read(world)[test].1;
                    let fields = fields_placed(at, (pattern, former), scope, world).await?;
                    let before = row.tests.read(world)[..test].iter().copied();
                    let mut inner = Row {
                        tests: Array::of(before, world),
                        ..row
                    };
                    for (field, &sub) in fields.read(world).iter().enumerate() {
                        let Some(sub) = sub else {
                            continue;
                        };
                        let place = Place::Field(depth + field as u32);
                        inner = tested(at, inner, (place, sub), world)?;
                    }
                    let after = row.tests.read(world)[test + 1..].iter().copied();
                    inner.tests = inner.tests.extended(after, world);
                    inner
                }
            };
            specialized = specialized.with(row, world);
            // A row after one with no test left is never taken here.
            if row.tests.is_empty() {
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
        let called = called(stated_at, equal, world).await?;
        let type_ = applied(
            (stated_at, acting),
            (called, Array::new(), 0),
            (Callee::Erased, One::ByPlace),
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
    at: At<'b>,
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
    let called = called(pattern_at, mention, world).await?;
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
    let at = At {
        node: item,
        scope,
        locals,
        type_: None,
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
    let of = world.stands.intern(Stands::Node {
        statement: block.index,
        node: block.node,
        reading: block.reading,
        locals: block.locals,
    });
    let rest = made(
        acting,
        Stands::Unwritten {
            of,
            place: at.place(),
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
        walked = walked.with(tested(at, row, (Place::Subject, pattern), world)?, world);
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
    (scope, rest): (Scope, Cell),
    world: &'w Elaborating<'b>,
) -> Result<TakenApart, Refusal> {
    let rows = Array::of([(pattern, at.node)], world);
    let row = Row {
        tests: Array::new(),
        names: Array::new(),
        branch: 0,
    };
    let walked = Array::of(
        [tested(at, row, (Place::Field(level), pattern), world)?],
        world,
    );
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
/// first of `walked`, the rows of `rows` tested, from `scope`: at each
/// split a statement that takes the place apart, the trees of the other
/// rows its other branches; the subject the value taken apart where it
/// stands, with its node, and `rest` the hole of the type of the rest.
#[waits]
fn along<'w, 'b>(
    (at, acting): (At<'b>, Acting),
    ((subject, value), rest): ((Term, Node), Cell),
    (rows, walked): (Array<(Node, Node)>, Array<Row>),
    scope: Scope,
    world: &'w Elaborating<'b>,
) -> Result<TakenApart, Refusal> {
    let checker = &world.world;
    let mut walked = walked;
    let mut statements: Array<Sequenced> = Array::new();
    let mut names: Array<Option<Token>> = Array::new();
    let mut leaves: Array<(u32, bool)> = Array::new();
    let mut inside = scope;
    loop {
        let binding = walked.read(world)[0];
        let Some(&(place, tested_at)) = binding.tests.read(world).first() else {
            break;
        };
        let depth = checker.scope_depth(inside);
        let taken = place_written(at, (subject, place), depth, world)?;
        let split = split(
            (at, acting),
            (place, taken, tested_at),
            walked,
            inside,
            world,
        )
        .await?;
        let mut own: Option<Entered> = None;
        let mut others: Array<(u32, Branch)> = Array::new();
        for index in indices(0..split.constructors.len()) {
            let entered = split.constructors.read(world)[index];
            if entered.rows.read(world).first().map(|row| row.branch) == Some(0) {
                own = Some(entered);
                continue;
            }
            let root = Pending {
                rows: entered.rows,
                scope: entered.scope,
                depth: checker.scope_depth(entered.scope),
                code: entered.fits,
            };
            let (term, reached) =
                tree_from((at, acting), ((subject, value), rest), rows, root, world).await?;
            leaves = leaves.extended(reached.read(world).iter().copied(), world);
            let names = branch_names(at, (entered, depth), world);
            let hypotheses = entered.hypotheses.read(world);
            let branch = checker.growing().branch(&names, hypotheses, term);
            others = others.with((entered.number, branch), world);
        }
        let default = match split.default {
            Some(others) => {
                let root = Pending {
                    rows: others,
                    scope: inside,
                    depth,
                    code: true,
                };
                let (term, reached) =
                    tree_from((at, acting), ((subject, value), rest), rows, root, world).await?;
                leaves = leaves.extended(reached.read(world).iter().copied(), world);
                Some(checker.growing().branch(&[], &[], term))
            }
            None => None,
        };
        let Some(own) = own else {
            return Err(at.fault_at(world, tested_at, Wrong::Malformed));
        };
        let bound = checker.scope_depth(own.scope) - depth;
        let first = own.rows.read(world)[0];
        names = names.extended(
            (0..bound).map(|field| named_at(first, Place::Field(depth + field), world)),
            world,
        );
        let type_ = {
            let outer = world.locals(at.locals).len() as u32;
            let renaming: Vec<u32> = (0..outer).map(|level| depth - 1 - level).collect();
            checker
                .growing()
                .unknown(depth, rest, &renaming)
                .map_err(|_| at.fault(world, Wrong::Malformed))?
        };
        let taking = Taking {
            value: taken,
            type_,
            constructor: own.number,
            count: bound,
            hypotheses: own.hypotheses,
            others,
            default,
        };
        statements = statements.with(Sequenced::Take(taking), world);
        inside = own.scope;
        walked = own.rows;
    }
    let binding = walked.read(world)[0];
    if binding
        .names
        .read(world)
        .iter()
        .any(|&(_, place)| place == Place::Subject)
    {
        let wrong = Wrong::Unwritten("a name of the value a binding takes apart");
        return Err(at.fault(world, wrong));
    }
    if statements.is_empty() {
        let wrong = Wrong::Unwritten("a binding by a pattern that tests nothing");
        return Err(at.fault(world, wrong));
    }
    if shared(leaves, rows.len(), world) {
        return Err(at.fault(world, Wrong::Unwritten("a row reached on two paths")));
    }
    Ok(TakenApart {
        statements,
        names,
        scope: inside,
    })
}

/// The names of the fields and hypotheses a branch binds, from `depth`
/// on, as the first of its rows binds them.
fn branch_names(
    at: At<'_>,
    (entered, depth): (Entered, u32),
    world: &Elaborating<'_>,
) -> Vec<Option<Name>> {
    let written = world.world.growing();
    let bound = world.world.scope_depth(entered.scope) - depth;
    let first = entered.rows.read(world).first().copied();
    (0..bound)
        .map(|field| {
            first
                .and_then(|row| named_at(row, Place::Field(depth + field), world))
                .map(|token| written.name(at.statement.token_text(token)))
        })
        .collect()
}
