//! The rows of a `match`, and of a binding by a pattern, written as the
//! one level of constructors the core sees (`language/syntax.md`, Rows,
//! Patterns in a binding).
//!
//! A row is the patterns it still has to test, each on a place, the names
//! it has bound, and its body. A place is a value a pattern may look at:
//! the scrutinee, or a field a split has bound. The rows are tried in
//! order, and the tree tests, at each step, the first place in reading
//! order where the first row has a constructor:
//!
//! - where the first row has no test left, it is the row taken: its
//!   names are bound and its body is the value;
//! - where the place is of a record, a tuple type or a `type` of one
//!   constructor with no index, the place is opened by its fields, and
//!   each row that tests it tests its fields instead; with no row, a
//!   `type` of one constructor is taken apart as below, so the rules
//!   say whether its constructor needs a branch;
//! - otherwise the place is taken apart by a `match` of the core: the
//!   branch of a constructor holds the rows that name it, each testing
//!   its fields, with the rows that test nothing there; and the default
//!   branch holds the rows that test nothing there alone.
//!
//! This is the compilation to decision trees with the default matrix
//! (Maranget, "Compiling pattern matching to good decision trees", 2008,
//! section 3), with the column chosen by the first row (its heuristic
//! `f`; Lean's `Meta/Match`, row-major; Cockx and Abel, "Checking
//! dependent (co)pattern matching", 2018, section 5.2). A constructor no
//! row names is never looked at: it goes to the default branch, so a
//! `match` of a few rows over a type of thousands of constructors costs
//! its rows. Whether a constructor with no row needs one is the rules'
//! answer, by the unification of its indices and by rule 5 of Rules: one
//! that fits, can be built and has none is LUS2014.
//!
//! A row reached on several paths has one body, checked once with its
//! names as variables (`language/syntax.md`, Rows). Before the tree is
//! written it is walked as it will be, writing nothing: at each split the
//! rules say which constructors with rows fit under the refinement of
//! the path (`Check::probe`), so the count of the leaves that are code and
//! take each body is exact (`reach`). A body two or more take is a join
//! point bound in front of the statement in work, whose binders are the
//! names of its row and the values used once around it that it names
//! (`join_row`), then, for each row before its own made only of
//! constructors, the fact that the scrutinee is not that row, which the
//! checker finds (`= _`, `facts`); each leaf that is code calls it, and
//! proves those facts where it stands, from the hypotheses of its path. A
//! body one leaf takes is written at its leaf and keeps the refinement of
//! its path. OCaml counts the uses of a shared action after compiling and
//! inlines one used once (`Simplif.simplify_exits`), which its named
//! variables allow; a term here holds its variables by distance, so the
//! binder is known before the tree is written, and the count is made
//! first. Its or-patterns refine nothing in the body either
//! (`typecore.ml`, `Ppat_or`).
//!
//! A binding by a pattern is the same rows, written by the same tree,
//! with one that goes on: the pattern of the statement, whose leaf is the
//! rest of the block, as rustc lowers `let` and `let ... else` through
//! the tree of `match` and goes on in the block (`rustc_mir_build`,
//! `lower_match_tree`). A split on the way of that row is a statement of
//! the block's sequence that takes the place apart, with the other rows
//! as its branches, and the walk goes on in the same loop, so the block
//! stays flat (`Toward`).
//!
//! Its rows read the type of the value where it stands, so what that type
//! waits on is asked first, at last where it still waits (`luminus_checker_tokens`, `stages.rs`,
//! `pattern_asks`). A rest that the sides of an or-pattern reach is a
//! label whose entry is the `match` of the rows, each side calling it
//! (`labels.rs`, `label`). A pattern as a binder of a lambda is a binding
//! of the binder at the head of the body.
//!
//! **What a branch binds.** The hypotheses of a branch are names of the
//! scope that the source cannot write, entered after its fields: the stage
//! that finds a hypothesis in scope reads them as any other. Those of a
//! default branch, that the scrutinee is no value of a constructor with a
//! branch of its own, are written by the rule of a function type
//! (`excluded`). The default branch is handed the scrutinee by its rule
//! (`Offer::given_back`), so a row there that names it takes it from the
//! rule, and a scrutinee that is a local is mentioned again where the
//! name stands, as the rules walk the term there.
//!
//! **Where the scrutinee is counted.** The scrutinee, and the value a
//! pattern opens, is walked as a part of its own (`Check::part`), and the rows
//! keep it so (`scrutinee_apart`): its uses count where it stands in the
//! term written, in the subject of the split that looks at it or as the
//! value of the binding of the name a row gives it, by the rule of a
//! binding. So `match count { other { 0 } }` counts as `other = count; 0`.
//! The rules reach `Equal` only through a mention, so the type of a
//! hypothesis is the role `Equal`, whatever the file binds that name to
//! (`luminus_checker_state`, `roles.rs`, `role_mention`), and a branch that has one in a run
//! that does not play it is LUS1004. A `match` on a class of a quotient that
//! gives data takes for its proof the innermost local that proves it, or
//! that gives it at the two values and the proof that they are related, or
//! else the hole the checker decides under them (`respected`).
//!
//! A constructor a row names is written through `CheckerState::may_write`
//! (`arms`, and `opens` for a pattern that opens a record), which
//! or-patterns and patterns inside patterns come down to.
//!
//! Time: each split reads every row once, O(rows × their tests), twice
//! where a body may be shared, and a row is copied into the branch of each
//! constructor it does not rule out; a body is walked once. So a `match`
//! whose rows are all constructors costs its patterns, and rows of
//! wildcards and or-patterns over `n` places may cost exponentially in
//! `n`, as any decision tree does (Maranget 2008, section 9). Space: the
//! rows of the splits on the way.

use crate::calls::call::builds;
use crate::calls::entries::{Entries, One, read_entries};
use crate::calls::written::call_with;
use crate::patterns::matches::Scrutinee;
use crate::statement_end::ends::Settled;
use crate::walk::entries::check_against;
use crate::walk::layer::Walking;
use luminus_checker_asking::heads::Handed;
use luminus_checker_asking::operands::Operand;
use luminus_checker_report::blame::text;
use luminus_checker_report::printer::field_signs;
use luminus_checker_state::checker::{
    Answered as _, Reading as _, Stop, Stopping, name as at_name, node as at_node,
};
use luminus_checker_tokens::called::unknown_constructor;
use luminus_checker_tokens::checked::{inferred_here, stand_at};
use luminus_checker_tokens::in_front::Writing;
use luminus_checker_tokens::motives::{abstracts, empty, equal_of, motive_read_off, stated};
use luminus_diagnostics::{Code, Message};
use luminus_names::names::Constructor;
use luminus_reduced::{Branch, Children, Head, Name, Node, Pattern, Statement};
use luminus_rules::terms::{ConstructorNumber, Inferable};
use luminus_rules::{
    Arm, BinderPart, BranchPart, DefaultPart, Equation, Expected, Fresh, MatchEnds, Nesting, Next,
    Offer, Refusal, RestStep, Shape, SplitKind, SplitStep, Subject, Typed, Value, Wrong,
};
use luminus_structures::Map;

/// A value a pattern may look at.
#[derive(Clone, Copy)]
struct Place {
    at: Stands,
    type_: Value,
    value: Value,
}

/// Where the term of a place is.
#[derive(Clone, Copy)]
enum Stands {
    /// The scrutinee.
    Root,
    /// A name in scope, by the level of its binder.
    Level(u32),
}

/// What a row gives where it is taken.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Gives {
    /// The body of a branch.
    Body(Node),
    /// The rest of the block the pattern is a statement of.
    Rest,
}

#[derive(Clone)]
struct Row {
    /// The patterns left to test, in reading order, each on a place.
    tests: Vec<Test>,
    /// The names bound so far, each to a place.
    names: Vec<(Name, usize)>,
    gives: Gives,
}

impl Row {
    /// The row a branch is, of a `match` or after `else`: its pattern to
    /// test on the scrutinee, and its body.
    fn of(branch: &Branch) -> Self {
        Self {
            tests: vec![Test::new(0, branch.pattern)],
            names: Vec::new(),
            gives: Gives::Body(branch.body),
        }
    }
}

/// The branches of a `match`, or after the `else` of a binding: the rows
/// as written, of one form, read here for both. O(the branches).
pub(crate) fn branches(statement: Statement<'_>, written: Children<'_>) -> Vec<Branch> {
    written
        .filter_map(|branch| statement.branch(branch))
        .collect()
}

/// A pattern left to test on a place, and whether the name `as` gives
/// the place is bound yet.
#[derive(Clone, Copy)]
struct Test {
    place: usize,
    pattern: Node,
    aliased: bool,
}

impl Test {
    /// A pattern to test on a place, its alias not bound yet.
    fn new(place: usize, pattern: Node) -> Self {
        Self {
            place,
            pattern,
            aliased: false,
        }
    }
}

/// The rows of one `match` or of one binding.
pub(crate) struct Rows {
    places: Vec<Place>,
    /// The `match`, or the statement, for what is said of it whole.
    node: Node,
    /// The section of `language/` whose rule the rows keep: that of a
    /// `match`, of a binding in a block, or of a binder of a function.
    section: &'static str,
    /// The scrutinee as it is written.
    scrutinee: Node,
    /// Whether no split and no name took the scrutinee yet.
    untaken: bool,
    /// The scrutinee, walked apart, until a split or a name takes it:
    /// its uses count where it stands then. One that stood where nothing
    /// is counted stands again.
    root: Option<Typed<Inferable>>,
    /// What `root` holds: the scrutinee as walked, or what the rule of a
    /// split handed back to its default branch.
    root_is: Root,
    /// The place each place is a field of, with the name of the field,
    /// and how each place that was split is taken apart: what the value
    /// no row takes is written from (`witness`).
    // tidy(table): no answer: the place each place of the rows is a field of, as the rows split it
    from: Map<usize, (usize, Option<String>)>,
    // tidy(table): no answer: how each place the rows split is taken apart
    taken: Map<usize, Taken>,
    /// The join point of each body that more than one leaf takes, by the
    /// node of the body (`join_row`).
    // tidy(table): no answer: the join point made for each body more than one leaf takes
    joins: Map<Node, Join>,
    /// The label the sides of a binding with `else` call, whose body is
    /// the rest of the block (`sides`).
    rest: Option<Join>,
    /// How many branches around the walk are for a constructor that does
    /// not fit: a leaf there is no code, and is written in place.
    dead: u32,
    /// Of a binding with `else`, how deep the scope was where its block
    /// began, and the part in work the block ends: a branch after `else`
    /// gives the block's value, so the cells the block bound end first on
    /// that path, and it ends what the block ends.
    block: Option<(usize, Option<usize>)>,
    /// Of a `match` on an address, the address as written, its value and
    /// its type: a name of the scrutinee names it (`tags.rs`).
    address: Option<(Value, Value)>,
}

/// What the scrutinee the rows hold is (`Rows::root`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Root {
    /// The value as walked: a name a row gives it binds it as a binding
    /// by a name binds its value, `match e { n { .. } }` as `n = e;`.
    Walked,
    /// The value the rule of a split hands back to its default branch,
    /// out of the program where the scrutinee is: a name of it holds it
    /// as the rule does.
    HandedBack,
}

/// The join point of a body that several leaves take: its name, the
/// names of the row in the order of its binders, then the locals around
/// it it is handed, by what each stands for (`loops.rs`, `Handed`),
/// which it is given at each call, and the type it gives.
struct Join {
    local: luminus_rules::Local,
    names: Vec<String>,
    carried: Vec<luminus_rules::Local>,
    gives: Value,
}

/// A name a row binds, with the type and the value of the place it
/// names.
type Named = (Name, Value, Value);

/// What the binders of the join point of a body are: the names of its
/// row with their texts, the locals around it it is handed, and the
/// facts of its paths.
type JoinBinders<'a, 's> = (&'a [Named], &'a [&'s str], &'a [Handed<'s>], &'a [Value]);

/// What a body is reached by, counted before the tree is written: how
/// many leaves that are code take it, and, from the first, each name
/// its row binds with the type and the value of the place it names.
struct Reached {
    live: u32,
    names: Vec<Named>,
}

/// How a place that was split is taken apart.
enum Taken {
    /// By the constructor of that name, or the one with no name.
    Constructor(Option<String>),
    Record,
    Tuple,
    /// Some value of a type: the pattern goes through to the value.
    Through,
}

/// What the constructors of the type of a place are, and what a pattern
/// on it is.
enum Kind {
    /// Some value of a type, under a pattern that is no tuple: the
    /// pattern goes through to the value, the last of so many fields.
    Through(usize),
    Record,
    /// The constructors, and the address of the block of the type.
    Variant(Vec<Constructor>, Option<usize>),
}

/// Where the path of the rows being written leads: to a value of a type,
/// as the rows of a `match` and of the branches after `else` do; or, on
/// the path of the row that goes on with the rest of the block, into the
/// sequence of the block, which each split on the way writes into.
#[derive(Clone, Copy)]
enum Toward {
    Value(Expected),
    Rest,
}

/// The rows of a `match`, or of a binding by a pattern, over the
/// scrutinee walked: each branch a row with its body, and for a binding
/// its pattern first, a row that goes on with the rest of the block
/// (`rest`, its pattern), written into the sequence of the block in
/// front, once the statement of the scrutinee is settled. `section` is
/// that of the rule of the form. The answer is the term of a `match`, and
/// none for a binding: its statements are in the sequence of the block.
// tidy(as_it_stands): the value of a scrutinee as it was walked: whether it is a variable with no
// value is a question of its form, and a part the ends leave different is read back over one
// (`meetings.rs`, `read_back`)
pub(crate) fn written<'s>(
    check: &mut Walking<'s>,
    (node, scrutinee, section): (Node, Node, &'static str),
    branches: &[Branch],
    rest: Option<Node>,
    walked: Settled<Scrutinee>,
    address: Option<(Value, Value)>,
    expected: Option<Expected>,
) -> Stopping<Option<Typed>> {
    let (root, value) = walked.walked();
    // A part the ends leave different is read back over a scrutinee that
    // is a variable (`meetings.rs`, `read_back`).
    if let Some(variable) = value.as_it_stands().local()
        && check.local_value(variable).is_none()
    {
        crate::meetings::read_back::over(check, node, variable);
    }
    let mut rows = Rows {
        places: vec![Place {
            at: Stands::Root,
            type_: root.type_(),
            value,
        }],
        node,
        section,
        scrutinee,
        untaken: true,
        root: Some(scrutinee_apart(root)?),
        root_is: Root::Walked,
        from: Map::default(),
        taken: Map::default(),
        joins: Map::default(),
        rest: None,
        dead: 0,
        block: match rest {
            Some(_) => Some(in_block(check, |_, writing| {
                Ok((writing.depth, writing.ends))
            })?),
            None => None,
        },
        address,
    };
    let mut written = Vec::with_capacity(branches.len() + 1);
    written.extend(rest.map(|pattern| Row {
        tests: vec![Test::new(0, pattern)],
        names: Vec::new(),
        gives: Gives::Rest,
    }));
    written.extend(branches.iter().map(Row::of));
    // The tree is walked once as it will be written: what the rest is
    // given, and the bodies several leaves take, each then one join
    // point in front of the statement.
    let mut reached = rows.reached_where_shared(check, &written)?;
    let goes_on = reached.remove(&Gives::Rest);
    let shared = Rows::taken_twice(reached);
    let Some(pattern) = rest else {
        let expected = expected.ok_or(Wrong::malformed())?;
        if !shared.is_empty()
            && let luminus_checker_tokens::in_front::InFront::Written(joined) =
                luminus_checker_tokens::in_front::with_sequence(check, (), |check, writing, ()| {
                    rows.join_rows(check, writing, (&written, shared), expected)
                })
        {
            joined?;
        }
        let ends = crate::writes::ends_at(check, node);
        return luminus_checker_tokens::in_front::body(check, (expected, ends), |check| {
            rows.value(check, written, expected)
        })
        .map(Some);
    };
    if !shared.is_empty() {
        in_block(check, |check, writing| {
            let expected = check.sequence_type(&mut writing.sequence)?;
            rows.join_rows(check, writing, (&written, shared), expected)
        })?;
    }
    // A rest reached on several paths, by the sides of an or-pattern, is
    // a label (`sides`).
    match has_sides(check, pattern) {
        true => {
            let names = goes_on.map(|reached| reached.names).unwrap_or_default();
            in_block(check, |check, writing| {
                rows.sides(check, writing, names, written)
            })?;
        }
        false => {
            rows.tree(check, written, Toward::Rest)?;
        }
    }
    Ok(None)
}

/// Writes into the sequence of the block in front, which the path of a
/// row that goes on writes into.
pub(crate) fn in_block<'s, T>(
    check: &mut Walking<'s>,
    write: impl FnOnce(&mut Walking<'s>, &mut Writing<'s>) -> Stopping<T>,
) -> Stopping<T> {
    match luminus_checker_tokens::in_front::with_sequence(check, (), |check, writing, ()| {
        write(check, writing)
    }) {
        luminus_checker_tokens::in_front::InFront::Written(written) => written,
        luminus_checker_tokens::in_front::InFront::NoneStands(()) => Err(Wrong::malformed().into()),
    }
}

/// The scrutinee, as the rows keep it until a split or a name takes it:
/// walked apart, so that its uses count where it stands then, or where
/// nothing is counted. A part walked in a counted position of its own
/// would leave its uses there, whatever the rows make of it.
fn scrutinee_apart(root: Typed<Inferable>) -> Stopping<Typed<Inferable>> {
    root.standing_anywhere()
        .answer()
        .ok_or(Wrong::Misplaced.into())
}

impl Rows {
    /// The part in work each branch ends: what the `match` ends, and for a
    /// binding with `else`, what the block around it ends, whose value a
    /// branch after `else` gives (`writes.rs`, `hand_on`).
    fn ends(&self, check: &Walking<'_>) -> Option<usize> {
        match self.block {
            Some((_, ends)) => ends,
            None => crate::writes::ends_at(check, self.node),
        }
    }

    /// The term of a place where the walk stands, and the place as a
    /// subject: a name is mentioned there.
    // tidy(as_it_stands): the value of a place of the rows, as made: the scrutinee, the local a
    // binder bound or a field of one; whether it is a local of the scope is a question of its form
    fn mention(
        &mut self,
        check: &mut Walking<'_>,
        place: usize,
    ) -> Stopping<(Typed<Inferable>, Subject)> {
        let Place { at, value, .. } = self.places[place];
        match at {
            Stands::Root => {
                self.untaken = false;
                let subject = check.subject();
                Ok((self.root(check)?, subject))
            }
            Stands::Level(_) => {
                let subject = check.subject();
                let Some(local) = value.as_it_stands().local() else {
                    return Err(Wrong::malformed().into());
                };
                let variable = check.variable(Fresh::NEW, local)?;
                Ok((inferred_here(check, variable)?, subject))
            }
        }
    }

    /// The statement that opens a place, by its rule: a name for each
    /// field, those `names` gives named. The answer is the level and the
    /// binding of each name.
    fn opened<'s>(
        check: &mut Walking<'s>,
        writing: &mut Writing<'s>,
        value: Typed<Inferable>,
        subject: &Subject,
        names: &[Option<Name>],
    ) -> Stopping<Vec<(u32, luminus_rules::Local)>> {
        let mut written = Vec::with_capacity(names.len());
        for name in names {
            written.push(writing.written(check, *name)?);
        }
        let interned: Vec<Option<luminus_rules::terms::Name>> = written
            .iter()
            .map(|written| written.map(|written| check.rules.name(written)))
            .collect();
        // A proof is opened where its sequence reads its type, which a
        // meeting of the ends gives once decided (`meetings.rs`).
        if writing.ends.is_some() && check.reads_motive(value.type_())? {
            let node = check.state.statement().root();
            crate::meetings::decided_early::decided_before(check, node, writing.ends)?;
        }
        let bindings = check.open_statement(&mut writing.sequence, value, subject, &interned)?;
        Ok(bindings
            .into_iter()
            .zip(written)
            .map(|(binding, written)| (writing.entered(check, written, binding), binding))
            .collect())
    }

    /// The term of a place, for a statement that binds a name to it: the
    /// scrutinee, or the local a split bound.
    fn placed(&mut self, check: &mut Walking<'_>, place: usize) -> Stopping<Typed> {
        let Place { at, value, .. } = self.places[place];
        match (at, value) {
            (Stands::Root, _) if let Some((address, _)) = self.address => {
                Ok(check.written_typed(address)?)
            }
            (Stands::Root, _) => Ok(self.root(check)?.into()),
            (Stands::Level(_), Value::Local(local)) => Ok(check.variable(Fresh::NEW, local)?),
            (Stands::Level(_), _) => Err(Wrong::malformed().into()),
        }
    }

    /// A statement that binds a place to a name, or to none, by the one
    /// rule of a binding by a name (`statements.rs`, `bind_with`): `match
    /// e { n { .. } }` binds as `n = e;` does. The value stands where the
    /// name holds it, and the scrutinee, walked apart, is counted there.
    /// The answer is the level of the binder, none where no sequence
    /// stands in front to take the statement.
    // tidy(as_it_stands): the value of a place of the rows, as made: the scrutinee, the local a
    // binder bound or a field of one; whether it is a local of the scope is a question of its form
    fn bind_place<'s>(
        &mut self,
        check: &mut Walking<'s>,
        place: usize,
        name: Option<Name>,
    ) -> Stopping<Option<u32>> {
        let stands = luminus_checker_tokens::in_front::with_sequence(check, (), |_, _, ()| ());
        if let luminus_checker_tokens::in_front::InFront::NoneStands(()) = stands {
            return Ok(None);
        }
        let Place { at, type_, value } = self.places[place];
        let type_ = match (at, self.address) {
            (Stands::Root, Some((_, pointer))) => pointer,
            _ => type_,
        };
        // A name of a value held `tracked` or `ghost` holds it so, where
        // its class alone would not: a `ghost type` is read by its fields
        // under `tracked` (`language/theory.md`, The class), and a value
        // out of the program, as a `ghost` scrutinee a default branch is
        // handed back, is named out of it. The scrutinee as walked is
        // bound as a binding by a name binds its value, by no mark it
        // does not write (`language/syntax.md`, Blocks, Bindings): its
        // walk counts where the name holds it, as code.
        let walked =
            matches!(at, Stands::Root) && self.root.is_some() && self.root_is == Root::Walked;
        let mark = match value.as_it_stands().local() {
            _ if walked => None,
            Some(_) if check.waits_on(type_)?.is_some() => None,
            Some(local) => {
                let held = check.held_local(local)?;
                let alone = check.held(None, type_, luminus_rules::Held::Linear)?;
                match held {
                    luminus_rules::Held::Tracked if alone != held => {
                        Some(luminus_rules::terms::Class::Tracked)
                    }
                    luminus_rules::Held::Ghost if alone != held => {
                        Some(luminus_rules::terms::Class::Ghost)
                    }
                    luminus_rules::Held::Free
                    | luminus_rules::Held::Linear
                    | luminus_rules::Held::Tracked
                    | luminus_rules::Held::Ghost => None,
                }
            }
            None => None,
        };
        // Where the value is written: the scrutinee, or the statement of
        // the rows, for a field a split bound.
        let written = match at {
            Stands::Root => self.scrutinee,
            Stands::Level(_) => self.node,
        };
        let mut placed = |check: &mut Walking<'s>| self.placed(check, place);
        let declared = mark.map(crate::blocks::binding::Declared::Held);
        let (level, _) =
            crate::blocks::binding::bind_with(check, name, declared, written, Some(&mut placed))?;
        Ok(Some(level))
    }

    /// The scrutinee that a split takes and a row names, where it is no
    /// local, bound first to a binding with no name: "any other
    /// expression `e` is first a binding with no name"
    /// (`language/syntax.md`, Refinement). So the split and the name each
    /// mention that local, as they mention a scrutinee that is one; the
    /// scrutinee is taken once. A split of a `match` of the core is the
    /// first row's, named by `as`; an opening is any row's. O(the rows
    /// and their names).
    // tidy(as_it_stands): the value of a place of the rows, as made: the scrutinee, the local a
    // binder bound or a field of one; whether it is a local of the scope is a question of its form
    fn alias_bound_first<'s>(
        &mut self,
        check: &mut Walking<'s>,
        rows: &[Row],
        kind: &Kind,
    ) -> Stopping<()> {
        let Place { at, value, .. } = self.places[0];
        let local = matches!(value.as_it_stands().local(), Some(local) if check.state.locals().contains_key(&local));
        // A `match` of the core hands its default branch the scrutinee
        // back (`branch`), so there a row after the first that names it
        // takes it from the rule; an opening hands nothing back.
        let names = |row: &Row| row.names.iter().any(|&(_, place)| place == 0);
        let aliased = match kind {
            Kind::Variant(..) => rows
                .first()
                .is_some_and(|row| names(row) && row.tests.iter().any(|test| test.place == 0)),
            Kind::Record | Kind::Through(_) => rows.iter().any(names),
        };
        if !matches!(at, Stands::Root) || local || !aliased || self.address.is_some() {
            return Ok(());
        }
        let bound = self.bind_place(check, 0, None)?;
        if let Some(level) = bound {
            self.untaken = false;
            let bound = check.state.scope()[level as usize].local;
            self.places[0].at = Stands::Level(level);
            self.places[0].value = bound.into();
        }
        Ok(())
    }

    /// The local a place is a path of, in scope, and the fields read of
    /// it: a scrutinee mentioned again where a split or a name takes it,
    /// as the source would write it there. Of a variable, the variable
    /// alone; of a field of one, a call bound in front among them, the
    /// variable and its fields. None for any other value.
    fn mentioned_again(
        &self,
        check: &mut Walking<'_>,
        place: usize,
    ) -> Stopping<Option<(luminus_rules::Local, Vec<u32>)>> {
        // As it stands, a suspension computed: a binding is not opened,
        // so a local is never read as the value it was bound to.
        let forced = check.force(self.places[place].value)?;
        Ok(check
            .path_of(forced)
            .filter(|(local, _)| check.state.locals().contains_key(local)))
    }

    /// The scrutinee where a split or a name takes it. A scrutinee that
    /// is a path of a variable is mentioned by its rule at each, and one
    /// that stood where nothing is counted stands again; any other is
    /// taken once.
    fn root(&mut self, check: &mut Walking<'_>) -> Stopping<Typed<Inferable>> {
        if self.root.is_none()
            && let Some((local, fields)) = self.mentioned_again(check, 0)?
        {
            return luminus_checker_tokens::checked::path_mentioned(check, local, &fields);
        }
        let root = self.root.take().ok_or(Wrong::Misplaced)?;
        self.root = check.again(&root).refused_as_none()?;
        Ok(root)
    }

    /// Where a split of a place is blamed: the scrutinee as written, or
    /// the pattern that takes a field apart.
    fn blamed(&self, place: usize, pattern: Node) -> Node {
        match self.places[place].at {
            Stands::Root => self.scrutinee,
            Stands::Level(_) => pattern,
        }
    }

    /// Whether a place is taken apart by its fields, or by a `match`.
    fn kind(&self, check: &mut Walking<'_>, place: usize, pattern: Node) -> Stopping<Kind> {
        let type_ = self.places[place].type_;
        let statement = check.state.statement();
        let form = statement.pattern(pattern);
        let tuple = form.apart().is_some_and(|(head, _)| head.is_tuple());
        if !tuple && let Some(count) = luminus_checker_tokens::pieces::fields(check, type_)? {
            return Ok(Kind::Through(count));
        }
        // A proof of an equality is taken apart by its one constructor
        // where the pattern names it, and by the fields of what the
        // equality stands for otherwise.
        let by_constructor = form
            .apart()
            .and_then(|(head, _)| head.constructor())
            .flatten()
            .is_some()
            && check.equal_sides(type_)?.is_some();
        if !by_constructor && field_signs(check, type_)?.is_some() {
            return Ok(Kind::Record);
        }
        match Self::constructors(check, type_)? {
            Some(variant) => Ok(variant),
            None => {
                let blamed = self.blamed(place, pattern);
                Err(check.state.error(
                    Code::MatchOnTypeWithoutConstructors,
                    at_node(blamed),
                    Message::new(""),
                ))
            }
        }
    }

    /// A type taken apart by a `match` of the core: its constructors and
    /// the address of its block, where it is a `type`; none otherwise.
    // tidy(decides shape): waits on an unknown head where the constructors of a type are asked
    fn constructors(check: &mut Walking<'_>, type_: Value) -> Stopping<Option<Kind>> {
        let weak = check.weak_head(type_)?;
        let mut of = None;
        let constructors = match check.shape(weak)? {
            (Shape::Rigid(mentioned, _), _) => {
                of = luminus_checker_state::checker::address(mentioned.block);
                check
                    .state
                    .constructors(mentioned.block, mentioned.member)
                    .map(<[Constructor]>::to_vec)
            }
            (Shape::Unknown { unknown, .. }, _) => {
                return Err(luminus_checker_state::checker::waits(unknown));
            }
            _ => None,
        };
        let constructors = match constructors {
            Some(constructors)
                if check.has_constructors(type_).refused_as_none()? == Some(true) =>
            {
                Some(constructors)
            }
            _ => None,
        };
        Ok(constructors.map(|constructors| Kind::Variant(constructors, of)))
    }

    /// The rows with every name, `_`, `as` and or-pattern at the head of
    /// a test read: what is left to test is a constructor or a tuple on a
    /// place. An or-pattern is a row for each of its sides, in order.
    fn read(&self, check: &mut Walking<'_>, rows: Vec<Row>) -> Stopping<Vec<Row>> {
        let statement = check.state.statement();
        let mut read = Vec::with_capacity(rows.len());
        let mut work: Vec<Row> = rows.into_iter().rev().collect();
        'rows: while let Some(mut row) = work.pop() {
            let mut at = 0;
            while at < row.tests.len() {
                let Test {
                    place,
                    pattern,
                    aliased,
                } = row.tests[at];
                let form = statement.pattern(pattern);
                // The name `as` gives the whole value names the place.
                if !aliased && let Some(alias) = form.alias() {
                    row.names.push((alias, place));
                    row.tests[at].aliased = true;
                }
                match form {
                    Pattern::Binder { name, .. } => {
                        row.names.extend(name.map(|name| (name, place)));
                        row.tests.remove(at);
                    }
                    Pattern::Alternatives { sides, .. } => {
                        let sides: Vec<Node> = sides.collect();
                        same_names(check, pattern, &sides)?;
                        for side in sides.into_iter().rev() {
                            let mut one = row.clone();
                            one.tests[at] = Test::new(place, side);
                            work.push(one);
                        }
                        continue 'rows;
                    }
                    Pattern::Error => return Err(Stop::Reported),
                    Pattern::Apart { .. } => at += 1,
                }
            }
            read.push(row);
        }
        Ok(read)
    }

    /// The fields of a pattern on a place, as tests on the places of the
    /// fields, in the order of the fields.
    fn field_tests(
        &mut self,
        check: &mut Walking<'_>,
        place: usize,
        pattern: Node,
        signs: &[luminus_rules::Sign],
        fields: usize,
    ) -> Stopping<Vec<Test>> {
        let statement = check.state.statement();
        let (entries, one): (Option<Children<'_>>, One) = match statement.pattern(pattern) {
            Pattern::Apart {
                head: Head::Tuple,
                fields,
                ..
            } => (Some(fields), One::FieldOnly),
            Pattern::Apart { fields, .. } => (Some(fields), One::Field),
            Pattern::Binder { .. } | Pattern::Alternatives { .. } | Pattern::Error => {
                (None, One::Field)
            }
        };
        let callee = builds(check, self.places[place].type_)?;
        let read = read_entries(
            check,
            pattern,
            entries.into_iter().flatten(),
            signs,
            callee,
            Entries::Patterns,
            one,
        )?;
        Ok(read
            .into_iter()
            .enumerate()
            .filter_map(|(field, entry)| entry.map(|entry| Test::new(fields + field, entry)))
            .collect())
    }

    /// The rows where a place was split into the places of its fields,
    /// which start at `fields`: a row that tests the place tests its
    /// fields there, where `keeps` says its pattern is of this split, and
    /// is dropped otherwise; a row that tests nothing there stays.
    fn split(
        &mut self,
        check: &mut Walking<'_>,
        rows: &[Row],
        place: usize,
        signs: &[luminus_rules::Sign],
        fields: usize,
        mut keeps: impl FnMut(&mut Walking<'_>, Node) -> Stopping<bool>,
    ) -> Stopping<Vec<Row>> {
        let mut split = Vec::with_capacity(rows.len());
        for row in rows {
            let Some(at) = row.tests.iter().position(|test| test.place == place) else {
                split.push(row.clone());
                continue;
            };
            let pattern = row.tests[at].pattern;
            if !keeps(check, pattern)? {
                continue;
            }
            let inner = self.field_tests(check, place, pattern, signs, fields)?;
            let mut row = row.clone();
            row.tests.splice(at..=at, inner);
            split.push(row);
        }
        Ok(split)
    }

    /// The name the first row that names a field gives it, so that the
    /// binder of the field has a name where one row is enough to say it.
    fn field_names<'s>(
        check: &Walking<'s>,
        rows: &[Row],
        fields: usize,
        count: usize,
    ) -> Vec<Option<Name>> {
        let statement = check.state.statement();
        (fields..fields + count)
            .map(|field| {
                rows.iter().find_map(|row| {
                    row.tests
                        .iter()
                        .find(|test| test.place == field)
                        .and_then(|test| {
                            let form = statement.pattern(test.pattern);
                            form.alias().or(form.binder_name())
                        })
                })
            })
            .collect()
    }

    /// Opens a place that is a record, as a statement of a sequence: the
    /// rows, each testing the fields where it tested the place.
    fn open<'s>(
        &mut self,
        check: &mut Walking<'s>,
        writing: &mut Writing<'s>,
        rows: &[Row],
        place: usize,
        pattern: Node,
    ) -> Stopping<Vec<Row>> {
        let Place { type_, .. } = self.places[place];
        let Some((fields, signs)) = field_signs(check, type_)? else {
            return Err(Wrong::malformed().into());
        };
        let first = self.places.len();
        let split = self.split(check, rows, place, &signs, first, |check, pattern| {
            opens(check, type_, pattern, fields.of_tuple)?;
            Ok(true)
        })?;
        // The name of each field is that of the first row that names it.
        let names = Self::field_names(check, &split, first, fields.count);
        let (typed, subject) = self.mention(check, place)?;
        stand_at(check, at_node(self.blamed(place, pattern)));
        let bindings = Self::opened(check, writing, typed, &subject, &names)?;
        self.taken.insert(
            place,
            match fields.of_tuple {
                true => Taken::Tuple,
                false => Taken::Record,
            },
        );
        for ((level, binding), sign) in bindings.into_iter().zip(&signs) {
            let type_ = check.local_type(binding);
            self.from
                .insert(self.places.len(), (place, sign.name.clone()));
            self.places.push(Place {
                at: Stands::Level(level),
                type_,
                value: binding.into(),
            });
        }
        Ok(split)
    }

    /// Opens a place that is some value of a type, as a statement of a
    /// sequence: each row that tested the place tests the value, its
    /// last field.
    fn through<'s>(
        &mut self,
        check: &mut Walking<'s>,
        writing: &mut Writing<'s>,
        rows: &[Row],
        place: usize,
        pattern: Node,
        count: usize,
    ) -> Stopping<Vec<Row>> {
        let (typed, subject) = self.mention(check, place)?;
        let first = self.places.len();
        stand_at(check, at_node(self.blamed(place, pattern)));
        let bindings = Self::opened(check, writing, typed, &subject, &vec![None; count])?;
        for (level, binding) in bindings {
            let type_ = check.local_type(binding);
            self.places.push(Place {
                at: Stands::Level(level),
                type_,
                value: binding.into(),
            });
        }
        let inner = first + count - 1;
        self.taken.insert(place, Taken::Through);
        self.from.insert(inner, (place, None));
        Ok(rows
            .iter()
            .map(|row| {
                let mut row = row.clone();
                for test in &mut row.tests {
                    if test.place == place {
                        test.place = inner;
                    }
                }
                row
            })
            .collect())
    }

    /// The fields a branch binds, each a name in scope under the name
    /// the first row that names it gives: the rows of the branch, each
    /// testing the fields where it tested the place, and the binders of
    /// the branch.
    fn enter_fields<'s>(
        &mut self,
        check: &mut Walking<'s>,
        rows: &[Row],
        place: usize,
        number: ConstructorNumber,
        fields: &[luminus_rules::Local],
    ) -> Stopping<(Vec<Row>, Vec<Option<luminus_rules::terms::Name>>)> {
        let type_ = self.places[place].type_;
        let signs = match check.fields_at(type_, number)? {
            Some(telescope) => {
                let all = check.signature(&telescope)?;
                all[telescope.given() as usize..].to_vec()
            }
            None => Vec::new(),
        };
        let first = self.places.len();
        let split = self.split(check, rows, place, &signs, first, |_, _| Ok(true))?;
        let names = Self::field_names(check, &split, first, fields.len());
        // Each field stands where the first row that tests it writes its
        // pattern.
        for position in 0..fields.len() {
            let written = split.iter().find_map(|row| {
                row.tests
                    .iter()
                    .find(|test| test.place == first + position)
                    .map(|test| test.pattern)
            });
            if let Some(pattern) = written {
                let run = &mut check.below.state;
                let place = run.place(at_node(pattern));
                check.field_stands_at(position as u32, place.spot());
            }
        }
        let statement = check.state.statement();
        let mut bound = Vec::with_capacity(fields.len());
        for (position, (field, name)) in fields.iter().zip(names).enumerate() {
            self.from.insert(
                self.places.len(),
                (
                    place,
                    signs.get(position).and_then(|sign| sign.name.clone()),
                ),
            );
            let (run, writer) = check.below.state_and_rules();
            let level = run.scope().len() as u32;
            let written = name.map(|name| statement.text(name));
            bound.push(written.map(|written| writer.name(written)));
            run.enter(written, *field);
            let type_ = check.local_type(*field);
            self.places.push(Place {
                at: Stands::Level(level),
                type_,
                value: (*field).into(),
            });
        }
        Ok((split, bound))
    }

    /// The rows written as one tree, whose leaf is the body of the row
    /// taken or, on the path of the row that goes on, the rest of the
    /// block. On that path each split is a statement of the block's
    /// sequence and the walk goes on in the same loop, so a chain of
    /// patterns stays flat; every other split writes a term, whose
    /// branches are trees of their own. The answer is the term, and none
    /// on the path that goes on.
    fn tree<'s>(
        &mut self,
        check: &mut Walking<'s>,
        mut rows: Vec<Row>,
        toward: Toward,
    ) -> Stopping<Option<Typed>> {
        loop {
            rows = self.read(check, rows)?;
            // A `match` with no row looks at its scrutinee still: no
            // constructor may fit.
            let (place, pattern) = match rows.first() {
                None if self.untaken => (0, self.scrutinee),
                None => return Err(Wrong::BranchCount.into()),
                Some(first) => match first.tests.first() {
                    Some(test) => (test.place, test.pattern),
                    None => return self.leaf(check, &rows[0], toward),
                },
            };
            let kind = self.kind(check, place, pattern)?;
            if place == 0 {
                self.alias_bound_first(check, &rows, &kind)?;
            }
            let expected = match toward {
                Toward::Rest => {
                    rows = in_block(check, |check, writing| match kind {
                        Kind::Through(count) => {
                            self.through(check, writing, &rows, place, pattern, count)
                        }
                        Kind::Record => self.open(check, writing, &rows, place, pattern),
                        Kind::Variant(constructors, of) => {
                            let at = (place, pattern);
                            self.taken_on(check, writing, &rows, at, (&constructors, of))
                        }
                    })?;
                    continue;
                }
                Toward::Value(expected) => expected,
            };
            return self
                .split_into_value(check, rows, (place, pattern), kind, expected)
                .map(Some);
        }
    }

    /// The rows as a term at a type: `tree` where no row goes on.
    fn value<'s>(
        &mut self,
        check: &mut Walking<'s>,
        rows: Vec<Row>,
        expected: Expected,
    ) -> Stopping<Typed> {
        self.tree(check, rows, Toward::Value(expected))?
            .ok_or(Wrong::malformed().into())
    }

    /// A split on the way to a value: the place opened by its fields in
    /// a sequence of its own, or taken apart by a `match` of the core.
    fn split_into_value<'s>(
        &mut self,
        check: &mut Walking<'s>,
        rows: Vec<Row>,
        (place, pattern): (usize, Node),
        kind: Kind,
        expected: Expected,
    ) -> Stopping<Typed> {
        // A `match` with no branch on a `type` of one constructor is the
        // rule's to answer: its constructor needs none where it is never
        // built (`language/syntax.md`, `match`).
        let kind = match kind {
            Kind::Record if rows.is_empty() => {
                match Self::constructors(check, self.places[place].type_)? {
                    Some(variant) => variant,
                    None => return Err(self.record_has_no_branch(check, place)),
                }
            }
            kind @ (Kind::Record | Kind::Through(_) | Kind::Variant(..)) => kind,
        };
        match kind {
            kind @ (Kind::Record | Kind::Through(_)) => {
                let depth = check.state.scope().len();
                let mut writing = Writing::new(check, 1, Some(expected));
                let split = match kind {
                    Kind::Through(count) => {
                        self.through(check, &mut writing, &rows, place, pattern, count)?
                    }
                    Kind::Record | Kind::Variant(..) => {
                        self.open(check, &mut writing, &rows, place, pattern)?
                    }
                };
                let (writing, body) =
                    luminus_checker_tokens::in_front::in_sequence(check, writing, |check| {
                        check.nested(|check| self.value(check, split, expected))
                    })?;
                writing.finish(check, depth, body?)
            }
            Kind::Variant(constructors, of) => {
                let (numbers, own, default) = Self::arms(
                    check,
                    &rows,
                    place,
                    None,
                    of,
                    &constructors,
                    self.places[place].type_,
                )?;
                let value = self.places[place].value;
                let (typed, subject) = self.mention(check, place)?;
                let depth = check.state.scope().len();
                let abstracted = self.abstracted(check, place)?;
                let node = self.node;
                let places = self.places.len();
                stand_at(check, at_node(self.blamed(place, pattern)));
                let asking = check.eliminate(Fresh::NEW, typed, &subject, own, default);
                let asking = self.answered(check, place, &constructors, asking)?;
                let motive = motive_read_off(check, expected, value, asking.inside(), abstracted)?;
                let step = asking.answer(check, motive);
                let step = self.answered(check, place, &constructors, step)?;
                let arms = Arms {
                    rows: &rows,
                    numbers: &numbers,
                    place,
                    constructors: &constructors,
                    names_taken: true,
                    depth,
                    places,
                };
                let mut ends = self.split_driven(check, step, &arms)?;
                let eliminated = loop {
                    ends = match ends {
                        MatchEnds::AsksBranchAt(_) => return Err(Wrong::malformed().into()),
                        MatchEnds::AsksRespects(asking) => {
                            let proved = respected(check, node, asking.names(), asking.equation());
                            check.state.leave(depth);
                            asking.answer(check, proved?)?
                        }
                        MatchEnds::Typed(typed) => break typed,
                    }
                };
                Ok(eliminated)
            }
        }
    }

    /// Whether the motive of a split of a place is read off the type
    /// expected with the value abstracted, for a `match` and for a
    /// binding by a pattern alike. Each branch, and what follows a
    /// binding, is checked at the type expected with the scrutinee, as it
    /// stands, read as the constructor of the branch (`language/syntax.md`,
    /// Refinement). A variable the rules' refinement defines in the
    /// branch, so the type expected reads it so as it is. Any other
    /// scrutinee, a call, a name of known value or a value written out,
    /// no refinement reaches: the motive is the type expected with each
    /// occurrence of it abstracted, where the type so read still checks
    /// (`motives.rs`, `motive_read_off`). The type expected is then read
    /// for the scrutinee before any branch: the meeting of the part the
    /// rows end is decided first.
    fn abstracted(&self, check: &mut Walking<'_>, place: usize) -> Stopping<bool> {
        let Place { type_, value, .. } = self.places[place];
        let abstracted = abstracts(check, value, type_)?;
        if abstracted {
            let ends = self.ends(check);
            crate::meetings::decided_early::decided_if_read(check, (self.node, ends), value)?;
        }
        Ok(abstracted)
    }

    /// The branches the rule of a split asks, each the tree of
    /// the rows it holds, walked under the refinement of its constructor,
    /// which the rule keeps in force until the branch is answered; a
    /// comparison that waits is answered from its pairs, as a call's is.
    fn split_driven<'s, K: SplitKind>(
        &mut self,
        check: &mut Walking<'s>,
        mut step: SplitStep<K>,
        arms: &Arms<'_>,
    ) -> Stopping<K::Ends> {
        let node = self.node;
        loop {
            let next = match step {
                SplitStep::AsksHypothesis(asking) => {
                    let stated = stated(check, node, &asking.hypothesis())?;
                    asking.answer(check, stated)
                }
                SplitStep::AsksBranch(mut asking) => {
                    let offer = asking.offer(check)?;
                    // The rows of the branch of a `match` know which
                    // constructor took the place apart.
                    let named = arms.names_taken.then_some(offer.arm);
                    if let Some(Arm::Constructor(number)) = named {
                        let name = number
                            .item(arms.constructors)
                            .and_then(|constructor| constructor.name.clone());
                        self.taken.insert(arms.place, Taken::Constructor(name));
                    }
                    let branch = self.branch(check, arms.rows, arms.numbers, arms.place, offer);
                    if named.is_some() {
                        self.taken.remove(&arms.place);
                    }
                    self.places.truncate(arms.places);
                    check.state.leave(arms.depth);
                    asking.answer(check, branch?)
                }
                SplitStep::Waits(waiting) => {
                    luminus_checker_asking::unify::answered(check, *waiting)?
                }
                SplitStep::Ends(ends) => return Ok(ends),
            };
            step = self.answered(check, arms.place, arms.constructors, next)?;
        }
    }

    /// What a step of the rule of a split answers, with its
    /// refusal of a constructor that fits and has no branch said as the
    /// rows name it (LUS2014).
    fn answered<T>(
        &self,
        check: &mut Walking<'_>,
        place: usize,
        constructors: &[Constructor],
        answer: Result<T, Refusal>,
    ) -> Stopping<T> {
        match answer {
            Ok(answer) => Ok(answer),
            Err(Refusal::Wrong(Wrong::MissingBranch(number))) => {
                let name = number
                    .item(constructors)
                    .and_then(|constructor| constructor.name.as_deref());
                Err(self.no_branch(check, place, name))
            }
            Err(refusal) => Err(refusal.into()),
        }
    }

    /// The constructor each row names at a place, none for a row that
    /// tests nothing there; which constructors have rows of their own,
    /// in order; and whether a row tests nothing there. `but` is a
    /// constructor that is left out of those. O(the rows), beside one
    /// table of the names of the constructors.
    fn arms(
        check: &mut Walking<'_>,
        rows: &[Row],
        place: usize,
        but: Option<ConstructorNumber>,
        of: Option<usize>,
        constructors: &[Constructor],
        type_: Value,
    ) -> Stopping<(Vec<Option<ConstructorNumber>>, Vec<ConstructorNumber>, bool)> {
        let statement = check.state.statement();
        let by_name: Map<Option<&str>, ConstructorNumber> =
            ConstructorNumber::each(constructors.len())
                .zip(constructors)
                .map(|(number, constructor)| (constructor.name.as_deref(), number))
                .collect();
        let mut numbers = Vec::with_capacity(rows.len());
        let mut own = Vec::new();
        let mut default = false;
        for row in rows {
            let Some(pattern) = row
                .tests
                .iter()
                .find(|test| test.place == place)
                .map(|test| test.pattern)
            else {
                numbers.push(None);
                default = true;
                continue;
            };
            let name = match statement.pattern(pattern) {
                Pattern::Apart {
                    head: Head::Constructor(name),
                    ..
                } => name.map(|name| statement.text(name)),
                Pattern::Binder { .. }
                | Pattern::Apart { .. }
                | Pattern::Alternatives { .. }
                | Pattern::Error => {
                    return Err(check.state.error_found_by(
                        Code::TypeMismatch,
                        "syntax.md#application",
                        at_node(pattern),
                        Message::new("a tuple pattern takes a tuple apart, and this value is none"),
                    ));
                }
            };
            let Some(&number) = by_name.get(&name) else {
                return Err(unknown_constructor(
                    check,
                    pattern,
                    name,
                    constructors,
                    type_,
                ));
            };
            check.state.may_write(
                of,
                number.item(constructors).ok_or(Wrong::malformed())?,
                at_node(pattern),
            )?;
            numbers.push(Some(number));
            if Some(number) != but {
                own.push(number);
            }
        }
        own.sort_unstable();
        own.dedup();
        // A default branch stands for the constructors with no row of
        // their own: where there is none, it is not written.
        let covered = own.len() + usize::from(but.is_some());
        Ok((numbers, own, default && covered < constructors.len()))
    }

    /// The rows an arm of a split holds: those that name its constructor
    /// and those that test nothing at the place; for the default arm,
    /// the last alone.
    fn held(rows: &[Row], numbers: &[Option<ConstructorNumber>], arm: Arm) -> Vec<Row> {
        rows.iter()
            .zip(numbers)
            .filter(|(_, number)| match (arm, number) {
                (_, None) => true,
                (Arm::Constructor(taken), Some(number)) => taken == *number,
                _ => false,
            })
            .map(|(row, _)| row.clone())
            .collect()
    }

    /// The branch of an arm of a split: the rows it holds, as a tree
    /// under the fields it binds and then its hypotheses, which are
    /// names of the scope that the source cannot write.
    fn branch<'s>(
        &mut self,
        check: &mut Walking<'s>,
        rows: &[Row],
        numbers: &[Option<ConstructorNumber>],
        place: usize,
        offer: Offer<'_>,
    ) -> Stopping<BranchPart> {
        let held = Self::held(rows, numbers, offer.arm);
        let (inner, names) = match offer.arm {
            Arm::Constructor(number) => {
                self.enter_fields(check, &held, place, number, offer.fields)?
            }
            Arm::Default | Arm::Motive | Arm::Respects => (held, Vec::new()),
        };
        // The hypotheses are names of the scope the source cannot write.
        for hypothesis in offer.hypotheses {
            check.state.enter(None, *hypothesis);
        }
        // The default branch makes the use the `match` made of the
        // scrutinee: a row there that names it takes it from the rule,
        // and a scrutinee that is a path of a local is mentioned where the
        // name stands, as the term will be walked there. What the rule
        // hands back logs no use (`Typing::given_back`), so a path read
        // there is used by its mention.
        let path = match place {
            0 => self.mentioned_again(check, place)?,
            _ => None,
        };
        let root = match (self.places[place], offer.given_back) {
            (
                Place {
                    value: Value::Local(local),
                    ..
                },
                Some(_),
            ) if check.state.locals().contains_key(&local) => {
                Some((self.root.take(), self.root_is))
            }
            (
                Place {
                    at: Stands::Root, ..
                },
                Some(given_back),
            ) if path.is_some() && self.address.is_none() => {
                check.given_up(given_back);
                Some((self.root.take(), self.root_is))
            }
            // A name of a `match` on an address names the address: the
            // value in the cell is no use of anything.
            (
                Place {
                    at: Stands::Root, ..
                },
                Some(given_back),
            ) if self.address.is_some() => {
                check.given_up(given_back);
                None
            }
            (
                Place {
                    at: Stands::Root, ..
                },
                Some(given_back),
            ) => {
                let held = self.root.replace(given_back);
                Some((held, std::mem::replace(&mut self.root_is, Root::HandedBack)))
            }
            _ => None,
        };
        let expected = offer.expected;
        let dead = u32::from(offer.dead);
        self.dead += dead;
        check.enter_unreached(dead);
        let ends = self.ends(check);
        let body = luminus_checker_tokens::in_front::body(check, (expected, ends), |check| {
            check.nested(|check| self.value(check, inner, expected))
        });
        check.leave_unreached(dead);
        self.dead -= dead;
        if let Some((root, root_is)) = root {
            self.root = root;
            self.root_is = root_is;
        }
        Ok(BranchPart { names, body: body? })
    }

    /// The row taken: each name it bound that is not the name of its
    /// place already is a statement in front of its body, or, on the path
    /// that goes on, of the rest of the block.
    fn leaf<'s>(
        &mut self,
        check: &mut Walking<'s>,
        row: &Row,
        toward: Toward,
    ) -> Stopping<Option<Typed>> {
        if self.untaken && row.names.iter().all(|(_, place)| *place != 0) {
            // No row looks at the scrutinee: it is still a statement of
            // what is written, with no name.
            self.untaken = false;
            self.bind_place(check, 0, None)?.ok_or(Wrong::malformed())?;
        }
        let expected = match toward {
            Toward::Value(expected) => expected,
            Toward::Rest if row.gives == Gives::Rest => {
                let node = self.node;
                self.name_places(check, row, node)?;
                return Ok(None);
            }
            Toward::Rest => return Err(Wrong::malformed().into()),
        };
        let typed = match row.gives {
            Gives::Body(body) => match self.joins.get(&body) {
                // A body several leaves take is its join point, called
                // where the leaf is code and gives the type it gives.
                Some(join) if self.dead == 0 && join.gives == expected.type_() => {
                    let (local, names, carried) =
                        (join.local, join.names.clone(), join.carried.clone());
                    self.called(check, row, body, (local, &names, &carried), expected)
                }
                _ => {
                    self.name_places(check, row, body)?;
                    // A branch ends what the `match` ends.
                    if let Some(ends) = self.ends(check) {
                        crate::writes::hand_on(check, body, ends);
                    }
                    match self.block {
                        // A branch after `else` gives the value of the
                        // block around it (`paths.rs`).
                        Some(around) => crate::paths::path_end::leave(
                            check,
                            body,
                            Some(body),
                            crate::paths::path_end::Leaves::Around(around),
                            Some(expected),
                        ),
                        None => check_against(check, body, expected),
                    }
                }
            },
            // A side of a binding goes on with the rest of the block, the
            // label it calls.
            Gives::Rest => {
                let Some(join) = &self.rest else {
                    return Err(Wrong::malformed().into());
                };
                let (local, names, carried) =
                    (join.local, join.names.clone(), join.carried.clone());
                let node = self.node;
                self.called(check, row, node, (local, &names, &carried), expected)
            }
        };
        typed.map(Some)
    }

    /// A call of the join point of a row's body, with the place each name
    /// of the row takes and the current value of each value used once it
    /// is given.
    fn called<'s>(
        &mut self,
        check: &mut Walking<'s>,
        row: &Row,
        body: Node,
        (local, names, carried): (luminus_rules::Local, &[String], &[luminus_rules::Local]),
        expected: Expected,
    ) -> Stopping<Typed> {
        let statement = check.state.statement();
        let mut operands: Vec<Operand> = Vec::new();
        for name in names {
            let Some(&(_, place)) = row
                .names
                .iter()
                .find(|(bound, _)| statement.text(*bound) == name)
            else {
                return Err(Wrong::malformed().into());
            };
            let part = luminus_rules::Typing::part_apart(check, |check| self.placed(check, place))?;
            operands.push(Operand::Walked { node: body, part });
        }
        for &origin in carried {
            let part = crate::loops::handed::current_standing(check, origin)?;
            operands.push(Operand::Walked { node: body, part });
        }
        stand_at(check, at_node(body));
        let subject = check.subject();
        let function = check.variable(Fresh::NEW, local)?;
        // The facts of the path, which the call leaves out, are proved
        // here, where the hypotheses of the path are in scope.
        let called = crate::statement_end::ends::ended(check, |check| {
            call_with(check, body, function, subject, operands, None)
        })?;
        luminus_checker_tokens::checked::checked(check, body, called, expected)
    }

    /// What each body of the rows, and the rest, is reached by, where one
    /// may be reached on several paths: the tree is first walked as it
    /// will be written, asking which constructor fits at each split and
    /// writing nothing (`reach`), so the count of the leaves that take
    /// each is exact. Time: the splits once more, which costs the
    /// patterns.
    fn reached_where_shared(
        &mut self,
        check: &mut Walking<'_>,
        rows: &[Row],
    ) -> Stopping<Map<Gives, Reached>> {
        if rows.len() < 2 && !has_alternatives(check, rows) {
            return Ok(Map::default());
        }
        self.reached(check, rows)
    }

    /// The bodies of `reached` that more than one leaf takes, in the order
    /// they are written.
    fn taken_twice(reached: Map<Gives, Reached>) -> Vec<(Node, Reached)> {
        let mut shared: Vec<(Node, Reached)> = reached
            .into_iter()
            .filter_map(|(gives, reached)| match gives {
                Gives::Body(body) if reached.live > 1 => Some((body, reached)),
                Gives::Body(_) | Gives::Rest => None,
            })
            .collect();
        shared.sort_by_key(|(body, _)| body.index());
        shared
    }

    /// Binds the join point of each body several leaves take in front of
    /// the statement of `writing`, for the leaves to call.
    fn join_rows<'s>(
        &mut self,
        check: &mut Walking<'s>,
        writing: &mut Writing<'s>,
        (rows, shared): (&[Row], Vec<(Node, Reached)>),
        expected: Expected,
    ) -> Stopping<()> {
        // A join point's type is written before its body is walked: where
        // the ends meet and the meeting is not decided, its result is an
        // unknown under its binders that the meeting solves.
        let ends = self.ends(check);
        let meeting = ends
            .and_then(|ends| check.frames.get::<crate::writes::Ends>(ends).meeting())
            .filter(|&meeting| !crate::meetings::decision::is_decided(check, meeting));
        for (body, reached) in shared {
            // The body ends what the `match` ends, walked once in its join
            // point.
            if let Some(ends) = ends {
                crate::writes::hand_on(check, body, ends);
            }
            let facts = self.facts(check, rows, body)?;
            let join = Self::join_row(
                check,
                writing,
                body,
                (&reached.names, &facts),
                (expected, meeting),
            )?;
            self.joins.insert(body, join);
        }
        Ok(())
    }

    /// What a body several leaves take has on each path: that the
    /// scrutinee is none of the rows before its own made only of
    /// constructors (`language/syntax.md`, Rows), each `Not(Equal(
    /// scrutinee, row))`. Each is a binder of its join point that the
    /// checker finds (`= _`), so each leaf that calls it proves it where
    /// it stands, from the hypotheses of its path. None in a file that
    /// knows no `Equal` or `Empty`. O(the rows before it and their
    /// patterns).
    fn facts(&mut self, check: &mut Walking<'_>, rows: &[Row], body: Node) -> Stopping<Vec<Value>> {
        let Some(own) = rows.iter().position(|row| row.gives == Gives::Body(body)) else {
            return Ok(Vec::new());
        };
        for name in [
            luminus_names::role_table::Role::Equal,
            luminus_names::role_table::Role::Empty,
        ] {
            if !luminus_checker_asking::library::role_in_scope(check, name) {
                return Ok(Vec::new());
            }
        }
        let Place { type_, value, .. } = self.places[0];
        let mut facts = Vec::new();
        for row in &rows[..own] {
            let [
                Test {
                    place: 0, pattern, ..
                },
            ] = row.tests[..]
            else {
                continue;
            };
            let Some(of_row) = pattern_value(check, pattern, type_)? else {
                continue;
            };
            facts.push(difference(check, self.node, [type_, value, of_row])?);
        }
        Ok(facts)
    }

    /// The join point of a body several leaves take, bound in front of
    /// the statement in work before the tree is written
    /// (`language/syntax.md`, Rows; `luminus_rules`, `join.rs`): its
    /// binders are the names of the row, then the values used once around
    /// it that the body names, and its body is written once, with its
    /// names as variables. Termination reads each binder as the least of
    /// what the leaves give it. Where no sequence stands to take the
    /// statement, no join point is bound and the body is written at each
    /// leaf.
    // tidy(decides write_in_front): the join point of a body several leaves take, which hands in no
    // part
    fn join_row<'s>(
        check: &mut Walking<'s>,
        writing: &mut Writing<'s>,
        body: Node,
        (names, facts): (&[Named], &[Value]),
        (expected, meeting): (Expected, Option<usize>),
    ) -> Stopping<Join> {
        let statement = check.state.statement();
        let texts: Vec<&str> = names
            .iter()
            .map(|(name, _, _)| statement.text(*name))
            .collect();
        let carried = crate::loops::handed::carried(check, body, &texts)?;
        let at = writing.statement.clone();
        let local =
            luminus_checker_tokens::in_front::write_in_front(check, at, (), |check, ()| {
                Self::join_in(
                    check,
                    writing,
                    body,
                    (names, &texts, &carried, facts),
                    (expected, meeting),
                )
            })?;
        Ok(Join {
            local,
            names: texts.iter().map(|text| (*text).to_owned()).collect(),
            carried: carried.iter().map(|handed| handed.origin).collect(),
            gives: expected.type_(),
        })
    }

    fn join_in<'s>(
        check: &mut Walking<'s>,
        writing: &mut Writing<'s>,
        body: Node,
        (names, texts, carried, facts): JoinBinders<'_, 's>,
        (expected, meeting): (Expected, Option<usize>),
    ) -> Stopping<luminus_rules::Local> {
        let kind = check.position_here().kind();
        let cells: Vec<Name> = names.iter().map(|&(name, _, _)| name).collect();
        let all: Vec<Option<&'s str>> = texts
            .iter()
            .map(|text| Some(*text))
            .chain(carried.iter().map(|handed| handed.name))
            .collect();
        writing.reserve(check, 1);
        let declaring = check.join_begins(Fresh::NEW, None);
        let signature = Self::join_signature(
            check,
            (kind, body),
            (names, carried, facts),
            (expected, true, meeting),
        )?;
        let (binding, awaited) = declaring.answer(check, &mut writing.sequence, signature)?;
        // A join point that carries no value used once carries no token:
        // nothing crosses the ends of the `match`.
        if let Some(meeting) = meeting {
            let join = binding.expected().type_();
            crate::meetings::decided_early::decided_unless_carried(check, body, meeting, join)?;
        }
        check.state.enter(None, binding.name());
        let level = luminus_checker_asking::heads::WriterLevel::now(check);
        let rebinding = luminus_checker_asking::heads::Rebinding::standing_for(Self::stood_for(
            check, names, carried,
        )?);
        let function = luminus_checker_asking::function_drivers::function_driven(
            check,
            (binding.expected(), Some(awaited)),
            Some(kind),
            all.len() + facts.len(),
            |check, position| {
                all.get(position)
                    .copied()
                    .flatten()
                    .map(|name| check.rules.name(name))
            },
            |check, position, local, mark| {
                let name = all.get(position).copied().flatten();
                match position
                    .checked_sub(texts.len())
                    .and_then(|at| carried.get(at))
                {
                    Some(handed) => {
                        check
                            .state
                            .enter_standing_for(name, local, mark, handed.origin);
                    }
                    None => check.state.enter_marked(name, local, mark),
                }
            },
            // The body reads the binders in place of the locals they stand
            // for, as a loop's does. Each name of the row that has a cell
            // gets it there, as at a leaf (`name_places`).
            |check, _, asked| {
                let ends = crate::writes::ends_at(check, body);
                crate::writes::under_binders(check, (&rebinding, level), |check| {
                    luminus_checker_tokens::in_front::body(check, (asked, ends), |check| {
                        crate::places::place::binder_cells(check, body, &cells)?;
                        check_against(check, body, asked)
                    })
                })
            },
        );
        let function = function?;
        let name = binding.name();
        crate::loops::join_point::join_ended(
            check,
            &mut writing.sequence,
            binding,
            function,
            Some(&[]),
        )?;
        Ok(name)
    }

    /// The locals the binders of a join point stand for: the place of each
    /// name, where it is a local, then each value carried.
    // tidy(as_it_stands): the value of a place of the rows, as made: the scrutinee, the local a
    // binder bound or a field of one; whether it is a local of the scope is a question of its form
    fn stood_for(
        check: &Walking<'_>,
        names: &[Named],
        carried: &[Handed<'_>],
    ) -> Stopping<Vec<Option<luminus_rules::Local>>> {
        let mut stands_for = Vec::with_capacity(names.len() + carried.len());
        for &(_, _, value) in names {
            stands_for.push(value.as_it_stands().local());
        }
        for &handed in carried {
            stands_for.push(Some(luminus_checker_asking::heads::standing(
                check, handed,
            )?));
        }
        Ok(stands_for)
    }

    /// The function type of the join point of a body several leaves take:
    /// the names of its row, at the types their places have on the first
    /// path, then the values used once around it that the body names, to
    /// the type of the `match`, each written over the binders that stand
    /// for what it names. A type of a name that names a place the row does
    /// not name has no binder to be written over: one path has it of its
    /// own (LUS2056).
    fn join_signature<'s>(
        check: &mut Walking<'s>,
        (kind, body): (luminus_rules::terms::Kind, Node),
        (names, carried, facts): (&[Named], &[Handed<'s>], &[Value]),
        (expected, over_binders, meeting): (Expected, bool, Option<usize>),
    ) -> Stopping<Typed> {
        let statement = check.state.statement();
        // Each binder stands for the local of a name's place, or of a
        // value carried: a type is written over the binders before it.
        let stands_for = Self::stood_for(check, names, carried)?;
        let mut given: Vec<(Option<&'s str>, Value, Option<luminus_rules::terms::Class>)> =
            Vec::new();
        for &(name, type_, _) in names {
            given.push((Some(statement.text(name)), type_, None));
        }
        for &handed in carried {
            let local = luminus_checker_asking::heads::standing(check, handed)?;
            let mark = check.state.mark_of_local(local);
            given.push((handed.name, check.local_type(local), mark));
        }
        let level = luminus_checker_asking::heads::WriterLevel::now(check);
        let naming =
            |open: usize| -> Vec<(luminus_rules::Local, luminus_rules::terms::BinderLevel)> {
                stands_for[..open]
                    .iter()
                    .enumerate()
                    .filter_map(|(position, local)| {
                        local.map(|local| (local, level.after(position).get()))
                    })
                    .collect()
            };
        let typed = luminus_checker_asking::function_drivers::function_type_driven(
            check,
            given.len() + facts.len(),
            Some(kind),
            (None, None),
            |check, position, _| {
                // A fact of the paths, after the names, is no name.
                if let Some(&fact) = position
                    .checked_sub(given.len())
                    .and_then(|at| facts.get(at))
                {
                    let Some(type_) = check
                        .written_typed_naming(fact, &naming(given.len()))
                        .refused_as_none()?
                    else {
                        return Err(paths_disagree(check, body));
                    };
                    return Ok(BinderPart {
                        name: None,
                        mark: None,
                        constant: false,
                        type_,
                    });
                }
                let (name, type_, mark) = given[position];
                let Some(type_) = check
                    .written_typed_naming(type_, &naming(position))
                    .refused_as_none()?
                else {
                    return Err(paths_disagree(check, body));
                };
                let name = name.map(|name| check.rules.name(name));
                Ok::<_, Stop>(BinderPart {
                    name,
                    mark,
                    constant: false,
                    type_,
                })
            },
            |_, position, _, _| {
                Ok(match position < given.len() {
                    true => DefaultPart::Written,
                    false => DefaultPart::Found,
                })
            },
            |check, position, local| {
                let name = given.get(position).and_then(|(name, _, _)| *name);
                check.state.enter(name, local);
            },
            // A join point gives its type over its binders; a label gives
            // the type of its sequence. Where the meeting of the ends is
            // not decided, the join point's is an unknown under its
            // binders, which the meeting solves to what it decides, read
            // over them (`meetings.rs`, `read_under`).
            |check, _| {
                if let Some(meeting) = meeting {
                    let typed =
                        luminus_checker_tokens::checked::unknown_type(check, at_node(body))?;
                    let value = check.value(&typed)?;
                    let inner = check.waits_on(value)?.ok_or(Wrong::malformed())?;
                    let rebinding =
                        luminus_checker_asking::heads::Rebinding::standing_for(stands_for.clone());
                    crate::meetings::decision::read_under(
                        check,
                        meeting,
                        (inner, rebinding),
                        (level, given.len()),
                    );
                    return Ok(typed);
                }
                let naming = if over_binders {
                    naming(given.len())
                } else {
                    Vec::new()
                };
                Ok(check.written_typed_naming(expected.type_(), &naming)?)
            },
        );
        Ok(typed?.0)
    }

    /// What each body of the rows is reached by (`reach`).
    fn reached(&mut self, check: &mut Walking<'_>, rows: &[Row]) -> Stopping<Map<Gives, Reached>> {
        let mut reached = Map::default();
        let places = self.places.len();
        let counted = check.nested(|check| self.reach(check, rows.to_vec(), &mut reached));
        self.places.truncate(places);
        counted?;
        Ok(reached)
    }

    /// The tree walked as `tree` writes it, writing nothing: at each
    /// split the constructors that have rows are asked whether they fit
    /// under the refinement of the path (`Check::probe`), and a branch
    /// for one that does not is no code; the default branch is code where
    /// some other constructor fits. Each leaf that is code counts its
    /// body.
    fn reach(
        &mut self,
        check: &mut Walking<'_>,
        rows: Vec<Row>,
        reached: &mut Map<Gives, Reached>,
    ) -> Stopping<()> {
        let rows = self.read(check, rows)?;
        let (place, pattern) = match rows.first() {
            None => return Ok(()),
            Some(first) => match first.tests.first() {
                Some(test) => (test.place, test.pattern),
                None => {
                    let entry = reached.entry(first.gives).or_insert(Reached {
                        live: 0,
                        names: Vec::new(),
                    });
                    if entry.live == 0 {
                        entry.names = first
                            .names
                            .iter()
                            .map(|&(name, at)| (name, self.places[at].type_, self.places[at].value))
                            .collect();
                    }
                    entry.live += 1;
                    return Ok(());
                }
            },
        };
        let Place { type_, value, .. } = self.places[place];
        match self.kind(check, place, pattern)? {
            Kind::Record => {
                let Some((fields, signs)) = field_signs(check, type_)? else {
                    return Err(Wrong::malformed().into());
                };
                let first = self.places.len();
                let split = self.split(check, &rows, place, &signs, first, |check, pattern| {
                    opens(check, type_, pattern, fields.of_tuple)?;
                    Ok(true)
                })?;
                self.dry_fields(check, type_, value, fields.count)?;
                check.nested(|check| self.reach(check, split, reached))
            }
            Kind::Through(count) => {
                let first = self.places.len();
                self.dry_fields(check, type_, value, count)?;
                let inner = first + count - 1;
                let rows = rows
                    .iter()
                    .map(|row| {
                        let mut row = row.clone();
                        for test in &mut row.tests {
                            if test.place == place {
                                test.place = inner;
                            }
                        }
                        row
                    })
                    .collect();
                check.nested(|check| self.reach(check, rows, reached))
            }
            Kind::Variant(constructors, of) => {
                let (numbers, own, default) = Self::arms(
                    check,
                    &rows,
                    place,
                    None,
                    of,
                    &constructors,
                    self.places[place].type_,
                )?;
                let environment = check.writer().environment_now();
                let places = self.places.len();
                for &number in &own {
                    let asked = (type_, value, number, environment);
                    let Some(counted) =
                        luminus_rules::Typing::probing(check, asked, |check, probe| {
                            let held = Self::held(&rows, &numbers, Arm::Constructor(number));
                            let signs = match check.fields_at(type_, number)? {
                                Some(telescope) => {
                                    let all = check.signature(&telescope)?;
                                    all[telescope.given() as usize..].to_vec()
                                }
                                None => Vec::new(),
                            };
                            let counted = self
                                .split(check, &held, place, &signs, places, |_, _| Ok(true))
                                .and_then(|split| {
                                    for &local in &probe.fields {
                                        let type_ = check.local_type(local);
                                        self.places.push(Place {
                                            at: Stands::Level(u32::MAX),
                                            type_,
                                            value: local.into(),
                                        });
                                    }
                                    check.nested(|check| self.reach(check, split, reached))
                                });
                            self.places.truncate(places);
                            counted
                        })?
                    else {
                        continue;
                    };
                    counted?;
                }
                if !default {
                    return Ok(());
                }
                // The default branch is code where a constructor with no
                // row of its own fits.
                for number in ConstructorNumber::each(constructors.len()) {
                    if own_row(&own, number) {
                        continue;
                    }
                    let asked = (type_, value, number, environment);
                    if luminus_rules::Typing::probing(check, asked, |_, _| ())?.is_some() {
                        let held = Self::held(&rows, &numbers, Arm::Default);
                        return check.nested(|check| self.reach(check, held, reached));
                    }
                }
                Ok(())
            }
        }
    }

    /// The places of the fields of a value of a record, a tuple type or
    /// some value of a type, for a walk that writes nothing.
    fn dry_fields(
        &mut self,
        check: &mut Walking<'_>,
        type_: Value,
        value: Value,
        count: usize,
    ) -> Stopping<()> {
        for field in 0..count as u32 {
            let (_, field_type) = check.field_type(type_, value, field)?;
            let field_value = check.field_of(value, field)?;
            self.places.push(Place {
                at: Stands::Level(u32::MAX),
                type_: field_type,
                value: field_value,
            });
        }
        Ok(())
    }

    /// A binding whose pattern has sides, `p | q = e; rest`, or with
    /// `else`, which is `match e { p | q { rest } ... }`
    /// (`language/syntax.md`, Patterns in a binding): the rest of the
    /// block is a label bound in front of the statement, whose parameters
    /// are the names the sides bind, at their types on the first side,
    /// and the values used once that the rest reads; its entry is the
    /// `match`, whose sides call it and whose other branches give the
    /// value of the block. So the rest is read once and the block stays
    /// flat, as after a part that jumps (`labels.rs`, `label`). `names` is
    /// what the rest is given, from the walk of the tree that counted its
    /// leaves (`written`).
    // tidy(decides write_in_front): the label the sides of a binding call, whose entry is walked
    // inside, which hands in no part
    fn sides<'s>(
        &mut self,
        check: &mut Walking<'s>,
        writing: &mut Writing<'s>,
        names: Vec<Named>,
        rows: Vec<Row>,
    ) -> Stopping<()> {
        let pattern = rows
            .first()
            .and_then(|row| row.tests.first())
            .map_or(self.node, |test| test.pattern);
        let statement = check.state.statement();
        let texts: Vec<&'s str> = names
            .iter()
            .map(|(name, _, _)| statement.text(*name))
            .collect();
        let carried = crate::loops::handed::used_once_in_rest(check, self.node, &texts)?;
        let all: Vec<Option<&'s str>> = texts
            .iter()
            .map(|text| Some(*text))
            .chain(carried.iter().map(|handed| handed.name))
            .collect();
        let kind = check.position_here().kind();
        let node = self.node;
        // The label gives the type of the block, which it reads before the
        // ends of the part the block ends are walked: their meeting is
        // decided first (`meetings.rs`).
        crate::meetings::decided_early::decided_before(check, node, writing.ends)?;
        let expected = check.sequence_type(&mut writing.sequence)?;
        let mut bound = Vec::with_capacity(all.len());
        // The entry takes the subject the statement entered, so the label
        // stands in front from inside it.
        let at = check.statement_depth();
        let made = luminus_checker_tokens::in_front::write_in_front(check, at, (), |check, ()| {
            writing.reserve(check, all.len() + 1);
            let binding =
                crate::paths::labels::label_bound(check, &mut writing.sequence, |check| {
                    Self::join_signature(
                        check,
                        (kind, node),
                        (&names, &carried, &[]),
                        (expected, false, None),
                    )
                })?;
            check.state.enter(None, binding.name());
            self.rest = Some(Join {
                local: binding.name(),
                names: texts.iter().map(|text| (*text).to_owned()).collect(),
                carried: carried.iter().map(|handed| handed.origin).collect(),
                gives: expected.type_(),
            });
            let ends = self.ends(check);
            let entry = luminus_checker_tokens::in_front::body(check, (expected, ends), |check| {
                self.value(check, rows, expected)
            });
            self.rest = None;
            // The parameters are the names of the pattern, bound where it
            // is written.
            stand_at(check, at_node(pattern));
            let parameters = crate::paths::labels::label_ended(
                check,
                &mut writing.sequence,
                binding,
                entry?,
                &all,
            )?;
            bound.extend(all.iter().copied().zip(parameters));
            Ok::<_, Stop>(())
        });
        made?;
        // The parameters are names of the sequence from here on.
        for (position, (name, local)) in bound.into_iter().enumerate() {
            match position.checked_sub(texts.len()) {
                Some(at) => writing.entered_standing_for(check, name, local, carried[at].origin),
                None => {
                    writing.entered(check, name, local);
                }
            }
        }
        Ok(())
    }

    /// The error of the one constructor of a record, or of a tuple type,
    /// at a place no row takes: named by the type of the place.
    fn record_has_no_branch(&self, check: &mut Walking<'_>, place: usize) -> Stop {
        let type_ = luminus_checker_report::printer::printed(check, self.places[place].type_);
        check.state.error_found_by(
            Code::ConstructorHasNoBranch,
            self.section,
            at_node(self.node),
            Message::new("the constructor of `{type}` has no branch").with("type", text(&type_)),
        )
    }

    /// The error of a constructor that fits a place and has no row: the
    /// value no row takes, written as a pattern on the scrutinee
    /// (`language/syntax.md`, Rows). The pattern names the constructor at
    /// its place and, around it, how each place on the way from the
    /// scrutinee was taken apart, the fields beside it left out: what
    /// `rustc_pattern_analysis` builds as a witness by undoing each
    /// specialization (`usefulness.rs`, `WitnessStack::apply_constructor`).
    /// O(the splits on the way).
    fn no_branch(&self, check: &mut Walking<'_>, place: usize, name: Option<&str>) -> Stop {
        // The constructor of a record, which only a `match` with no row
        // looks at, is named by its type.
        if name.is_none() && !self.from.contains_key(&place) {
            return self.record_has_no_branch(check, place);
        }
        let mut pattern = match name {
            Some(name) => format!(".{name}"),
            None => ".()".to_owned(),
        };
        let mut at = place;
        while let Some((parent, _)) = self.from.get(&at) {
            // The fields of the parent that are on the way, or that a
            // split around this one took by a constructor, in order.
            let mut fields: Vec<(usize, String)> = Vec::new();
            for (&child, (of, field)) in &self.from {
                if of != parent || child >= self.places.len() {
                    continue;
                }
                let written = match self.taken.get(&child) {
                    _ if child == at => pattern.clone(),
                    Some(Taken::Constructor(Some(name))) => format!(".{name}"),
                    _ => continue,
                };
                fields.push((
                    child,
                    match field {
                        Some(field) => format!("{field} = {written}"),
                        None => written,
                    },
                ));
            }
            fields.sort_unstable();
            let inner = fields
                .into_iter()
                .map(|(_, field)| field)
                .collect::<Vec<_>>()
                .join(", ");
            pattern = match self.taken.get(parent) {
                Some(Taken::Constructor(Some(name))) => format!(".{name}({inner})"),
                Some(Taken::Constructor(None) | Taken::Record) => format!(".({inner})"),
                Some(Taken::Tuple) => format!("({inner})"),
                Some(Taken::Through) | None => pattern,
            };
            at = *parent;
        }
        check.state.error_found_by(
            Code::ConstructorHasNoBranch,
            self.section,
            at_node(self.node),
            Message::new("no row takes a value of `{pattern}`: add a branch for it")
                .with("pattern", text(&pattern)),
        )
    }

    /// Binds the names of a row to their places, in the sequence the path
    /// writes into, and gives each that has one its cell (`places.rs`,
    /// `binder_cells`), at `at`: the one place a name a row binds gets
    /// both, whether its leaf is a body or the rest of the block.
    fn name_places<'s>(&mut self, check: &mut Walking<'s>, row: &Row, at: Node) -> Stopping<()> {
        let statement = check.state.statement();
        for &(name, place) in &row.names {
            let written = statement.text(name);
            // A field bound under this name is the name already.
            if let Stands::Level(level) = self.places[place].at
                && check
                    .state
                    .find_depth(written)
                    .is_some_and(|found| found as u32 == level)
            {
                continue;
            }
            stand_at(check, at_name(name));
            self.bind_place(check, place, Some(name))?
                .ok_or(Wrong::malformed())?;
        }
        let names: Vec<Name> = row.names.iter().map(|&(name, _)| name).collect();
        crate::places::place::binder_cells(check, at, &names)
    }

    /// A split on the path of the row that goes on, as a statement of
    /// the block's sequence: the constructor of that row goes on with the
    /// block, its fields and hypotheses names of the sequence from here
    /// on, and the other rows are the branches of the statement, each
    /// giving the value of the block. The answer is the rows of the
    /// constructor that goes on, each testing the fields where it tested
    /// the place.
    fn taken_on<'s>(
        &mut self,
        check: &mut Walking<'s>,
        writing: &mut Writing<'s>,
        rows: &[Row],
        (place, pattern): (usize, Node),
        (constructors, of): (&[Constructor], Option<usize>),
    ) -> Stopping<Vec<Row>> {
        let (all, _, _) = Self::arms(
            check,
            rows,
            place,
            None,
            of,
            constructors,
            self.places[place].type_,
        )?;
        let Some(taken) = all[0] else {
            return Err(Wrong::malformed().into());
        };
        let others = &rows[1..];
        let (numbers, own, default) = Self::arms(
            check,
            others,
            place,
            Some(taken),
            of,
            constructors,
            self.places[place].type_,
        )?;
        let Place { type_, value, .. } = self.places[place];
        let (typed, subject) = self.mention(check, place)?;
        let depth = check.state.scope().len();
        let abstracted = self.abstracted(check, place)?;
        let node = self.node;
        let places = self.places.len();
        let signs = match check.fields_at(type_, taken)? {
            Some(telescope) => {
                let all = check.signature(&telescope)?;
                all[telescope.given() as usize..].to_vec()
            }
            None => Vec::new(),
        };
        // The fields are names of the sequence, and the
        // hypotheses after them, which have no name.
        let first = self.places.len();
        let held = Self::held(rows, &all, Arm::Constructor(taken));
        let split = self.split(check, &held, place, &signs, first, |_, _| Ok(true))?;
        let names = Self::field_names(check, &split, first, signs.len());
        let mut written = Vec::with_capacity(names.len());
        for name in &names {
            written.push(writing.written(check, *name)?);
        }
        let interned: Vec<Option<luminus_rules::terms::Name>> = written
            .iter()
            .map(|written| written.map(|written| check.rules.name(written)))
            .collect();
        stand_at(check, at_node(self.blamed(place, pattern)));
        let asking = check.take_statement(&writing.sequence, typed, subject, taken, own, default);
        let asking = self.answered(check, place, constructors, asking)?;
        let motive = motive_read_off(check, asking.expected(), value, asking.inside(), abstracted)?;
        let step = match asking.answer(check, motive)? {
            Next::Step(step) => step,
            Next::Waits(waiting) => {
                let step = luminus_checker_asking::unify::answered(check, *waiting)?;
                self.answered(check, place, constructors, step)?
            }
        };
        let arms = Arms {
            rows: others,
            numbers: &numbers,
            place,
            constructors,
            names_taken: false,
            depth,
            places,
        };
        let rest = self.split_driven(check, step, &arms)?;
        let step = rest.bind(check, &mut writing.sequence, interned);
        let mut step = self.answered(check, place, constructors, step)?;
        let mut bindings = loop {
            step = match step {
                RestStep::AsksHypothesis(asking) => {
                    let stated = stated(check, node, &asking.hypothesis())?;
                    asking.answer(check, &mut writing.sequence, stated)?
                }
                RestStep::Bound(bound) => break bound,
            }
        };
        // What the statement learned holds for the rest of
        // the block.
        let hypotheses = bindings.split_off(signs.len());
        self.taken.insert(
            place,
            Taken::Constructor(
                taken
                    .item(constructors)
                    .and_then(|constructor| constructor.name.clone()),
            ),
        );
        for ((binding, written), sign) in bindings.into_iter().zip(written).zip(&signs) {
            let level = writing.entered(check, written, binding);
            let type_ = check.local_type(binding);
            self.from
                .insert(self.places.len(), (place, sign.name.clone()));
            self.places.push(Place {
                at: Stands::Level(level),
                type_,
                value: binding.into(),
            });
        }
        for hypothesis in hypotheses {
            writing.entered(check, None, hypothesis);
        }
        Ok(split)
    }
}

/// What the driver of a split reads of the rows around it: the rows its
/// branches hold, the constructor each names, the place taken apart and
/// its constructors, whether the rows of a branch are told which
/// constructor took the place, and the depth of the scope and the places
/// to come back to after each branch.
struct Arms<'r> {
    rows: &'r [Row],
    numbers: &'r [Option<ConstructorNumber>],
    place: usize,
    constructors: &'r [Constructor],
    names_taken: bool,
    depth: usize,
    places: usize,
}

/// Whether the rows split the scrutinee, and so read its type: a row
/// tests a constructor or a tuple on it, through the sides of an
/// or-pattern, or there is no row, and a `match` with none looks at it
/// still. Rows that only name it read nothing of it, as a binding by a
/// name does not. `rest` is the pattern of a binding. O(the heads of the
/// patterns).
pub(crate) fn splits(statement: Statement<'_>, branches: &[Branch], rest: Option<Node>) -> bool {
    if branches.is_empty() && rest.is_none() {
        return true;
    }
    let mut work: Vec<Node> = rest
        .into_iter()
        .chain(branches.iter().map(|branch| branch.pattern))
        .collect();
    while let Some(pattern) = work.pop() {
        match statement.pattern(pattern) {
            Pattern::Apart { .. } | Pattern::Error => return true,
            Pattern::Alternatives { .. } | Pattern::Binder { .. } => {
                work.extend(statement.pattern_parts(pattern));
            }
        }
    }
    false
}

/// The unknown the split of a scrutinee waits on, where it reads one: a
/// split reads the type of the scrutinee, and one that takes it apart by
/// its constructors asks each whether it fits the value (`fits_wait`),
/// which reads its head. Rows that split nothing read neither. A `match`
/// keeps its step on the unknown (`expression.rs`, `match_on`); a
/// binding by a pattern, whose rest of the block reads what it takes
/// apart, reads it where its statement ends (`statements.rs`). `rest` is
/// the pattern of a binding. O(what `fits_wait` costs).
pub(crate) fn split_waits(
    check: &mut Walking<'_>,
    type_: Value,
    value: Value,
    branches: &[Branch],
    rest: Option<Node>,
) -> Stopping<Option<luminus_rules::terms::Unknown>> {
    if !splits(check.state.statement(), branches, rest) {
        return Ok(None);
    }
    if let Some(on) = check.waits_on(type_)? {
        return Ok(Some(on));
    }
    if opened_by_fields(check, type_)? {
        return Ok(None);
    }
    if let Some(on) = check.waits_on(value)? {
        return Ok(Some(on));
    }
    let patterns: Vec<Node> = rest
        .into_iter()
        .chain(branches.iter().map(|branch| branch.pattern))
        .collect();
    fits_wait(check, type_, value, &patterns)
}

/// The unknown the rule of a `match` meets as it fits the constructors
/// it fits to the value, where one stops it: the rule unifies the indices
/// of each and the value with it (`luminus_rules`, `matching.rs`,
/// `enter_constructor`), which reads past the heads `match_on` asks, so
/// the walk asks the same before the rule begins, by the probe whoever
/// writes a split asks (`Check::probe`), and the `match` waits on what
/// it meets. The constructors the rule fits are those the rows name, and
/// every one where no row tests nothing at the scrutinee. O(those
/// constructors), each one unification.
// tidy(waits refusal_stuck): the unknown a probe of a constructor meets is the answer of the
// question the walk asks before the rule of a `match`, which then waits on it
fn fits_wait(
    check: &mut Walking<'_>,
    type_: Value,
    value: Value,
    patterns: &[Node],
) -> Stopping<Option<luminus_rules::terms::Unknown>> {
    let stands = luminus_checker_asking::shapes::Stands::AsItStands;
    let Some((asked, _)) = luminus_checker_asking::shapes::called(check, stands, type_)? else {
        return Ok(None);
    };
    let Some(constructors) = check.state.constructors(asked.block, asked.member) else {
        return Ok(None);
    };
    let names: Vec<Option<String>> = constructors
        .iter()
        .map(|constructor| constructor.name.clone())
        .collect();
    let statement = check.state.statement();
    let mut every = patterns.is_empty();
    let mut named = Vec::new();
    for &pattern in patterns {
        match statement.pattern(pattern) {
            Pattern::Apart {
                head: Head::Constructor(Some(name)),
                ..
            } => {
                let name = statement.text(name);
                if let Some(at) = names.iter().position(|of| of.as_deref() == Some(name)) {
                    named.push(at);
                }
            }
            // A row that tests nothing here leaves every other
            // constructor to its default branch, which the rule fits.
            Pattern::Binder { .. } => every = true,
            Pattern::Apart { .. } | Pattern::Alternatives { .. } | Pattern::Error => {}
        }
    }
    let environment = check.writer().environment_now();
    for (at, number) in ConstructorNumber::each(names.len()).enumerate() {
        if !every && !named.contains(&at) {
            continue;
        }
        let asked = (type_, value, number, environment);
        match luminus_rules::Typing::probing(check, asked, |_, _| ()) {
            // This question names the wait, which is its answer.
            Err(luminus_rules::Refusal::Stuck(on)) => return Ok(Some(on)),
            // What the rule refuses it says itself, where it fits.
            Ok(_) | Err(luminus_rules::Refusal::Wrong(_) | luminus_rules::Refusal::Differs(..)) => {
            }
        }
    }
    Ok(None)
}

/// Whether a split of a value of this type opens it by its fields,
/// reading nothing of the value: a record, or a tuple type, that is no
/// equality, which a constructor may take apart (`Rows::kind`).
pub(crate) fn opened_by_fields(check: &mut Walking<'_>, type_: Value) -> Stopping<bool> {
    Ok(field_signs(check, type_)?.is_some() && check.equal_sides(type_)?.is_none())
}

/// Whether a pattern has an or-pattern in it, at any depth. O(the
/// pattern), with a stack of its own.
fn has_sides(check: &Walking<'_>, pattern: Node) -> bool {
    let statement = check.state.statement();
    let mut work = vec![pattern];
    while let Some(pattern) = work.pop() {
        match statement.pattern(pattern) {
            Pattern::Alternatives { .. } => return true,
            Pattern::Apart { .. } | Pattern::Binder { .. } | Pattern::Error => {
                work.extend(statement.pattern_parts(pattern));
            }
        }
    }
    false
}

/// The proof a `match` on a class of a quotient owes, that its branch
/// gives one value for related values (`language/syntax.md`, A `match`
/// on a quotient): a local in scope of that type, or one that gives it
/// at the two values and the proof that they are related, the innermost
/// first, each read as the rule reads it, an `Equal` at its head. The
/// answer is the type proved and the proof as a branch under the three
/// names. O(the scope) comparisons.
// tidy(decides quietly): the proof a match on a class of a quotient owes
fn respected(
    check: &mut Walking<'_>,
    node: Node,
    names: [luminus_rules::Local; 3],
    equation: &Equation,
) -> Stopping<Typed> {
    let goal = equal_of(check, node, equation)?;
    for name in names {
        check.state.enter(None, name);
    }
    // The three names are the innermost of the scope and prove nothing
    // of the branch themselves.
    let outside = check.state.scope().len() - 3;
    for entry in (0..outside).rev() {
        let local = check.state.scope()[entry].local;
        let type_ = check.local_type(local);
        // The rule takes a proof whose type reads as the `Equal` it owes
        // (`luminus_rules`, `matching.rs`, `states_equation`): a local of
        // another type that converts with it is no such proof, and the
        // hole below proves the goal.
        if check.equal_sides(type_)?.is_some() && check.converts_where_it_stands(type_, goal)? {
            return Ok(check.variable(Fresh::NEW, local)?);
        }
        if check.settled_head(type_)?.function_type().is_none() {
            continue;
        }
        let mut telescope = check.telescope(type_)?;
        if telescope.count() != 3 {
            continue;
        }
        let mut fits = true;
        for name in names {
            let (asked, has) = (check.parameter(&telescope)?, check.local_type(name));
            if !check.converts_where_it_stands(asked, has)? {
                fits = false;
                break;
            }
            luminus_checker_asking::unify::give_fitted(check, &mut telescope, name.into())?;
        }
        if !fits {
            continue;
        }
        let result = check.result(&telescope)?;
        if check.equal_sides(result)?.is_some() && check.converts_where_it_stands(result, goal)? {
            let subject = check.subject();
            let function = check.variable(Fresh::NEW, local)?;
            return luminus_checker_tokens::checked::called(
                check,
                function,
                &subject,
                3,
                |check, parameter| {
                    let name = names[parameter.position];
                    Ok(check.variable(Fresh::NEW, name)?)
                },
            );
        }
    }
    // A hole the checker decides, under the two values and the proof
    // that they are related (`language/proofs.md`, Decided equality).
    let owed = || {
        Message::new(
            "a `match` on a class of a quotient that gives data owes a proof that related values give one value: bind one before it, a function of two values and the proof that they are related to the `Equal` of the branch at each, or one the checker decides",
        )
    };
    // What it read waits on an unknown: the hole is left to the stages,
    // which decide it once the unknown is solved, and say what this says
    // where it fails.
    let left = luminus_checker_search::deciders::Failing::Said(
        Code::CannotInfer,
        "syntax.md#application",
        owed(),
    );
    let (answer, _, typed) =
        luminus_checker_search::deciders::hole_quietly(check, goal, at_node(node), Some(left))?;
    match answer {
        luminus_checker_search::deciders::Quietly::Proved(()) => return Ok(typed),
        // A budget passed is no answer: the limit refuses.
        luminus_checker_search::deciders::Quietly::Stopped(budget) => {
            return Err(check.state.error_found_by(
                Code::BudgetPassed,
                "errors.md#limits",
                at_node(node),
                luminus_checker_state::checker::passed("the decision of a hole", budget),
            ));
        }
        luminus_checker_search::deciders::Quietly::Refuted(_)
        | luminus_checker_search::deciders::Quietly::NoAnswer => {}
    }
    Err(check.state.error_found_by(
        Code::CannotInfer,
        "syntax.md#application",
        at_node(node),
        owed(),
    ))
}

/// Checks a pattern that opens a record against its type: a tuple
/// pattern on a tuple, the constructor of the record on a record.
fn opens(check: &mut Walking<'_>, type_: Value, pattern: Node, of_tuple: bool) -> Stopping<()> {
    let statement = check.state.statement();
    let written = match statement.pattern(pattern) {
        Pattern::Apart {
            head: Head::Tuple, ..
        } if of_tuple => return Ok(()),
        Pattern::Apart {
            head: Head::Tuple, ..
        } => {
            return Err(check.state.error_found_by(
                Code::TypeMismatch,
                "syntax.md#application",
                at_node(pattern),
                Message::new("a record is taken apart by its constructor: write `.(...)`"),
            ));
        }
        Pattern::Apart {
            head: Head::Constructor(name),
            ..
        } => name.map(|name| statement.text(name)),
        Pattern::Binder { .. } | Pattern::Alternatives { .. } | Pattern::Error => None,
    };
    let (of, known) = match luminus_checker_asking::shapes::called(
        check,
        luminus_checker_asking::shapes::Stands::AsItStands,
        type_,
    )? {
        Some((mentioned, _)) if !of_tuple => (
            luminus_checker_state::checker::address(mentioned.block),
            check
                .state
                .constructors(mentioned.block, mentioned.member)
                .map(<[Constructor]>::to_vec)
                .unwrap_or_default(),
        ),
        _ => (None, Vec::new()),
    };
    if let Some(constructor) = known
        .iter()
        .find(|constructor| constructor.name.as_deref() == written)
    {
        return check.state.may_write(of, constructor, at_node(pattern));
    }
    Err(unknown_constructor(check, pattern, written, &known, type_))
}

/// Refuses an or-pattern whose sides do not bind the same names.
fn same_names(check: &mut Walking<'_>, pattern: Node, sides: &[Node]) -> Stopping<()> {
    let statement = check.state.statement();
    let names = |side: Node| {
        let mut names = Vec::new();
        let mut work = vec![side];
        while let Some(pattern) = work.pop() {
            let form = statement.pattern(pattern);
            names.extend(form.alias().map(|alias| statement.text(alias)));
            names.extend(form.binder_name().map(|name| statement.text(name)));
            match form {
                // The sides bind the same names, which the first gives.
                Pattern::Alternatives { mut sides, .. } => work.extend(sides.next()),
                Pattern::Binder { .. } | Pattern::Apart { .. } | Pattern::Error => {
                    work.extend(statement.pattern_parts(pattern));
                }
            }
        }
        names.sort_unstable();
        names
    };
    let first = sides.first().map(|side| names(*side));
    if sides.iter().all(|side| Some(names(*side)) == first) {
        return Ok(());
    }
    Err(check.state.error(
        Code::NamesOfPathsDisagree,
        at_node(pattern),
        Message::new("each side of an or-pattern binds the same names"),
    ))
}

/// Whether a row's pattern has sides anywhere: its sides are rows of
/// their own, which may take one body on several paths. O(the nodes of
/// the patterns).
fn has_alternatives(check: &Walking<'_>, rows: &[Row]) -> bool {
    rows.iter()
        .any(|row| row.tests.iter().any(|test| has_sides(check, test.pattern)))
}

/// LUS2056 where the type of a name a row binds names what one path to
/// it has of its own.
fn paths_disagree(check: &mut Walking<'_>, at: Node) -> Stop {
    check.state.error(
        Code::NamesOfPathsDisagree,
        at_node(at),
        Message::new(
            "this body is taken on several paths, and the type of a name its row binds names what one path has of its own: name the parts in each branch",
        ),
    )
}

/// The value a pattern made only of constructors stands for, at a type:
/// a constructor at the values of its fields, by position, or a tuple of
/// them; none for any other pattern, one with a name `as` gives among
/// them. O(the pattern).
fn pattern_value(check: &mut Walking<'_>, pattern: Node, type_: Value) -> Stopping<Option<Value>> {
    let statement = check.state.statement();
    match statement.pattern(pattern) {
        Pattern::Apart {
            head: Head::Constructor(name),
            fields,
            alias: None,
        } => {
            let Some((mentioned, _)) = luminus_checker_asking::shapes::called(
                check,
                luminus_checker_asking::shapes::Stands::AsItStands,
                type_,
            )?
            else {
                return Ok(None);
            };
            let written = name.map(|name| statement.text(name));
            let Some(number) = check
                .state
                .constructors(mentioned.block, mentioned.member)
                .and_then(|known| Constructor::numbered(known, written))
            else {
                return Ok(None);
            };
            let Some(mut record) = check.constructor_fields_of(type_, number)? else {
                return Ok(None);
            };
            for field in fields {
                let entry = statement.entry(field);
                if entry.name.is_some() {
                    return Ok(None);
                }
                let Some(of) = check.next_record_field(&record)? else {
                    return Ok(None);
                };
                match check.nested(|check| pattern_value(check, entry.value, of))? {
                    Some(value) => {
                        luminus_checker_asking::unify::give_record_field(
                            check,
                            &mut record,
                            value,
                        )?;
                    }
                    None => return Ok(None),
                }
            }
            Ok(check.record_value(&record)?)
        }
        Pattern::Apart {
            head: Head::Tuple,
            fields,
            alias: None,
        } => {
            let Some(luminus_rules::Fields {
                telescope: Some(_),
                count,
                ..
            }) = check.fields(type_)?
            else {
                return Ok(None);
            };
            let entries: Vec<_> = fields
                .into_iter()
                .map(|field| statement.entry(field))
                .collect();
            if entries.len() != count || entries.iter().any(|entry| entry.name.is_some()) {
                return Ok(None);
            }
            let mut record = check.tuple_fields(type_)?;
            for entry in entries {
                let Some(of) = check.next_record_field(&record)? else {
                    return Ok(None);
                };
                match check.nested(|check| pattern_value(check, entry.value, of))? {
                    Some(value) => {
                        luminus_checker_asking::unify::give_record_field(
                            check,
                            &mut record,
                            value,
                        )?;
                    }
                    None => return Ok(None),
                }
            }
            Ok(check.record_value(&record)?)
        }
        Pattern::Binder { .. }
        | Pattern::Apart { .. }
        | Pattern::Alternatives { .. }
        | Pattern::Error => Ok(None),
    }
}

/// `function (Equal(left, right)) -> Empty` at a type, written by the
/// rule of a function type.
fn difference(check: &mut Walking<'_>, node: Node, sides: [Value; 3]) -> Stopping<Value> {
    let typed = luminus_checker_asking::function_drivers::function_type_driven(
        check,
        1,
        Some(luminus_rules::terms::Kind::Erased),
        (None, None),
        |check, _, _| {
            let equal =
                luminus_checker_asking::library::equal_of_role(check, at_node(node), sides)?;
            Ok::<_, Stop>(BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check.written_typed(equal)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.state.enter(None, local),
        |check, _| empty(check, node),
    );
    let (typed, _) = typed?;
    Ok(check.value(&typed)?)
}

/// Whether the sorted list of the constructors that have a row of their
/// own holds `number`. O(log of the list).
#[expect(
    clippy::disallowed_methods,
    reason = "the place of a number in a sorted list, which no step gives"
)]
// tidy(drops_error): the place of a constructor in a sorted list, which no step gives
fn own_row(own: &[ConstructorNumber], number: ConstructorNumber) -> bool {
    own.binary_search(&number).is_ok()
}
