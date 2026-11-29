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
//!   each row that tests it tests its fields instead;
//! - otherwise the place is taken apart by a `match` of the core: the
//!   branch of a constructor holds the rows that name it, each testing
//!   its fields, with the rows that test nothing there; and the default
//!   branch holds the rows that test nothing there alone.
//!
//! This is the compilation to decision trees with the default matrix
//! (Maranget, "Compiling pattern matching to good decision trees", 2008,
//! section 3), with the column chosen by the first row (its heuristic
//! `f`; Lean's `Meta/Match`, row-major; Cockx and Abel, "Elaborating
//! dependent (co)pattern matching", 2018, section 5.2). A constructor no
//! row names is never looked at: it goes to the default branch, so a
//! `match` of a few rows over a type of thousands of constructors costs
//! its rows. Whether a constructor with no row needs one is the rules'
//! answer, by the unification of its indices: one that fits and has none
//! is LUS2014.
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
//! A binding by a pattern is the same rows with one that goes on: the
//! pattern of the statement, whose body is the rest of the block. A split
//! on its way is a statement of the sequence that takes the place apart,
//! with the rows after `else` as its other branches, so the block stays
//! flat.
//!
//! Its rows read the type of the value where it stands, so what that type
//! waits on is asked first, at last where it still waits (`stages.rs`,
//! `pattern_asks`). A binding whose pattern has sides is the `match` of
//! its sides, each giving the tuple of the names it bound, and the
//! statement that opens the tuple. With `else`, the rest of the block is a
//! label whose entry is the `match` of its sides and of its other
//! branches, each side calling it (`labels.rs`, `label`). A pattern as a
//! binder of a lambda is a binding of the binder at the head of the body.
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
//! (`expression.rs`, `role_mention`), and a branch that has one in a run
//! that does not play it is LUS1004. A `match` on a class of a quotient that
//! gives data takes for its proof the innermost local that proves it, or
//! that gives it at the two values and the proof that they are related, or
//! else the hole the checker decides under them (`respected`).
//!
//! A constructor a row names is written through `Elaboration::may_write`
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

use luminus_diagnostics::{Code, Message};
use luminus_rules::{
    Arm, BinderPart, BranchPart, DefaultPart, Equation, Exclusion, Expected, Fresh, Hypothesis,
    MatchEnds, Motive, Next, Offer, Refusal, RestStep, Shape, SplitKind, SplitStep, Stated,
    Subject, Typed, Value, Wrong,
};
use luminus_syntax::{Children, Node, Pattern, Token};

use crate::call::{Entries, One, read_entries};
use crate::constructors::unknown_constructor;
use crate::elaboration::{Elab, Elaborator, Stop, Tried, node as at_node, token as at_token};
use crate::expression::{Operand, builds, call_with, check_against, field_signs, stand_at, text};
use crate::front::{self, Front};
use crate::loops::Handed;
use crate::names::Constructor;
use crate::statements::Writing;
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
    /// The tuple of the names the row bound: what each side of an
    /// or-pattern of a binding gives, for the statement to open.
    Names,
}

#[derive(Clone)]
struct Row {
    /// The patterns left to test, in reading order, each on a place.
    tests: Vec<(usize, Node)>,
    /// The names bound so far, each to a place.
    names: Vec<(Token, usize)>,
    gives: Gives,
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
    root: Option<Typed>,
    /// The names an or-pattern of a binding binds, in the order of the
    /// fields of the tuple its sides give: that of the first side taken.
    order: Option<Vec<Token>>,
    /// The place each place is a field of, with the name of the field,
    /// and how each place that was split is taken apart: what the value
    /// no row takes is written from (`witness`).
    from: Map<usize, (usize, Option<String>)>,
    taken: Map<usize, Taken>,
    /// The join point of each body that more than one leaf takes, by the
    /// node of the body (`join_row`).
    joins: Map<Node, Join>,
    /// The label the sides of a binding with `else` call, whose body is
    /// the rest of the block (`sides_with_exits`).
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

/// The join point of a body that several leaves take: its name, the
/// names of the row in the order of its binders, then the locals around
/// it it is handed, by what each stands for (`loops.rs`, `Handed`),
/// which it is given at each call, and the type it gives.
struct Join {
    local: Value,
    names: Vec<String>,
    carried: Vec<luminus_rules::Local>,
    gives: Value,
}

/// A name a row binds, with the type and the value of the place it
/// names.
type Named = (Token, Value, Value);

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

/// The term of a `match`: its rows over its scrutinee, each row a
/// pattern and a body.
pub(crate) fn match_rows<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    scrutinee: Node,
    branches: &[(Node, Node)],
    (root, value): (Typed, Value),
    address: Option<(Value, Value)>,
    expected: Expected,
) -> Elab<Typed> {
    // A part the ends leave different is read back over a scrutinee that
    // is a variable (`meetings.rs`, `read_back`).
    if let Value::Local(variable) = value
        && check.local_value(variable).is_none()
    {
        crate::meetings::over(check, node, variable);
    }
    let mut rows = Rows {
        places: vec![Place {
            at: Stands::Root,
            type_: root.type_(),
            value,
        }],
        node,
        section: "syntax.md#match",
        scrutinee,
        untaken: true,
        root: Some(scrutinee_apart(root)?),
        order: None,
        from: Map::default(),
        taken: Map::default(),
        joins: Map::default(),
        rest: None,
        dead: 0,
        block: None,
        address,
    };
    let written: Vec<Row> = branches
        .iter()
        .map(|&(pattern, body)| Row {
            tests: vec![(0, pattern)],
            names: Vec::new(),
            gives: Gives::Body(body),
        })
        .collect();
    let shared = rows.shared(check, &written)?;
    if !shared.is_empty()
        && let Some(mut writing) = front::take(check)
    {
        let joined = rows.join_rows(check, &mut writing, (&written, shared), expected);
        front::put(check, writing);
        joined?;
    }
    let ends = crate::writes::ends_at(check, node);
    front::body(check, (expected, ends), |check| {
        rows.tree(check, written, expected)
    })
}

/// A binding by a pattern, as statements of the sequence being written:
/// the pattern on a value, and the branches after `else`. `expected` is
/// the type of the block, which each of those branches gives. `section`
/// is that of the rule of the form that binds: a block, or a function.
#[expect(
    clippy::too_many_arguments,
    reason = "the parts of a binding by a pattern"
)]
pub(crate) fn bind_rows<'s>(
    check: &mut Elaborator<'s>,
    writing: &mut Writing<'s>,
    section: &'static str,
    node: Node,
    scrutinee: Node,
    pattern: Node,
    others: &[(Node, Node)],
    (root, value): (Typed, Value),
) -> Elab<()> {
    // The rows read the type of the value here (`stages.rs`, `pattern_asks`).
    crate::stages::pattern_asks(check, root.type_())?;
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
        order: None,
        from: Map::default(),
        taken: Map::default(),
        joins: Map::default(),
        rest: None,
        dead: 0,
        block: Some((writing.depth, writing.ends)),
        address: None,
    };
    let sides = has_sides(check, pattern);
    if sides && others.is_empty() {
        return rows.bind_sides(check, writing, pattern);
    }
    let mut written = vec![Row {
        tests: vec![(0, pattern)],
        names: Vec::new(),
        gives: Gives::Rest,
    }];
    written.extend(others.iter().map(|&(pattern, body)| Row {
        tests: vec![(0, pattern)],
        names: Vec::new(),
        gives: Gives::Body(body),
    }));
    // The tree is walked once as it will be written: what the rest is
    // given, and the branches after `else` several leaves take, each
    // then one join point in front of the binding (`match_rows`).
    let mut reached = match others.is_empty() {
        true => Map::default(),
        false => rows.reached(check, &written)?,
    };
    let rest = reached.remove(&Gives::Rest);
    let shared = Rows::taken_twice(reached);
    if !shared.is_empty() {
        let expected = check.sequence_type(&mut writing.sequence)?;
        rows.join_rows(check, writing, (&written, shared), expected)?;
    }
    match sides {
        true => {
            let names = rest.map(|reached| reached.names).unwrap_or_default();
            rows.sides_with_exits(check, writing, names, written)
        }
        false => rows.statements(check, writing, written),
    }
}

/// The scrutinee, as the rows keep it until a split or a name takes it:
/// walked apart, so that its uses count where it stands then, or where
/// nothing is counted. A part walked in a counted position of its own
/// would leave its uses there, whatever the rows make of it.
fn scrutinee_apart(root: Typed) -> Elab<Typed> {
    root.standing_anywhere()
        .map_err(|_| Wrong::Misplaced.into())
}

impl Rows {
    /// The part in work each branch ends: what the `match` ends, and for a
    /// binding with `else`, what the block around it ends, whose value a
    /// branch after `else` gives (`writes.rs`, `hand_on`).
    fn ends(&self, check: &Elaborator<'_>) -> Option<usize> {
        match self.block {
            Some((_, ends)) => ends,
            None => crate::writes::ends_at(check, self.node),
        }
    }

    /// The term of a place where the walk stands, and the place as a
    /// subject: a name is mentioned there.
    fn mention(&mut self, check: &mut Elaborator<'_>, place: usize) -> Elab<(Typed, Subject)> {
        let Place { at, value, .. } = self.places[place];
        match at {
            Stands::Root => {
                self.untaken = false;
                let subject = check.subject();
                Ok((self.root(check)?, subject))
            }
            Stands::Level(_) => {
                let subject = check.subject();
                let Value::Local(local) = value else {
                    return Err(Wrong::Malformed.into());
                };
                Ok((check.variable(Fresh::NEW, local)?, subject))
            }
        }
    }

    /// The statement that opens a place, by its rule: a name for each
    /// field, those `names` gives named. The answer is the level and the
    /// binding of each name.
    fn opened<'s>(
        check: &mut Elaborator<'s>,
        writing: &mut Writing<'s>,
        value: Typed,
        subject: &Subject,
        names: &[Option<Token>],
    ) -> Elab<Vec<(u32, Value)>> {
        let mut written = Vec::with_capacity(names.len());
        for name in names {
            written.push(writing.written(check, *name)?);
        }
        let interned: Vec<Option<luminus_rules::terms::Name>> = written
            .iter()
            .map(|written| written.map(|written| check.check.name(written)))
            .collect();
        // A proof is opened where its sequence reads its type, which a
        // meeting of the ends gives once decided (`meetings.rs`).
        if writing.ends.is_some() && check.reads_motive(value.type_())? {
            let node = check.elaboration.statement.root();
            crate::meetings::decided_before(check, node, writing.ends)?;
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
    fn placed(&mut self, check: &mut Elaborator<'_>, place: usize) -> Elab<Typed> {
        let Place { at, value, .. } = self.places[place];
        match (at, value) {
            (Stands::Root, _) if let Some((address, _)) = self.address => {
                Ok(check.written_typed(address)?)
            }
            (Stands::Root, _) => self.root(check),
            (Stands::Level(_), Value::Local(local)) => Ok(check.variable(Fresh::NEW, local)?),
            (Stands::Level(_), _) => Err(Wrong::Malformed.into()),
        }
    }

    /// A statement that binds a place to a name, or to none, by the rule
    /// of a binding: the value stands where the name holds it, and the
    /// scrutinee, walked apart, is counted there.
    fn bind_place<'s>(
        &mut self,
        check: &mut Elaborator<'s>,
        writing: &mut Writing<'s>,
        place: usize,
        name: Option<Token>,
    ) -> Elab<()> {
        let Place { at, type_, value } = self.places[place];
        let type_ = match (at, self.address) {
            (Stands::Root, Some((_, pointer))) => pointer,
            _ => type_,
        };
        // A name of a value held `tracked` or `ghost` holds it so, where
        // its class alone would not: a `ghost type` is read by its fields
        // under `tracked` (`language/theory.md`, The class), and a value
        // out of the program, as a `ghost` scrutinee a default branch is
        // handed back, is named out of it.
        let mark = match value {
            Value::Local(local) => {
                let held = check.held_local(local)?;
                let alone = check.held(None, type_, luminus_rules::Held::Linear)?;
                match held {
                    luminus_rules::Held::Tracked if alone != held => {
                        Some(luminus_rules::terms::Class::Tracked)
                    }
                    luminus_rules::Held::Ghost if alone != held => {
                        Some(luminus_rules::terms::Class::Ghost)
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        writing.bind_place(check, |check| self.placed(check, place), type_, mark, name)?;
        Ok(())
    }

    /// The scrutinee where a split or a name takes it. A scrutinee that
    /// is a variable is mentioned by its rule at each, and one that
    /// stood where nothing is counted stands again; any other is taken
    /// once.
    fn root(&mut self, check: &mut Elaborator<'_>) -> Elab<Typed> {
        if let Value::Local(local) = self.places[0].value
            && check.elaboration.locals.contains_key(&local)
            && self.root.is_none()
        {
            return Ok(check.variable(Fresh::NEW, local)?);
        }
        let root = self.root.take().ok_or(Wrong::Misplaced)?;
        self.root = check.again(&root).ok();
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
    fn kind(&self, check: &mut Elaborator<'_>, place: usize, pattern: Node) -> Elab<Kind> {
        let type_ = self.places[place].type_;
        let statement = check.elaboration.statement;
        if !matches!(statement.pattern(pattern), Pattern::Tuple { .. })
            && let Some(count) = crate::some::fields(check, type_)?
        {
            return Ok(Kind::Through(count));
        }
        // A proof of an equality is taken apart by its one constructor
        // where the pattern names it, and by the fields of what the
        // equality stands for otherwise.
        let by_constructor = matches!(statement.pattern(pattern), Pattern::Constructor { .. })
            && check.equal_sides(type_)?.is_some();
        if !by_constructor && field_signs(check, type_)?.is_some() {
            return Ok(Kind::Record);
        }
        let weak = check.weak_head(type_)?;
        let mut of = None;
        let constructors = match check.shape(weak)? {
            (Shape::Rigid(mentioned, _), _) => {
                of = crate::constructors::address(mentioned.block);
                check
                    .elaboration
                    .constructors(mentioned.block, mentioned.member)
                    .map(<[Constructor]>::to_vec)
            }
            (Shape::Unknown { unknown, .. }, _) => {
                return Err(Stop::Refusal(luminus_rules::Refusal::Stuck(unknown)));
            }
            _ => None,
        };
        match constructors.filter(|_| check.has_constructors(type_).unwrap_or(false)) {
            Some(constructors) => Ok(Kind::Variant(constructors, of)),
            None => {
                let blamed = self.blamed(place, pattern);
                Err(check.elaboration.error(
                    Code::MatchOnTypeWithoutConstructors,
                    at_node(blamed),
                    Message::new(""),
                ))
            }
        }
    }

    /// The rows with every name, `_`, `as` and or-pattern at the head of
    /// a test read: what is left to test is a constructor or a tuple on a
    /// place. An or-pattern is a row for each of its sides, in order.
    fn read(&self, check: &mut Elaborator<'_>, rows: Vec<Row>) -> Elab<Vec<Row>> {
        let statement = check.elaboration.statement;
        let mut read = Vec::with_capacity(rows.len());
        let mut work: Vec<Row> = rows.into_iter().rev().collect();
        'rows: while let Some(mut row) = work.pop() {
            let mut at = 0;
            while at < row.tests.len() {
                let (place, pattern) = row.tests[at];
                match statement.pattern(pattern) {
                    Pattern::Name(name) => {
                        row.names.push((name, place));
                        row.tests.remove(at);
                    }
                    Pattern::Hole => {
                        row.tests.remove(at);
                    }
                    Pattern::As { pattern, name } => {
                        row.names.push((name, place));
                        row.tests[at] = (place, pattern);
                    }
                    Pattern::Alternatives(sides) => {
                        let sides: Vec<Node> = sides.collect();
                        same_names(check, pattern, &sides)?;
                        for side in sides.into_iter().rev() {
                            let mut one = row.clone();
                            one.tests[at] = (place, side);
                            work.push(one);
                        }
                        continue 'rows;
                    }
                    Pattern::Error => return Err(Stop::Reported),
                    _ => at += 1,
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
        check: &mut Elaborator<'_>,
        place: usize,
        pattern: Node,
        signs: &[luminus_rules::Sign],
        fields: usize,
    ) -> Elab<Vec<(usize, Node)>> {
        let statement = check.elaboration.statement;
        let entries: Option<Children<'_>> = match statement.pattern(pattern) {
            Pattern::Constructor { fields, .. } => fields,
            Pattern::UnnamedConstructor { fields } | Pattern::Tuple { fields } => Some(fields),
            _ => None,
        };
        let callee = builds(check, self.places[place].type_)?;
        let one = match statement.pattern(pattern) {
            Pattern::Tuple { .. } => One::FieldOnly,
            _ => One::Field,
        };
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
            .filter_map(|(field, entry)| entry.map(|entry| (fields + field, entry)))
            .collect())
    }

    /// The rows where a place was split into the places of its fields,
    /// which start at `fields`: a row that tests the place tests its
    /// fields there, where `keeps` says its pattern is of this split, and
    /// is dropped otherwise; a row that tests nothing there stays.
    fn split(
        &mut self,
        check: &mut Elaborator<'_>,
        rows: &[Row],
        place: usize,
        signs: &[luminus_rules::Sign],
        fields: usize,
        mut keeps: impl FnMut(&mut Elaborator<'_>, Node) -> Elab<bool>,
    ) -> Elab<Vec<Row>> {
        let mut split = Vec::with_capacity(rows.len());
        for row in rows {
            let Some(at) = row.tests.iter().position(|(tested, _)| *tested == place) else {
                split.push(row.clone());
                continue;
            };
            let pattern = row.tests[at].1;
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
        check: &Elaborator<'s>,
        rows: &[Row],
        fields: usize,
        count: usize,
    ) -> Vec<Option<Token>> {
        let statement = check.elaboration.statement;
        (fields..fields + count)
            .map(|field| {
                rows.iter().find_map(|row| {
                    row.tests
                        .iter()
                        .find(|(place, _)| *place == field)
                        .and_then(|(_, pattern)| match statement.pattern(*pattern) {
                            Pattern::Name(name) => Some(name),
                            Pattern::As { name, .. } => Some(name),
                            _ => None,
                        })
                })
            })
            .collect()
    }

    /// Opens a place that is a record, as a statement of a sequence: the
    /// rows, each testing the fields where it tested the place.
    fn open<'s>(
        &mut self,
        check: &mut Elaborator<'s>,
        writing: &mut Writing<'s>,
        rows: &[Row],
        place: usize,
        pattern: Node,
    ) -> Elab<Vec<Row>> {
        let Place { type_, .. } = self.places[place];
        let Some((fields, signs)) = field_signs(check, type_)? else {
            return Err(Wrong::Malformed.into());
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
            let type_ = match binding {
                Value::Local(local) => check.local_type(local),
                _ => return Err(Wrong::Malformed.into()),
            };
            self.from
                .insert(self.places.len(), (place, sign.name.clone()));
            self.places.push(Place {
                at: Stands::Level(level),
                type_,
                value: binding,
            });
        }
        Ok(split)
    }

    /// Opens a place that is some value of a type, as a statement of a
    /// sequence: each row that tested the place tests the value, its
    /// last field.
    fn through<'s>(
        &mut self,
        check: &mut Elaborator<'s>,
        writing: &mut Writing<'s>,
        rows: &[Row],
        place: usize,
        pattern: Node,
        count: usize,
    ) -> Elab<Vec<Row>> {
        let (typed, subject) = self.mention(check, place)?;
        let first = self.places.len();
        stand_at(check, at_node(self.blamed(place, pattern)));
        let bindings = Self::opened(check, writing, typed, &subject, &vec![None; count])?;
        for (level, binding) in bindings {
            let type_ = match binding {
                Value::Local(local) => check.local_type(local),
                _ => return Err(Wrong::Malformed.into()),
            };
            self.places.push(Place {
                at: Stands::Level(level),
                type_,
                value: binding,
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
                    if test.0 == place {
                        test.0 = inner;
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
        check: &mut Elaborator<'s>,
        rows: &[Row],
        place: usize,
        number: u32,
        fields: &[Value],
    ) -> Elab<(Vec<Row>, Vec<Option<luminus_rules::terms::Name>>)> {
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
                    .find(|(at, _)| *at == first + position)
                    .map(|(_, pattern)| *pattern)
            });
            if let Some(pattern) = written {
                let run = &mut check.elaboration;
                let place = run.place(at_node(pattern));
                check.field_stands_at(position as u32, place.spot());
            }
        }
        let statement = check.elaboration.statement;
        let mut bound = Vec::with_capacity(fields.len());
        for (position, (field, name)) in fields.iter().zip(names).enumerate() {
            self.from.insert(
                self.places.len(),
                (
                    place,
                    signs.get(position).and_then(|sign| sign.name.clone()),
                ),
            );
            let (run, writer) = (&mut check.elaboration, &mut check.check);
            let level = run.scope.len() as u32;
            let written = name.map(|name| statement.token_text(name));
            bound.push(written.map(|written| writer.name(written)));
            run.enter(written, *field);
            let type_ = match field {
                Value::Local(local) => check.local_type(*local),
                _ => return Err(Wrong::Malformed.into()),
            };
            self.places.push(Place {
                at: Stands::Level(level),
                type_,
                value: *field,
            });
        }
        Ok((split, bound))
    }

    /// The rows as a term: a tree of splits, whose leaves are the bodies
    /// of the rows taken.
    fn tree<'s>(
        &mut self,
        check: &mut Elaborator<'s>,
        rows: Vec<Row>,
        expected: Expected,
    ) -> Elab<Typed> {
        let rows = self.read(check, rows)?;
        // A `match` with no row looks at its scrutinee still: no
        // constructor may fit.
        let (place, pattern) = match rows.first() {
            None if self.untaken => (0, self.scrutinee),
            None => return Err(Wrong::BranchCount.into()),
            Some(first) => match first.tests.first() {
                Some(test) => *test,
                None => return self.leaf(check, &rows[0], expected),
            },
        };
        match self.kind(check, place, pattern)? {
            Kind::Record if rows.is_empty() => {
                let type_ = crate::printer::printed(check, self.places[place].type_);
                Err(check.elaboration.error_found_by(
                    Code::ConstructorHasNoBranch,
                    self.section,
                    at_node(self.node),
                    Message::new("the constructor of `{type}` has no branch")
                        .with("type", text(&type_)),
                ))
            }
            kind @ (Kind::Record | Kind::Through(_)) => {
                let depth = check.elaboration.scope.len();
                let mut writing = Writing::new(check, 1, Some(expected));
                let split = match kind {
                    Kind::Through(count) => {
                        self.through(check, &mut writing, &rows, place, pattern, count)?
                    }
                    _ => self.open(check, &mut writing, &rows, place, pattern)?,
                };
                check.elaboration.context.push(Front::Writing(writing));
                let body = check.nested(|check| self.tree(check, split, expected));
                let Front::Writing(writing) = check.elaboration.context.pop::<Front>() else {
                    return Err(Wrong::Malformed.into());
                };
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
                let Place { type_, value, .. } = self.places[place];
                let (typed, subject) = self.mention(check, place)?;
                let depth = check.elaboration.scope.len();
                // Each branch is checked at the type expected with the
                // scrutinee, as it stands, read as the constructor of the
                // branch (`language/syntax.md`, Refinement). A variable
                // the rules' refinement defines in the branch, so the
                // type expected reads it so as it is. Any other scrutinee,
                // a call, a name of known value or a value written out,
                // no refinement reaches: the motive is the type expected
                // with each occurrence of it abstracted, where the type so
                // read still checks.
                let abstracted = abstracts(check, value, type_)?;
                let node = self.node;
                // The type expected is read for the scrutinee before any
                // branch: a meeting of the ends is decided first.
                if abstracted {
                    crate::meetings::decided_if_read(check, node, value)?;
                }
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
                        MatchEnds::AsksBranchAt(_) => return Err(Wrong::Malformed.into()),
                        MatchEnds::AsksRespects(asking) => {
                            let proved = respected(check, node, asking.names(), asking.equation());
                            check.elaboration.leave(depth);
                            asking.answer(check, proved?)?
                        }
                        MatchEnds::Typed(typed) => break typed,
                    }
                };
                Ok(eliminated)
            }
        }
    }

    /// The branches the rule of a split asks, each the tree of
    /// the rows it holds, walked under the refinement of its constructor,
    /// which the rule keeps in force until the branch is answered; a
    /// comparison that waits is answered from its pairs, as a call's is.
    fn split_driven<'s, K: SplitKind>(
        &mut self,
        check: &mut Elaborator<'s>,
        mut step: SplitStep<K>,
        arms: &Arms<'_>,
    ) -> Elab<K::Ends> {
        let node = self.node;
        loop {
            let next = match step {
                SplitStep::AsksHypothesis(asking) => {
                    let stated = stated(check, node, &asking.hypothesis())?;
                    asking.answer(check, stated)
                }
                SplitStep::AsksBranch(mut asking) => {
                    let offer = asking.offer();
                    // The rows of the branch of a `match` know which
                    // constructor took the place apart.
                    let named = arms.names_taken.then_some(offer.arm);
                    if let Some(Arm::Constructor(number)) = named {
                        let name = arms.constructors[number as usize].name.clone();
                        self.taken.insert(arms.place, Taken::Constructor(name));
                    }
                    let branch = self.branch(check, arms.rows, arms.numbers, arms.place, offer);
                    if named.is_some() {
                        self.taken.remove(&arms.place);
                    }
                    self.places.truncate(arms.places);
                    check.elaboration.leave(arms.depth);
                    asking.answer(check, branch?)
                }
                SplitStep::Waits(waiting) => crate::unify::answered(check, *waiting)?,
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
        check: &mut Elaborator<'_>,
        place: usize,
        constructors: &[Constructor],
        answer: Result<T, Refusal>,
    ) -> Elab<T> {
        match answer {
            Ok(answer) => Ok(answer),
            Err(Refusal::Wrong(Wrong::MissingBranch(number))) => {
                let name = constructors
                    .get(number as usize)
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
        check: &mut Elaborator<'_>,
        rows: &[Row],
        place: usize,
        but: Option<u32>,
        of: Option<usize>,
        constructors: &[Constructor],
        type_: Value,
    ) -> Elab<(Vec<Option<u32>>, Vec<u32>, bool)> {
        let statement = check.elaboration.statement;
        let by_name: Map<Option<&str>, u32> = constructors
            .iter()
            .enumerate()
            .map(|(number, constructor)| (constructor.name.as_deref(), number as u32))
            .collect();
        let mut numbers = Vec::with_capacity(rows.len());
        let mut own = Vec::new();
        let mut default = false;
        for row in rows {
            let Some(&(_, pattern)) = row.tests.iter().find(|(tested, _)| *tested == place) else {
                numbers.push(None);
                default = true;
                continue;
            };
            let name = match statement.pattern(pattern) {
                Pattern::Constructor { name, .. } => Some(statement.token_text(name)),
                Pattern::UnnamedConstructor { .. } => None,
                _ => {
                    return Err(check.elaboration.error_found_by(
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
            check
                .elaboration
                .may_write(of, &constructors[number as usize], at_node(pattern))?;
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
    fn held(rows: &[Row], numbers: &[Option<u32>], arm: Arm) -> Vec<Row> {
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
        check: &mut Elaborator<'s>,
        rows: &[Row],
        numbers: &[Option<u32>],
        place: usize,
        offer: Offer<'_>,
    ) -> Elab<BranchPart> {
        let held = Self::held(rows, numbers, offer.arm);
        let (inner, names) = match offer.arm {
            Arm::Constructor(number) => {
                self.enter_fields(check, &held, place, number, offer.fields)?
            }
            Arm::Default | Arm::Motive | Arm::Respects => (held, Vec::new()),
        };
        // The hypotheses are names of the scope the source cannot write.
        for hypothesis in offer.hypotheses {
            check.elaboration.enter(None, *hypothesis);
        }
        // The default branch makes the use the `match` made of the
        // scrutinee: a row there that names it takes it from the rule,
        // and a scrutinee that is a local is mentioned where the name
        // stands, as the term will be walked there.
        let root = match (self.places[place], offer.given_back) {
            (
                Place {
                    value: Value::Local(local),
                    ..
                },
                Some(_),
            ) if check.elaboration.locals.contains_key(&local) => Some(self.root.take()),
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
            ) => Some(self.root.replace(given_back)),
            _ => None,
        };
        let expected = offer.expected;
        let dead = u32::from(offer.dead);
        self.dead += dead;
        check.elaboration.unreached += dead;
        let ends = self.ends(check);
        let body = front::body(check, (expected, ends), |check| {
            check.nested(|check| self.tree(check, inner, expected))
        });
        check.elaboration.unreached -= dead;
        self.dead -= dead;
        if let Some(root) = root {
            self.root = root;
        }
        Ok(BranchPart { names, body: body? })
    }

    /// The row taken: each name it bound that is not the name of its
    /// place already is a statement in front of its body.
    fn leaf<'s>(
        &mut self,
        check: &mut Elaborator<'s>,
        row: &Row,
        expected: Expected,
    ) -> Elab<Typed> {
        if self.untaken && row.names.iter().all(|(_, place)| *place != 0) {
            // No row looks at the scrutinee: it is still a statement of
            // what is written, with no name.
            self.untaken = false;
            let Some(mut writing) = front::take(check) else {
                return Err(Wrong::Malformed.into());
            };
            let bound = self.bind_place(check, &mut writing, 0, None);
            front::put(check, writing);
            bound?;
        }
        match row.gives {
            Gives::Body(body) => match self.joins.get(&body) {
                // A body several leaves take is its join point, called
                // where the leaf is code and gives the type it gives.
                Some(join) if self.dead == 0 && join.gives == expected.type_() => {
                    let (local, names, carried) =
                        (join.local, join.names.clone(), join.carried.clone());
                    self.called(check, row, body, (local, &names, &carried), expected)
                }
                _ => {
                    self.name_places(check, row)?;
                    // A branch ends what the `match` ends.
                    if let Some(ends) = self.ends(check) {
                        crate::writes::hand_on(check, body, ends);
                    }
                    match self.block {
                        // A branch after `else` gives the value of the
                        // block around it (`paths.rs`).
                        Some(around) => crate::paths::leave(
                            check,
                            body,
                            Some(body),
                            crate::paths::Leaves::Around(around),
                            Some(expected),
                        ),
                        None => check_against(check, body, expected),
                    }
                }
            },
            Gives::Names => self.names(check, row, expected),
            // A side of a binding with `else` goes on with the rest of the
            // block, the label it calls.
            Gives::Rest => {
                let Some(join) = &self.rest else {
                    return Err(Wrong::Malformed.into());
                };
                let (local, names, carried) =
                    (join.local, join.names.clone(), join.carried.clone());
                let node = self.node;
                self.called(check, row, node, (local, &names, &carried), expected)
            }
        }
    }

    /// A call of the join point of a row's body, with the place each name
    /// of the row takes and the current value of each value used once it
    /// is given.
    fn called<'s>(
        &mut self,
        check: &mut Elaborator<'s>,
        row: &Row,
        body: Node,
        (local, names, carried): (Value, &[String], &[luminus_rules::Local]),
        expected: Expected,
    ) -> Elab<Typed> {
        let statement = check.elaboration.statement;
        let mut operands: Vec<Operand> = Vec::new();
        for name in names {
            let Some(&(_, place)) = row
                .names
                .iter()
                .find(|(bound, _)| statement.token_text(*bound) == name)
            else {
                return Err(Wrong::Malformed.into());
            };
            let part = luminus_rules::Typing::part_apart(check, |check| self.placed(check, place))?;
            operands.push(Operand::Walked { node: body, part });
        }
        for &origin in carried {
            let part = crate::loops::current_standing(check, origin)?;
            operands.push(Operand::Walked { node: body, part });
        }
        stand_at(check, at_node(body));
        let subject = check.subject();
        let Value::Local(local) = local else {
            return Err(Wrong::Malformed.into());
        };
        let function = check.variable(Fresh::NEW, local)?;
        // The facts of the path, which the call leaves out, are proved
        // here, where the hypotheses of the path are in scope.
        let since = crate::unify::Since::begin(check);
        let called = call_with(check, body, function, subject, operands, None)?;
        crate::ends::settle_statement(check, since)?;
        crate::expression::checked(check, body, called, expected)
    }

    /// The bodies the tree takes on several paths, in the order they are
    /// written, each with what its first leaf binds: the tree is first walked as it will be written, asking
    /// which constructor fits at each split and writing nothing
    /// (`reach`), so the count of the leaves that take each body is
    /// exact. Time: the splits once more, which costs the patterns.
    fn shared(&mut self, check: &mut Elaborator<'_>, rows: &[Row]) -> Elab<Vec<(Node, Reached)>> {
        if rows.len() < 2 && !has_alternatives(check, rows) {
            return Ok(Vec::new());
        }
        Ok(Self::taken_twice(self.reached(check, rows)?))
    }

    /// The bodies of `reached` that more than one leaf takes, in the order
    /// they are written.
    fn taken_twice(reached: Map<Gives, Reached>) -> Vec<(Node, Reached)> {
        let mut shared: Vec<(Node, Reached)> = reached
            .into_iter()
            .filter_map(|(gives, reached)| match gives {
                Gives::Body(body) if reached.live > 1 => Some((body, reached)),
                _ => None,
            })
            .collect();
        shared.sort_by_key(|(body, _)| body.index());
        shared
    }

    /// Binds the join point of each body several leaves take in front of
    /// the statement of `writing`, for the leaves to call.
    fn join_rows<'s>(
        &mut self,
        check: &mut Elaborator<'s>,
        writing: &mut Writing<'s>,
        (rows, shared): (&[Row], Vec<(Node, Reached)>),
        expected: Expected,
    ) -> Elab<()> {
        // A join point's type is written before its body is walked: where
        // the ends meet and the meeting is not decided, its result is an
        // unknown under its binders that the meeting solves.
        let ends = self.ends(check);
        let meeting = ends
            .and_then(|ends| {
                check
                    .elaboration
                    .context
                    .get::<crate::writes::Ends>(ends)
                    .meeting()
            })
            .filter(|&meeting| !crate::meetings::is_decided(check, meeting));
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
    fn facts(&mut self, check: &mut Elaborator<'_>, rows: &[Row], body: Node) -> Elab<Vec<Value>> {
        let Some(own) = rows.iter().position(|row| row.gives == Gives::Body(body)) else {
            return Ok(Vec::new());
        };
        for name in [
            crate::role_table::Role::Equal,
            crate::role_table::Role::Empty,
        ] {
            if !crate::expression::role_in_scope(check, name) {
                return Ok(Vec::new());
            }
        }
        let Place { type_, value, .. } = self.places[0];
        let mut facts = Vec::new();
        for row in &rows[..own] {
            let [(0, pattern)] = row.tests[..] else {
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
    fn join_row<'s>(
        check: &mut Elaborator<'s>,
        writing: &mut Writing<'s>,
        body: Node,
        (names, facts): (&[Named], &[Value]),
        (expected, meeting): (Expected, Option<usize>),
    ) -> Elab<Join> {
        let statement = check.elaboration.statement;
        let texts: Vec<&str> = names
            .iter()
            .map(|(name, _, _)| statement.token_text(*name))
            .collect();
        let carried = crate::loops::carried(check, body, &texts)?;
        let at = writing.statement;
        let local = crate::front::write_in_front(check, at, (), |check, ()| {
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
        check: &mut Elaborator<'s>,
        writing: &mut Writing<'s>,
        body: Node,
        (names, texts, carried, facts): JoinBinders<'_, 's>,
        (expected, meeting): (Expected, Option<usize>),
    ) -> Elab<Value> {
        let kind = check.kind_here();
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
            crate::meetings::decided_unless_carried(check, body, meeting, join)?;
        }
        check.elaboration.enter(None, binding.name());
        let level = crate::writes::WriterLevel::now(check);
        let rebinding =
            crate::writes::Rebinding::standing_for(Self::stood_for(check, names, carried)?);
        let function = crate::functions::function_driven(
            check,
            (binding.expected(), Some(awaited)),
            Some(kind),
            all.len() + facts.len(),
            |check, position| {
                all.get(position)
                    .copied()
                    .flatten()
                    .map(|name| check.check.name(name))
            },
            |check, position, local, mark| {
                let name = all.get(position).copied().flatten();
                match position
                    .checked_sub(texts.len())
                    .and_then(|at| carried.get(at))
                {
                    Some(handed) => {
                        check
                            .elaboration
                            .enter_standing_for(name, local, mark, handed.origin);
                    }
                    None => check.elaboration.enter_marked(name, local, mark),
                }
            },
            // The body reads the binders in place of the locals they stand
            // for, as a loop's does.
            |check, _, asked| {
                let ends = crate::writes::ends_at(check, body);
                crate::writes::under_binders(check, (&rebinding, level), |check| {
                    front::body(check, (asked, ends), |check| {
                        check_against(check, body, asked)
                    })
                })
            },
        );
        let function = function?;
        let name = binding.name();
        crate::loops::join_ended(check, &mut writing.sequence, binding, function, Some(&[]))?;
        Ok(name)
    }

    /// The locals the binders of a join point stand for: the place of each
    /// name, where it is a local, then each value carried.
    fn stood_for(
        check: &Elaborator<'_>,
        names: &[Named],
        carried: &[Handed<'_>],
    ) -> Elab<Vec<Option<luminus_rules::Local>>> {
        let mut stands_for = Vec::with_capacity(names.len() + carried.len());
        for &(_, _, value) in names {
            stands_for.push(match value {
                Value::Local(local) => Some(local),
                _ => None,
            });
        }
        for &handed in carried {
            stands_for.push(Some(crate::loops::standing(check, handed)?));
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
        check: &mut Elaborator<'s>,
        (kind, body): (luminus_rules::terms::Kind, Node),
        (names, carried, facts): (&[Named], &[Handed<'s>], &[Value]),
        (expected, over_binders, meeting): (Expected, bool, Option<usize>),
    ) -> Elab<Typed> {
        let statement = check.elaboration.statement;
        // Each binder stands for the local of a name's place, or of a
        // value carried: a type is written over the binders before it.
        let stands_for = Self::stood_for(check, names, carried)?;
        let mut given: Vec<(Option<&'s str>, Value, Option<luminus_rules::terms::Class>)> =
            Vec::new();
        for &(name, type_, _) in names {
            given.push((Some(statement.token_text(name)), type_, None));
        }
        for &handed in carried {
            let local = crate::loops::standing(check, handed)?;
            let mark = check.elaboration.mark_of_local(local);
            given.push((handed.name, check.local_type(local), mark));
        }
        let level = crate::writes::WriterLevel::now(check);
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
        let typed = crate::signatures::function_type_driven(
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
                    let type_ = check
                        .written_typed_naming(fact, &naming(given.len()))
                        .map_err(|_| paths_disagree(check, body))?;
                    return Ok(BinderPart {
                        name: None,
                        mark: None,
                        constant: false,
                        type_,
                    });
                }
                let (name, type_, mark) = given[position];
                let type_ = check
                    .written_typed_naming(type_, &naming(position))
                    .map_err(|_| paths_disagree(check, body))?;
                let name = name.map(|name| check.check.name(name));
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
                check.elaboration.enter(name, local);
            },
            // A join point gives its type over its binders; a label gives
            // the type of its sequence. Where the meeting of the ends is
            // not decided, the join point's is an unknown under its
            // binders, which the meeting solves to what it decides, read
            // over them (`meetings.rs`, `read_under`).
            |check, _| {
                if let Some(meeting) = meeting {
                    let typed = crate::expression::unknown_type(check, at_node(body))?;
                    let value = check.value(&typed)?;
                    let inner = check.waits_on(value)?.ok_or(Wrong::Malformed)?;
                    let rebinding = crate::writes::Rebinding::standing_for(stands_for.clone());
                    crate::meetings::read_under(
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
    fn reached(&mut self, check: &mut Elaborator<'_>, rows: &[Row]) -> Elab<Map<Gives, Reached>> {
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
        check: &mut Elaborator<'_>,
        rows: Vec<Row>,
        reached: &mut Map<Gives, Reached>,
    ) -> Elab<()> {
        let rows = self.read(check, rows)?;
        let (place, pattern) = match rows.first() {
            None => return Ok(()),
            Some(first) => match first.tests.first() {
                Some(test) => *test,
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
                    return Err(Wrong::Malformed.into());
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
                            if test.0 == place {
                                test.0 = inner;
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
                                    for field in &probe.fields {
                                        let Value::Local(local) = field else {
                                            return Err(Wrong::Malformed.into());
                                        };
                                        let type_ = check.local_type(*local);
                                        self.places.push(Place {
                                            at: Stands::Level(u32::MAX),
                                            type_,
                                            value: *field,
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
                for number in 0..constructors.len() as u32 {
                    if own.binary_search(&number).is_ok() {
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
        check: &mut Elaborator<'_>,
        type_: Value,
        value: Value,
        count: usize,
    ) -> Elab<()> {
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

    /// The tuple of the names a side of an or-pattern bound, each field
    /// the place of its name: the sides give one type, which the first
    /// taken makes of its fields.
    fn names<'s>(
        &mut self,
        check: &mut Elaborator<'s>,
        row: &Row,
        expected: Expected,
    ) -> Elab<Typed> {
        let statement = check.elaboration.statement;
        let order = self
            .order
            .get_or_insert_with(|| row.names.iter().map(|(name, _)| *name).collect())
            .clone();
        let mut fields = Vec::with_capacity(order.len());
        for name in order {
            let written = statement.token_text(name);
            let Some(&(_, place)) = row
                .names
                .iter()
                .find(|(bound, _)| statement.token_text(*bound) == written)
            else {
                return Err(Wrong::Malformed.into());
            };
            let Place { type_, value, .. } = self.places[place];
            let held = match value {
                Value::Local(local) => Some(local),
                _ => None,
            };
            fields.push(crate::tuples::TupleField {
                name: written,
                part: None,
                type_,
                held,
            });
        }
        let typed = crate::tuples::tuple_of(check, self.node, fields, true)?;
        crate::expression::checked(check, self.node, typed, expected)
    }

    /// A binding whose pattern has sides and whose `else` has branches,
    /// `p | q = e else { ... }; rest`, which is `match e { p | q { rest }
    /// ... }` (`language/syntax.md`, Patterns in a binding): the rest of
    /// the block is a label bound in front of the statement, whose
    /// parameters are the names the sides bind, at their types on the
    /// first side, and the values used once that the rest reads; its
    /// entry is the `match`, whose sides call it and whose other branches
    /// give the value of the block. So the rest is read once and the
    /// block stays flat, as after a part that jumps (`labels.rs`, `label`).
    /// `names` is what the rest is given, from the walk of the tree that
    /// counted its leaves (`bind_rows`).
    fn sides_with_exits<'s>(
        &mut self,
        check: &mut Elaborator<'s>,
        writing: &mut Writing<'s>,
        names: Vec<Named>,
        rows: Vec<Row>,
    ) -> Elab<()> {
        let statement = check.elaboration.statement;
        let texts: Vec<&'s str> = names
            .iter()
            .map(|(name, _, _)| statement.token_text(*name))
            .collect();
        let carried = crate::loops::used_once_in_rest(check, self.node, &texts)?;
        let all: Vec<Option<&'s str>> = texts
            .iter()
            .map(|text| Some(*text))
            .chain(carried.iter().map(|handed| handed.name))
            .collect();
        let kind = check.kind_here();
        let expected = check.sequence_type(&mut writing.sequence)?;
        let node = self.node;
        let mark = check.raised();
        let mut bound = Vec::with_capacity(all.len());
        // The entry takes the subject the statement entered, so the label
        // stands in front from inside it.
        let at = check.statement_depth();
        let made = crate::front::write_in_front(check, at, (), |check, ()| {
            writing.reserve(check, all.len() + 1);
            let binding = crate::labels::label_bound(check, &mut writing.sequence, |check| {
                Self::join_signature(
                    check,
                    (kind, node),
                    (&names, &carried, &[]),
                    (expected, false, None),
                )
            })?;
            check.elaboration.enter(None, binding.name());
            self.rest = Some(Join {
                local: binding.name(),
                names: texts.iter().map(|text| (*text).to_owned()).collect(),
                carried: carried.iter().map(|handed| handed.origin).collect(),
                gives: expected.type_(),
            });
            let ends = self.ends(check);
            let entry = front::body(check, (expected, ends), |check| {
                self.tree(check, rows, expected)
            });
            self.rest = None;
            let parameters =
                crate::labels::label_ended(check, &mut writing.sequence, binding, entry?, &all)?;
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
        check.held_by_sequence(&mut writing.sequence, mark)?;
        Ok(())
    }

    /// A binding whose pattern has sides, `p | q = e;`: the `match` of
    /// its sides, each giving the tuple of the names it bound, and the
    /// statement that opens the tuple. The rest of the block is then
    /// read once, with the names as variables, and the block stays flat
    /// (`language/syntax.md`, Rows, Patterns in a binding).
    fn bind_sides<'s>(
        &mut self,
        check: &mut Elaborator<'s>,
        writing: &mut Writing<'s>,
        pattern: Node,
    ) -> Elab<()> {
        let node = self.node;
        let motive = crate::expression::unknown_expected(check, node)?;
        let written = vec![Row {
            tests: vec![(0, pattern)],
            names: Vec::new(),
            gives: Gives::Names,
        }];
        let typed = front::body(check, (motive, None), |check| {
            self.tree(check, written, motive)
        })?;
        let order = self.order.take().unwrap_or_default();
        let Some((_, signs)) = field_signs(check, motive.type_())? else {
            return Err(Wrong::Malformed.into());
        };
        let subject = check.subject();
        stand_at(check, at_node(pattern));
        let statement = check.elaboration.statement;
        let names: Vec<Option<Token>> = signs
            .iter()
            .map(|sign| {
                sign.name.as_deref().and_then(|written| {
                    order
                        .iter()
                        .copied()
                        .find(|name| statement.token_text(*name) == written)
                })
            })
            .collect();
        Self::opened(check, writing, typed, &subject, &names)?;
        Ok(())
    }

    /// The error of a constructor that fits a place and has no row: the
    /// value no row takes, written as a pattern on the scrutinee
    /// (`language/syntax.md`, Rows). The pattern names the constructor at
    /// its place and, around it, how each place on the way from the
    /// scrutinee was taken apart, the fields beside it left out: what
    /// `rustc_pattern_analysis` builds as a witness by undoing each
    /// specialization (`usefulness.rs`, `WitnessStack::apply_constructor`).
    /// O(the splits on the way).
    fn no_branch(&self, check: &mut Elaborator<'_>, place: usize, name: Option<&str>) -> Stop {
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
        check.elaboration.error_found_by(
            Code::ConstructorHasNoBranch,
            self.section,
            at_node(self.node),
            Message::new("no row takes a value of `{pattern}`: add a branch for it")
                .with("pattern", text(&pattern)),
        )
    }

    /// Binds the names of a row to their places, in the sequence of the
    /// front.
    fn name_places<'s>(&mut self, check: &mut Elaborator<'s>, row: &Row) -> Elab<()> {
        let statement = check.elaboration.statement;
        for &(name, place) in &row.names {
            let written = statement.token_text(name);
            // A field bound under this name is the name already.
            if let Stands::Level(level) = self.places[place].at
                && check
                    .elaboration
                    .find_depth(written)
                    .is_some_and(|found| found as u32 == level)
            {
                continue;
            }
            stand_at(check, at_token(name));
            let Some(mut writing) = front::take(check) else {
                return Err(Wrong::Malformed.into());
            };
            let bound = self.bind_place(check, &mut writing, place, Some(name));
            front::put(check, writing);
            bound?;
        }
        Ok(())
    }

    /// The rows of a binding, as statements of the sequence being
    /// written: the first row goes on with the block.
    fn statements<'s>(
        &mut self,
        check: &mut Elaborator<'s>,
        writing: &mut Writing<'s>,
        mut rows: Vec<Row>,
    ) -> Elab<()> {
        loop {
            rows = self.read(check, rows)?;
            // A pattern with sides is read by its sides (`bind_rows`).
            let Some(first) = rows.first().filter(|row| row.gives == Gives::Rest) else {
                return Err(Wrong::Malformed.into());
            };
            let Some(&(place, pattern)) = first.tests.first() else {
                let statement = check.elaboration.statement;
                for &(name, place) in &rows[0].names {
                    let written = statement.token_text(name);
                    if let Stands::Level(level) = self.places[place].at
                        && check
                            .elaboration
                            .find_depth(written)
                            .is_some_and(|found| found as u32 == level)
                    {
                        continue;
                    }
                    stand_at(check, at_token(name));
                    self.bind_place(check, writing, place, Some(name))?;
                }
                return Ok(());
            };
            match self.kind(check, place, pattern)? {
                Kind::Through(count) => {
                    rows = self.through(check, writing, &rows, place, pattern, count)?;
                }
                Kind::Record => {
                    rows = self.open(check, writing, &rows, place, pattern)?;
                }
                Kind::Variant(constructors, of) => {
                    let (all, _, _) = Self::arms(
                        check,
                        &rows,
                        place,
                        None,
                        of,
                        &constructors,
                        self.places[place].type_,
                    )?;
                    let Some(taken) = all[0] else {
                        return Err(Wrong::Malformed.into());
                    };
                    let others = &rows[1..];
                    let (numbers, own, default) = Self::arms(
                        check,
                        others,
                        place,
                        Some(taken),
                        of,
                        &constructors,
                        self.places[place].type_,
                    )?;
                    let Place { type_, .. } = self.places[place];
                    let (typed, subject) = self.mention(check, place)?;
                    let depth = check.elaboration.scope.len();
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
                    let held = Self::held(&rows, &all, Arm::Constructor(taken));
                    let split = self.split(check, &held, place, &signs, first, |_, _| Ok(true))?;
                    let names = Self::field_names(check, &split, first, signs.len());
                    let mut written = Vec::with_capacity(names.len());
                    for name in &names {
                        written.push(writing.written(check, *name)?);
                    }
                    let interned: Vec<Option<luminus_rules::terms::Name>> = written
                        .iter()
                        .map(|written| written.map(|written| check.check.name(written)))
                        .collect();
                    stand_at(check, at_node(self.blamed(place, pattern)));
                    let asking = check.take_statement(
                        &writing.sequence,
                        typed,
                        subject,
                        taken,
                        own,
                        default,
                    );
                    let asking = self.answered(check, place, &constructors, asking)?;
                    let stated_type = check.written_typed(asking.expected())?;
                    let step = match asking.answer(check, stated_type)? {
                        Next::Step(step) => step,
                        Next::Waits(waiting) => {
                            let step = crate::unify::answered(check, *waiting)?;
                            self.answered(check, place, &constructors, step)?
                        }
                    };
                    let arms = Arms {
                        rows: others,
                        numbers: &numbers,
                        place,
                        constructors: &constructors,
                        names_taken: false,
                        depth,
                        places,
                    };
                    let rest = self.split_driven(check, step, &arms)?;
                    let step = rest.bind(check, &mut writing.sequence, interned);
                    let mut step = self.answered(check, place, &constructors, step)?;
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
                        Taken::Constructor(constructors[taken as usize].name.clone()),
                    );
                    for ((binding, written), sign) in bindings.into_iter().zip(written).zip(&signs)
                    {
                        let level = writing.entered(check, written, binding);
                        let type_ = match binding {
                            Value::Local(local) => check.local_type(local),
                            _ => return Err(Wrong::Malformed.into()),
                        };
                        self.from
                            .insert(self.places.len(), (place, sign.name.clone()));
                        self.places.push(Place {
                            at: Stands::Level(level),
                            type_,
                            value: binding,
                        });
                    }
                    for hypothesis in hypotheses {
                        writing.entered(check, None, hypothesis);
                    }
                    rows = split;
                }
            }
        }
    }
}

/// What the driver of a split reads of the rows around it: the rows its
/// branches hold, the constructor each names, the place taken apart and
/// its constructors, whether the rows of a branch are told which
/// constructor took the place, and the depth of the scope and the places
/// to come back to after each branch.
struct Arms<'r> {
    rows: &'r [Row],
    numbers: &'r [Option<u32>],
    place: usize,
    constructors: &'r [Constructor],
    names_taken: bool,
    depth: usize,
    places: usize,
}

/// Whether the motive of a `match` on `value`, of `type_`, is read off
/// the type expected with the scrutinee abstracted (`language/syntax.md`,
/// Refinement): a scrutinee that is no variable, which no refinement
/// reaches. One whose type has one value, a proof or a token, is every
/// value of its type: nothing of the type expected is read as it.
pub(crate) fn abstracts(check: &mut Elaborator<'_>, value: Value, type_: Value) -> Elab<bool> {
    Ok(!matches!(check.weak_head(value)?, Value::Local(_))
        && !check.one_value_type(type_)?
        && matches!(check.one_value(type_), Ok(None)))
}

/// The motive of a `match` on `value` at the type expected, its rule's
/// variable under `inside`: where it `abstracts`, the type expected with
/// each occurrence of the scrutinee read as that variable, where it
/// occurs and the family so read types; otherwise the type expected.
/// The `match` a program writes and the one the search for tokens writes
/// on an address that waits (`tokens/cases.rs`) take it so. O(the type
/// expected), and one typing of the family.
pub(crate) fn motive_read_off(
    check: &mut Elaborator<'_>,
    expected: Expected,
    value: Value,
    inside: luminus_rules::Environment,
    abstracted: bool,
) -> Elab<Motive> {
    let constant = Motive::Constant(expected);
    if !abstracted {
        return Ok(constant);
    }
    let level = check.writer().depth().innermost().ok_or(Wrong::Malformed)?;
    Ok(
        match luminus_rules::quote_abstracting(check, expected.type_(), value, level) {
            Ok(read) if read.occurs => {
                family_motive(check, read.family, inside)?.unwrap_or(constant)
            }
            _ => constant,
        },
    )
}

/// The motive of a `match` read off the type expected, the scrutinee
/// abstracted, where it types: a family under the variable of the rule.
/// None where it does not, and what typing it did is given up.
fn family_motive(
    check: &mut Elaborator<'_>,
    family: luminus_rules::terms::Term,
    inside: luminus_rules::Environment,
) -> Elab<Option<Motive>> {
    let tried = crate::elaboration::attempt(check, |check| {
        Ok(match check.infer(family, inside) {
            Ok(family) => Tried::Kept(family),
            Err(_) => Tried::GivenUp(()),
        })
    })?;
    Ok(match tried {
        Tried::Kept(family) => Some(Motive::Family(family)),
        Tried::GivenUp(()) => None,
    })
}

/// Whether a pattern has an or-pattern in it, at any depth. O(the
/// pattern), with a stack of its own.
fn has_sides(check: &Elaborator<'_>, pattern: Node) -> bool {
    let statement = check.elaboration.statement;
    let mut work = vec![pattern];
    while let Some(pattern) = work.pop() {
        match statement.pattern(pattern) {
            Pattern::Alternatives(_) => return true,
            Pattern::Constructor {
                fields: Some(fields),
                ..
            }
            | Pattern::UnnamedConstructor { fields }
            | Pattern::Tuple { fields } => {
                work.extend(fields.map(|field| statement.entry(field).value));
            }
            Pattern::As { pattern, .. } => work.push(pattern),
            _ => {}
        }
    }
    false
}

/// The `Equal` in scope at the type and the two sides of an equation.
fn equal_of(check: &mut Elaborator<'_>, node: Node, equation: &Equation) -> Elab<Value> {
    let sides = [equation.left_type, equation.left, equation.right];
    crate::expression::equal_of_role(check, at_node(node), sides)
}

/// The proof a `match` on a class of a quotient owes, that its branch
/// gives one value for related values (`language/syntax.md`, A `match`
/// on a quotient): a local in scope of that type, or one that gives it
/// at the two values and the proof that they are related, the innermost
/// first. The answer is the type proved and the proof as a branch under
/// the three names. O(the scope) comparisons.
fn respected(
    check: &mut Elaborator<'_>,
    node: Node,
    names: [Value; 3],
    equation: &Equation,
) -> Elab<Typed> {
    let goal = equal_of(check, node, equation)?;
    for name in names {
        check.elaboration.enter(None, name);
    }
    // The three names are the innermost of the scope and prove nothing
    // of the branch themselves.
    let outside = check.elaboration.scope.len() - 3;
    for entry in (0..outside).rev() {
        let candidate = check.elaboration.scope[entry].local;
        let Value::Local(local) = candidate else {
            continue;
        };
        let type_ = check.local_type(local);
        if check.converts_as_it_stands(type_, goal)? {
            return Ok(check.variable(Fresh::NEW, local)?);
        }
        if !matches!(check.weak_head(type_)?, Value::FunctionType(_)) {
            continue;
        }
        let mut telescope = check.telescope(type_)?;
        if telescope.count() != 3 {
            continue;
        }
        let mut fits = true;
        for name in names {
            let Value::Local(given) = name else {
                return Err(Wrong::Malformed.into());
            };
            let (asked, has) = (check.parameter(&telescope)?, check.local_type(given));
            if !check.converts_as_it_stands(asked, has)? {
                fits = false;
                break;
            }
            crate::unify::give_fitted(check, &mut telescope, name)?;
        }
        if !fits {
            continue;
        }
        let result = check.result(&telescope)?;
        if check.converts_as_it_stands(result, goal)? {
            let subject = check.subject();
            let function = check.variable(Fresh::NEW, local)?;
            return crate::call::called(check, function, &subject, 3, |check, parameter| {
                let Value::Local(name) = names[parameter.position] else {
                    return Err(Stop::from(Wrong::Malformed));
                };
                Ok(check.variable(Fresh::NEW, name)?)
            });
        }
    }
    // A hole the checker decides, under the two values and the proof
    // that they are related (`language/proofs.md`, Decided equality).
    let owed = || {
        Message::new(
            "a `match` on a class of a quotient that gives data owes a proof that related values give one value: bind one before it, a function of two values and the proof that they are related to the `Equal` of the branch at each, or one the checker decides",
        )
    };
    let (answer, hole, typed) = crate::deciders::hole_quietly(check, goal, at_node(node))?;
    match answer {
        crate::deciders::Quietly::Proved(()) => return Ok(typed),
        // What it read waits on an unknown: the hole is left to the
        // stages, which decide it once the unknown is solved, and say
        // what this says where it fails.
        crate::deciders::Quietly::Blocked(_) => {
            let failing =
                crate::deciders::Failing::Said(Code::CannotInfer, "syntax.md#application", owed());
            check.elaboration.logs.hole_fails.insert(hole, failing);
            return Ok(typed);
        }
        // A budget passed is no answer: the limit refuses.
        crate::deciders::Quietly::Stopped(budget) => {
            return Err(check.elaboration.error_found_by(
                Code::BudgetPassed,
                "errors.md#limits",
                at_node(node),
                crate::elaboration::passed("the decision of a hole", budget),
            ));
        }
        crate::deciders::Quietly::Refuted(_) | crate::deciders::Quietly::NoAnswer => {}
    }
    Err(check.elaboration.error_found_by(
        Code::CannotInfer,
        "syntax.md#application",
        at_node(node),
        owed(),
    ))
}

/// The type a branch states for a hypothesis the rule asks of: the
/// `Equal` in scope at the type and the two sides of its equation
/// (`language/syntax.md`, The hypothesis of a branch). It is made as a
/// value: the names the branch binds are not open in the builder yet, and
/// `hypothesis_type` writes it once they are.
pub(crate) fn stated(
    check: &mut Elaborator<'_>,
    node: Node,
    hypothesis: &Hypothesis<'_>,
) -> Elab<Option<Value>> {
    match &hypothesis.stated {
        Stated::Equation(equation) => equal_of(check, node, equation).map(Some),
        // A file that knows no `Equal` or no `Empty` states none.
        Stated::Excluded(exclusion) => {
            for name in [
                crate::role_table::Role::Equal,
                crate::role_table::Role::Empty,
            ] {
                if !crate::expression::role_in_scope(check, name) {
                    return Ok(None);
                }
            }
            excluded(check, node, exclusion).map(Some)
        }
    }
}

/// The type of a hypothesis of the default branch, that the scrutinee is
/// no value of a constructor with a branch of its own: `function (fields,
/// Equal(scrutinee, .C(fields))) -> Empty`, written by the rule of a
/// function type, its binders the fields of the constructor at the
/// parameters of the type of the scrutinee (`language/syntax.md`, The
/// hypotheses of a branch). O(the fields).
fn excluded(check: &mut Elaborator<'_>, node: Node, exclusion: &Exclusion) -> Elab<Value> {
    let fields = check.excluded_fields(exclusion)?;
    let count = fields
        .as_ref()
        .map_or(0, |fields| (fields.count() - fields.given()) as usize);
    let exclusion = *exclusion;
    // The fields' telescope, given each binder as it is bound, and the
    // binders bound so far.
    let state = std::cell::RefCell::new((fields, Vec::new()));
    let typed = crate::signatures::function_type_driven(
        check,
        count + 1,
        Some(luminus_rules::terms::Kind::Erased),
        (None, None),
        |check, position, _| {
            let type_ = {
                let (fields, bound) = &*state.borrow();
                if position < count {
                    check.parameter(fields.as_ref().ok_or(Wrong::Malformed)?)?
                } else {
                    let value = check.excluded_value(&exclusion, bound)?;
                    let sides = match check.exclusion_indices(&exclusion)? {
                        None => [exclusion.scrutinee_type, exclusion.scrutinee, value],
                        Some((family, indices)) => {
                            indexed_sides(check, &exclusion, family, indices, bound, value)?
                        }
                    };
                    crate::expression::equal_of_role(check, at_node(node), sides)?
                }
            };
            // Nothing runs in it: a field of a type used once is no use
            // of a value.
            Ok::<_, Stop>(BinderPart {
                name: None,
                mark: Some(luminus_rules::terms::Class::Ghost),
                constant: false,
                type_: check.written_typed(type_)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, position, local| {
            if position < count {
                let mut guard = state.borrow_mut();
                let (fields, bound) = &mut *guard;
                if let Some(fields) = fields {
                    // A field given its value is read by the rule again.
                    let _ = crate::unify::give_fitted(check, fields, local);
                }
                bound.push(local);
            }
            check.elaboration.enter(None, local);
        },
        |check, _| empty(check, node),
    );
    let (typed, _) = typed?;
    Ok(check.value(&typed)?)
}

/// The sides of the `Equal` an exclusion of a `type` with an index
/// states: the tuple type of the indices and of the type at them, the
/// tuple of the indices of the scrutinee and of it, and the tuple of the
/// indices the constructor gives and of its value at `fields`. O(the
/// indices).
fn indexed_sides(
    check: &mut Elaborator<'_>,
    exclusion: &Exclusion,
    family: luminus_rules::Telescope,
    indices: Vec<Value>,
    fields: &[Value],
    value: Value,
) -> Elab<[Value; 3]> {
    let count = indices.len();
    let state = std::cell::RefCell::new((family, Vec::with_capacity(count)));
    let typed = crate::signatures::tuple_type_driven(
        check,
        count + 1,
        |check, position, _| {
            let type_ = {
                let (family, bound) = &*state.borrow();
                if position < count {
                    check.parameter(family)?
                } else {
                    check.excluded_family(exclusion, bound)?
                }
            };
            Ok::<_, Stop>(BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check.written_typed(type_)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, position, local| {
            if position < count {
                let mut guard = state.borrow_mut();
                let (family, bound) = &mut *guard;
                let _ = crate::unify::give_fitted(check, family, local);
                bound.push(local);
            }
            check.elaboration.enter(None, local);
        },
    );
    let of = check.value(&typed?)?;
    let mut left = indices;
    left.push(exclusion.scrutinee);
    let mut right = check.excluded_indices(exclusion, fields)?;
    right.push(value);
    Ok([
        of,
        crate::unify::tuple_at(check, of, &left)?,
        crate::unify::tuple_at(check, of, &right)?,
    ])
}

/// Checks a pattern that opens a record against its type: a tuple
/// pattern on a tuple, the constructor of the record on a record.
fn opens(check: &mut Elaborator<'_>, type_: Value, pattern: Node, of_tuple: bool) -> Elab<()> {
    let statement = check.elaboration.statement;
    let written = match statement.pattern(pattern) {
        Pattern::Tuple { .. } if of_tuple => return Ok(()),
        Pattern::Tuple { .. } => {
            return Err(check.elaboration.error_found_by(
                Code::TypeMismatch,
                "syntax.md#application",
                at_node(pattern),
                Message::new("a record is taken apart by its constructor: write `.(...)`"),
            ));
        }
        Pattern::Constructor { name, .. } => Some(statement.token_text(name)),
        _ => None,
    };
    let (of, known) = match crate::shapes::called(check, crate::shapes::Stands::AsItStands, type_)?
    {
        Some((mentioned, _)) if !of_tuple => (
            crate::constructors::address(mentioned.block),
            check
                .elaboration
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
        return check
            .elaboration
            .may_write(of, constructor, at_node(pattern));
    }
    Err(unknown_constructor(check, pattern, written, &known, type_))
}

/// Refuses an or-pattern whose sides do not bind the same names.
fn same_names(check: &mut Elaborator<'_>, pattern: Node, sides: &[Node]) -> Elab<()> {
    let statement = check.elaboration.statement;
    let names = |side: Node| {
        let mut names = Vec::new();
        let mut work = vec![side];
        while let Some(pattern) = work.pop() {
            match statement.pattern(pattern) {
                Pattern::Name(name) => names.push(statement.token_text(name)),
                Pattern::As { pattern, name } => {
                    names.push(statement.token_text(name));
                    work.push(pattern);
                }
                Pattern::Constructor {
                    fields: Some(fields),
                    ..
                }
                | Pattern::UnnamedConstructor { fields }
                | Pattern::Tuple { fields } => {
                    work.extend(fields.map(|field| statement.entry(field).value));
                }
                Pattern::Alternatives(sides) => work.extend(sides.take(1)),
                _ => {}
            }
        }
        names.sort_unstable();
        names
    };
    let first = sides.first().map(|side| names(*side));
    if sides.iter().all(|side| Some(names(*side)) == first) {
        return Ok(());
    }
    Err(check.elaboration.error(
        Code::NamesOfPathsDisagree,
        at_node(pattern),
        Message::new("each side of an or-pattern binds the same names"),
    ))
}

/// Whether a row's pattern has sides anywhere: its sides are rows of
/// their own, which may take one body on several paths. O(the tokens of
/// the patterns).
fn has_alternatives(check: &Elaborator<'_>, rows: &[Row]) -> bool {
    let statement = check.elaboration.statement;
    rows.iter().any(|row| {
        row.tests.iter().any(|&(_, pattern)| {
            statement
                .tokens(pattern)
                .any(|token| statement.token_text(token) == "|")
        })
    })
}

/// LUS2056 where the type of a name a row binds names what one path to
/// it has of its own.
fn paths_disagree(check: &mut Elaborator<'_>, at: Node) -> Stop {
    check.elaboration.error(
        Code::NamesOfPathsDisagree,
        at_node(at),
        Message::new(
            "this body is taken on several paths, and the type of a name its row binds names what one path has of its own: name the parts in each branch",
        ),
    )
}

/// The value a pattern made only of constructors stands for, at a type:
/// a constructor at the values of its fields, by position, or a tuple of
/// them; none for any other pattern. O(the pattern).
fn pattern_value(check: &mut Elaborator<'_>, pattern: Node, type_: Value) -> Elab<Option<Value>> {
    let statement = check.elaboration.statement;
    match statement.pattern(pattern) {
        Pattern::Constructor { name, fields } => {
            let Some((mentioned, _)) =
                crate::shapes::called(check, crate::shapes::Stands::AsItStands, type_)?
            else {
                return Ok(None);
            };
            let written = statement.token_text(name);
            let Some(number) = check
                .elaboration
                .constructors(mentioned.block, mentioned.member)
                .and_then(|known| {
                    known
                        .iter()
                        .position(|constructor| constructor.name.as_deref() == Some(written))
                })
            else {
                return Ok(None);
            };
            let mut values = Vec::new();
            for field in fields.into_iter().flatten() {
                let entry = statement.entry(field);
                if entry.name.is_some() {
                    return Ok(None);
                }
                let Some(at) = crate::unify::constructor_fields(check, type_, number, &values)?
                else {
                    return Ok(None);
                };
                let Some(&of) = at.fields.get(values.len()) else {
                    return Ok(None);
                };
                match check.nested(|check| pattern_value(check, entry.value, of))? {
                    Some(value) => values.push(value),
                    None => return Ok(None),
                }
            }
            Ok(
                crate::unify::constructor_fields(check, type_, number, &values)?
                    .and_then(|at| at.value),
            )
        }
        Pattern::Tuple { fields } => {
            let Some(luminus_rules::Fields {
                telescope: Some(mut telescope),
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
            let mut values = Vec::with_capacity(entries.len());
            for entry in entries {
                let of = check.parameter(&telescope)?;
                match check.nested(|check| pattern_value(check, entry.value, of))? {
                    Some(value) => {
                        crate::unify::give_fitted(check, &mut telescope, value)?;
                        values.push(value);
                    }
                    None => return Ok(None),
                }
            }
            Ok(Some(crate::unify::tuple_at(check, type_, &values)?))
        }
        _ => Ok(None),
    }
}

/// `function (Equal(left, right)) -> Empty` at a type, written by the
/// rule of a function type.
fn difference(check: &mut Elaborator<'_>, node: Node, sides: [Value; 3]) -> Elab<Value> {
    let typed = crate::signatures::function_type_driven(
        check,
        1,
        Some(luminus_rules::terms::Kind::Erased),
        (None, None),
        |check, _, _| {
            let equal = crate::expression::equal_of_role(check, at_node(node), sides)?;
            Ok::<_, Stop>(BinderPart {
                name: None,
                mark: None,
                constant: false,
                type_: check.written_typed(equal)?,
            })
        },
        |_, _, _, _| Ok(DefaultPart::Written),
        |check, _, local| check.elaboration.enter(None, local),
        |check, _| empty(check, node),
    );
    let (typed, _) = typed?;
    Ok(check.value(&typed)?)
}

/// The known `Empty`, mentioned.
fn empty(check: &mut Elaborator<'_>, node: Node) -> Elab<Typed> {
    let empty = crate::expression::role_mention(check, crate::role_table::Role::Empty)?;
    empty.ok_or_else(|| {
        check.elaboration.error_found_by(
            Code::UnknownName,
            "library.md#roles",
            at_node(node),
            Message::new(
                "the checker states an `Empty` here, which reads the roles `Empty`, `Unit` and `Equal`, and this run does not play them all",
            ),
        )
    })
}
