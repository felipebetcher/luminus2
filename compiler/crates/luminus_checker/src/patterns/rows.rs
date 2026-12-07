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
//! names as variables (`shared_bodies.rs`). The tree is written by
//! `tree.rs`, and a binding with sides by `sides.rs`.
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
//! A constructor a row names is written through `Checker::may_write`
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
use crate::patterns::matches::Scrutinee;
use crate::patterns::sides::{has_sides, same_names};
use crate::statement_end::ends::Settled;
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Branch, Children, Head, Name, Node, Pattern, Statement};
use luminus_checker_report::printer::field_signs;
use luminus_checker_state::checker::{
    Answered as _, Reading as _, Stop, Stopping, node as at_node,
};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::call::called::unknown_constructor;
use luminus_checker_tokens::call::checked::{inferred_here, stand_at};
use luminus_checker_tokens::in_front::Writing;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_unification::heads::Handed;
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::{Code, Message};
use luminus_names::names::Constructor;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::HoldsWriting;
use luminus_rules::TypingReads;
use luminus_rules::ValueForm;
use luminus_rules::terms::{ConstructorNumber, Inferable};
use luminus_rules::{Expected, Fresh, Shape, Subject, Typed, Value, Wrong};
use luminus_structures::Map;

/// A value a pattern may look at.
#[derive(Clone, Copy)]
pub(super) struct Place {
    pub(super) at: Stands,
    pub(super) type_: Value,
    pub(super) value: Value,
}

/// Where the term of a place is.
#[derive(Clone, Copy)]
pub(super) enum Stands {
    /// The scrutinee.
    Root,
    /// A name in scope, by the level of its binder.
    Level(u32),
}

/// What a row gives where it is taken.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Gives {
    /// The body of a branch.
    Body(Node),
    /// The rest of the block the pattern is a statement of.
    Rest,
}

#[derive(Clone)]
pub(super) struct Row {
    /// The patterns left to test, in reading order, each on a place.
    pub(super) tests: Vec<Test>,
    /// The names bound so far, each to a place.
    pub(super) names: Vec<(Name, usize)>,
    pub(super) gives: Gives,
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
pub(super) struct Test {
    pub(super) place: usize,
    pub(super) pattern: Node,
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
pub(super) struct Rows {
    pub(super) places: Vec<Place>,
    /// The `match`, or the statement, for what is said of it whole.
    pub(super) node: Node,
    /// The section of `language/` whose rule the rows keep: that of a
    /// `match`, of a binding in a block, or of a binder of a function.
    pub(super) section: &'static str,
    /// The scrutinee as it is written.
    pub(super) scrutinee: Node,
    /// Whether no split and no name took the scrutinee yet.
    pub(super) untaken: bool,
    /// The scrutinee, walked apart, until a split or a name takes it:
    /// its uses count where it stands then. One that stood where nothing
    /// is counted stands again.
    pub(super) root: Option<Typed<Inferable>>,
    /// What `root` holds: the scrutinee as walked, or what the rule of a
    /// split handed back to its default branch.
    pub(super) root_is: Root,
    /// The place each place is a field of, with the name of the field,
    /// and how each place that was split is taken apart: what the value
    /// no row takes is written from (`witness`).
    // tidy(table): no answer: the place each place of the rows is a field of, as the rows split it
    pub(super) from: Map<usize, (usize, Option<String>)>,
    // tidy(table): no answer: how each place the rows split is taken apart
    pub(super) taken: Map<usize, Taken>,
    /// The join point of each body that more than one leaf takes, by the
    /// node of the body (`join_row`).
    // tidy(table): no answer: the join point made for each body more than one leaf takes
    pub(super) joins: Map<Node, Join>,
    /// The label the sides of a binding with `else` call, whose body is
    /// the rest of the block (`sides`).
    pub(super) rest: Option<Join>,
    /// How many branches around the walk are for a constructor that does
    /// not fit: a leaf there is no code, and is written in place.
    pub(super) dead: u32,
    /// Of a binding with `else`, how deep the scope was where its block
    /// began, and the part in work the block ends: a branch after `else`
    /// gives the block's value, so the cells the block bound end first on
    /// that path, and it ends what the block ends.
    pub(super) block: Option<(usize, Option<usize>)>,
    /// Of a `match` on an address, the address as written, its value and
    /// its type: a name of the scrutinee names it (`tags.rs`).
    pub(super) address: Option<(Value, Value)>,
}

/// What the scrutinee the rows hold is (`Rows::root`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Root {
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
pub(super) struct Join {
    pub(super) local: luminus_rules::Local,
    pub(super) names: Vec<String>,
    pub(super) carried: Vec<luminus_rules::Local>,
    pub(super) gives: Value,
}

/// A name a row binds, with the type and the value of the place it
/// names.
pub(super) type Named = (Name, Value, Value);

/// What the binders of the join point of a body are: the names of its
/// row with their texts, the locals around it it is handed, and the
/// facts of its paths.
pub(super) type JoinBinders<'a, 's> = (&'a [Named], &'a [&'s str], &'a [Handed<'s>], &'a [Value]);

/// What a body is reached by, counted before the tree is written: how
/// many leaves that are code take it, and, from the first, each name
/// its row binds with the type and the value of the place it names.
pub(super) struct Reached {
    pub(super) live: u32,
    pub(super) names: Vec<Named>,
}

/// How a place that was split is taken apart.
pub(super) enum Taken {
    /// By the constructor of that name, or the one with no name.
    Constructor(Option<String>),
    Record,
    Tuple,
    /// Some value of a type: the pattern goes through to the value.
    Through,
}

/// What the constructors of the type of a place are, and what a pattern
/// on it is.
pub(super) enum Kind {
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
pub(super) enum Toward {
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
// (`read_back.rs`, `read_back`)
pub(super) fn written<'s>(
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
    // is a variable (`read_back.rs`, `read_back`).
    if let Some(variable) = value.as_it_stands().local()
        && check
            .checker
            .rules
            .converting()
            .local_value(variable)
            .is_none()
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
        if !shared.is_empty() {
            rows.paths_begin(check)?;
        }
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
            let expected = check.typing().sequence_type(&mut writing.sequence)?;
            rows.join_rows(check, writing, (&written, shared), expected)
        })?;
    }
    // A rest reached on several paths, by the sides of an or-pattern, is
    // a label (`sides`).
    match has_sides(&check.checker.here, pattern) {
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
    pub(super) fn ends(&self, check: &Walking<'_>) -> Option<usize> {
        match self.block {
            Some((_, ends)) => ends,
            None => crate::writes::ends_at(check, self.node),
        }
    }

    /// The term of a place where the walk stands, and the place as a
    /// subject: a name is mentioned there.
    // tidy(as_it_stands): the value of a place of the rows, as made: the scrutinee, the local a
    // binder bound or a field of one; whether it is a local of the scope is a question of its form
    pub(super) fn mention(
        &mut self,
        check: &mut Walking<'_>,
        place: usize,
    ) -> Stopping<(Typed<Inferable>, Subject)> {
        let Place { at, value, .. } = self.places[place];
        match at {
            Stands::Root => {
                self.untaken = false;
                let subject = check.checker.rules.counting().subject();
                Ok((self.root(check)?, subject))
            }
            Stands::Level(_) => {
                let subject = check.checker.rules.counting().subject();
                let Some(local) = value.as_it_stands().local() else {
                    return Err(Wrong::malformed().into());
                };
                let variable = check.typing().variable(Fresh::NEW, local)?;
                Ok((
                    inferred_here(&mut check.tokens().checker.rules, variable)?,
                    subject,
                ))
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
            written.push(writing.written(&mut check.tokens(), *name)?);
        }
        let interned: Vec<Option<luminus_rules::terms::Name>> = written
            .iter()
            .map(|written| written.map(|written| check.checker.rules.name(written)))
            .collect();
        // A proof is opened where its sequence reads its type, which a
        // meeting of the ends gives once decided (`meetings.rs`).
        if writing.ends.is_some() && check.typing().reads_motive(value.type_())? {
            let node = check.checker.here.statement().root();
            crate::meetings::decided_early::decided_before(check, node, writing.ends)?;
        }
        let bindings =
            check
                .typing()
                .open_statement(&mut writing.sequence, value, subject, &interned)?;
        Ok(bindings
            .into_iter()
            .zip(written)
            .map(|(binding, written)| {
                (
                    writing.entered(&mut check.tokens(), written, binding),
                    binding,
                )
            })
            .collect())
    }

    /// The term of a place, for a statement that binds a name to it: the
    /// scrutinee, or the local a split bound.
    // tidy(as_it_stands): the value of a place of the rows, as made: the scrutinee, the local a
    // binder bound or a field of one; whether it is a local of the scope is a question of its form
    pub(super) fn placed(&mut self, check: &mut Walking<'_>, place: usize) -> Stopping<Typed> {
        let Place { at, value, .. } = self.places[place];
        match (at, value.as_it_stands()) {
            (Stands::Root, _) if let Some((address, _)) = self.address => {
                Ok(check.checker.rules.writing().written_typed(address)?)
            }
            (Stands::Root, _) => Ok(self.root(check)?.into()),
            (Stands::Level(_), ValueForm::Local(local)) => {
                Ok(check.typing().variable(Fresh::NEW, local)?)
            }
            (Stands::Level(_), _) => Err(Wrong::malformed().into()),
        }
    }

    /// A statement that binds a place to a name, or to none, by the one
    /// rule of a binding by a name (`binding.rs`, `bind_with`): `match
    /// e { n { .. } }` binds as `n = e;` does. The value stands where the
    /// name holds it, and the scrutinee, walked apart, is counted there.
    /// The answer is the level of the binder, none where no sequence
    /// stands in front to take the statement.
    // tidy(as_it_stands): the value of a place of the rows, as made: the scrutinee, the local a
    // binder bound or a field of one; whether it is a local of the scope is a question of its form
    pub(super) fn bind_place<'s>(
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
            Some(_) if check.checker.rules.converting().waits_on(type_)?.is_some() => None,
            Some(local) => {
                let held = check.checker.rules.converting().held_local(local)?;
                let alone = check.checker.rules.converting().held(
                    None,
                    type_,
                    luminus_rules::Held::Linear,
                )?;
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
        if place == 0 {
            self.paths_begin(check)?;
        }
        Ok(Some(level))
    }

    /// The paths of the meeting of a `match` begin (`meeting.rs`,
    /// `paths_begin`): where its rows took its scrutinee, or before the
    /// bodies several rows share, each walked once in its join point in
    /// front of the statement, before the rows take it. The rows of a
    /// binding go on in its block, whose paths began with the block.
    pub(super) fn paths_begin(&self, check: &mut Walking<'_>) -> Stopping<()> {
        if self.block.is_some() {
            return Ok(());
        }
        let Some(meeting) = crate::writes::ends_at(check, self.node)
            .and_then(|ends| check.frames.get::<crate::writes::Ends>(ends).meeting())
        else {
            return Ok(());
        };
        crate::meetings::meeting::paths_begin(check, meeting)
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
    pub(super) fn alias_bound_first<'s>(
        &mut self,
        check: &mut Walking<'s>,
        rows: &[Row],
        kind: &Kind,
    ) -> Stopping<()> {
        let Place { at, value, .. } = self.places[0];
        let local = matches!(value.as_it_stands().local(), Some(local) if check.checker.scope.locals().contains_key(&local));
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
            let bound = check.checker.scope.entries()[level as usize].local;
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
    pub(super) fn mentioned_again(
        &self,
        check: &mut Walking<'_>,
        place: usize,
    ) -> Stopping<Option<(luminus_rules::Local, Vec<u32>)>> {
        // As it stands, a suspension computed: a binding is not opened,
        // so a local is never read as the value it was bound to.
        let forced = check
            .checker
            .rules
            .converting()
            .force(self.places[place].value)?;
        Ok(check
            .checker
            .rules
            .converting()
            .path_of(forced)
            .filter(|(local, _)| check.checker.scope.locals().contains_key(local)))
    }

    /// The scrutinee where a split or a name takes it. A scrutinee that
    /// is a path of a variable is mentioned by its rule at each, and one
    /// that stood where nothing is counted stands again; any other is
    /// taken once.
    fn root(&mut self, check: &mut Walking<'_>) -> Stopping<Typed<Inferable>> {
        if self.root.is_none()
            && let Some((local, fields)) = self.mentioned_again(check, 0)?
        {
            return luminus_checker_tokens::call::checked::path_mentioned(
                check.checker(),
                local,
                &fields,
            );
        }
        let root = self.root.take().ok_or(Wrong::Misplaced)?;
        self.root = check.typing().again(&root).refused_as_none()?;
        Ok(root)
    }

    /// Where a split of a place is blamed: the scrutinee as written, or
    /// the pattern that takes a field apart.
    pub(super) fn blamed(&self, place: usize, pattern: Node) -> Node {
        match self.places[place].at {
            Stands::Root => self.scrutinee,
            Stands::Level(_) => pattern,
        }
    }

    /// Whether a place is taken apart by its fields, or by a `match`.
    pub(super) fn kind(
        &self,
        check: &mut Walking<'_>,
        place: usize,
        pattern: Node,
    ) -> Stopping<Kind> {
        let type_ = self.places[place].type_;
        let statement = check.checker.here.statement();
        let form = statement.pattern(pattern);
        let tuple = form.apart().is_some_and(|(head, _)| head.is_tuple());
        if !tuple
            && let Some(count) =
                luminus_checker_tokens::moves::mend::pieces::fields(check.checker(), type_)?
        {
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
            && check
                .checker
                .rules
                .converting()
                .equal_sides(type_)?
                .is_some();
        if !by_constructor && field_signs(&mut check.checker, type_)?.is_some() {
            return Ok(Kind::Record);
        }
        match Self::constructors(check.checker(), type_)? {
            Some(variant) => Ok(variant),
            None => {
                let blamed = self.blamed(place, pattern);
                Err(check.checker.error(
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
    pub(super) fn constructors(
        check: &mut luminus_checker_state::checker::Checker<'_>,
        type_: Value,
    ) -> Stopping<Option<Kind>> {
        let weak = check.rules.converting().weak_head(type_)?;
        let mut of = None;
        let constructors = match check.typing().shape(weak)? {
            (Shape::Rigid(mentioned, _), _) => {
                of = luminus_checker_state::checker::address(mentioned.block);
                check
                    .members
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
                if check.typing().has_constructors(type_).refused_as_none()? == Some(true) =>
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
    // tidy(ends): the patterns of the rows, each row taken past one head of its pattern, a tree
    pub(super) fn read(
        &self,
        check: &mut luminus_checker_state::checker::Checker<'_>,
        rows: Vec<Row>,
    ) -> Stopping<Vec<Row>> {
        let statement = check.here.statement();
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
                        same_names(&mut *check, pattern, &sides)?;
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
        let statement = check.checker.here.statement();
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
        let callee = builds(check.checker(), self.places[place].type_)?;
        let read = read_entries(
            &mut check.checker,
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
    pub(super) fn split(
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
    pub(super) fn field_names<'s>(
        check: &Walking<'s>,
        rows: &[Row],
        fields: usize,
        count: usize,
    ) -> Vec<Option<Name>> {
        let statement = check.checker.here.statement();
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
    pub(super) fn open<'s>(
        &mut self,
        check: &mut Walking<'s>,
        writing: &mut Writing<'s>,
        rows: &[Row],
        place: usize,
        pattern: Node,
    ) -> Stopping<Vec<Row>> {
        let Place { type_, .. } = self.places[place];
        let Some((fields, signs)) = field_signs(&mut check.checker, type_)? else {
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
        stand_at(check.tokens().checker, at_node(self.blamed(place, pattern)));
        let bindings = Self::opened(check, writing, typed, &subject, &names)?;
        if place == 0 {
            self.paths_begin(check)?;
        }
        self.taken.insert(
            place,
            match fields.of_tuple {
                true => Taken::Tuple,
                false => Taken::Record,
            },
        );
        for ((level, binding), sign) in bindings.into_iter().zip(&signs) {
            let type_ = check.checker.rules.local_type(binding);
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
    pub(super) fn through<'s>(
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
        stand_at(check.tokens().checker, at_node(self.blamed(place, pattern)));
        let bindings = Self::opened(check, writing, typed, &subject, &vec![None; count])?;
        if place == 0 {
            self.paths_begin(check)?;
        }
        for (level, binding) in bindings {
            let type_ = check.checker.rules.local_type(binding);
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
    pub(super) fn enter_fields<'s>(
        &mut self,
        check: &mut Walking<'s>,
        rows: &[Row],
        place: usize,
        number: ConstructorNumber,
        fields: &[luminus_rules::Local],
    ) -> Stopping<(Vec<Row>, Vec<Option<luminus_rules::terms::Name>>)> {
        let type_ = self.places[place].type_;
        let signs = match check.typing().fields_at(type_, number)? {
            Some(telescope) => {
                let all = check.checker.rules.converting().signature(&telescope)?;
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
                let place = check.checker.here.place(at_node(pattern));
                check
                    .checker
                    .rules
                    .counting()
                    .field_stands_at(position as u32, place.spot());
            }
        }
        let statement = check.checker.here.statement();
        let mut bound = Vec::with_capacity(fields.len());
        for (position, (field, name)) in fields.iter().zip(names).enumerate() {
            self.from.insert(
                self.places.len(),
                (
                    place,
                    signs.get(position).and_then(|sign| sign.name.clone()),
                ),
            );
            let writer = &mut check.checker.rules;
            let level = check.checker.scope.entries().len() as u32;
            let written = name.map(|name| statement.text(name));
            bound.push(written.map(|written| writer.name(written)));
            check.checker.scope.enter(written, *field);
            let type_ = check.checker.rules.local_type(*field);
            self.places.push(Place {
                at: Stands::Level(level),
                type_,
                value: (*field).into(),
            });
        }
        Ok((split, bound))
    }
}

/// Checks a pattern that opens a record against its type: a tuple
/// pattern on a tuple, the constructor of the record on a record.
pub(super) fn opens(
    check: &mut Walking<'_>,
    type_: Value,
    pattern: Node,
    of_tuple: bool,
) -> Stopping<()> {
    let statement = check.checker.here.statement();
    let written = match statement.pattern(pattern) {
        Pattern::Apart {
            head: Head::Tuple, ..
        } if of_tuple => return Ok(()),
        Pattern::Apart {
            head: Head::Tuple, ..
        } => {
            return Err(check.checker.error_found_by(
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
    let (of, known) = match luminus_checker_unification::shapes::called(
        &mut check.asking(),
        luminus_checker_unification::shapes::Stands::AsItStands,
        type_,
    )? {
        Some((mentioned, _)) if !of_tuple => (
            luminus_checker_state::checker::address(mentioned.block),
            check
                .checker
                .members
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
        return check.checker.may_write(of, constructor, at_node(pattern));
    }
    Err(unknown_constructor(
        check.tokens().checker,
        pattern,
        written,
        &known,
        type_,
    ))
}
