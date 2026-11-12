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
//! its rows. Whether a constructor with no row needs one is the kernel's
//! answer, by the unification of its indices: one that fits and has none
//! is LUS2014.
//!
//! A row reached on several paths is walked on each: its body is written
//! once for each leaf that takes it, so an error in it is said once for
//! each, and what is said twice at one place is reported once
//! (`definition.rs`).
//!
//! A binding by a pattern is the same rows with one that goes on: the
//! pattern of the statement, whose body is the rest of the block. A split
//! on its way is a statement of the sequence that takes the place apart,
//! with the rows after `else` as its other branches, so the block stays
//! flat.
//!
//! Time: each split reads every row once, O(rows × their tests), and a
//! row is copied into the branch of each constructor it does not rule
//! out. So a `match` whose rows are all constructors costs its patterns,
//! and rows of wildcards and or-patterns over `n` places may cost
//! exponentially in `n`, as any decision tree does (Maranget 2008,
//! section 9). Space: the rows of the splits on the way.

use std::collections::HashMap;

use luminus_diagnostics::{Code, Message};
use luminus_kernel::Writing as _;
use luminus_kernel::{
    Arm, Equation, Fresh, Hypothesis, Offer, Respects, Shape, Subject, Typed, Value, Wrong,
};
use luminus_syntax::{Children, Node, Pattern, Token};
use luminus_terms::{Bound, Branch, Term, Unknown};

use crate::call::{Entries, read_entries};
use crate::elaboration::{Ck, Elab, Stop, node as at_node, sync_refinement, token as at_token};
use crate::expression::{
    Writing, builds, check_against, field_signs, stand_at, text, unknown_constructor, write_back,
};
use crate::front::{self, Front};
use crate::names::Constructor;

/// A value a pattern may look at.
#[derive(Clone, Copy)]
struct Place {
    at: Stands,
    type_: Value<Unknown>,
    value: Value<Unknown>,
}

/// Where the term of a place is.
#[derive(Clone, Copy)]
enum Stands {
    /// The scrutinee: its term, and how many binders stood around it.
    Root(Term, u32),
    /// A name in scope, by the level of its binder.
    Level(u32),
}

/// What a row gives where it is taken.
#[derive(Clone, Copy, PartialEq, Eq)]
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
    /// The scrutinee as it is written.
    scrutinee: Node,
    /// The scrutinee as the subject its walk was, until a split takes it.
    subject: Option<Subject>,
    /// The names an or-pattern of a binding binds, in the order of the
    /// fields of the tuple its sides give: that of the first side taken.
    order: Option<Vec<Token>>,
    /// The place each place is a field of, with the name of the field,
    /// and how each place that was split is taken apart: what the value
    /// no row takes is written from (`witness`).
    from: HashMap<usize, (usize, Option<String>)>,
    taken: HashMap<usize, Taken>,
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
    check: &mut Ck<'s>,
    node: Node,
    scrutinee: Node,
    branches: &[(Node, Node)],
    (term, type_, value): (Term, Value<Unknown>, Value<Unknown>),
    subject: Subject,
    expected: Value<Unknown>,
) -> Elab<Term> {
    let depth = check.run().writer.depth();
    let mut rows = Rows {
        places: vec![Place {
            at: Stands::Root(term, depth),
            type_,
            value,
        }],
        node,
        scrutinee,
        subject: Some(subject),
        order: None,
        from: HashMap::new(),
        taken: HashMap::new(),
    };
    let written = branches
        .iter()
        .map(|&(pattern, body)| Row {
            tests: vec![(0, pattern)],
            names: Vec::new(),
            gives: Gives::Body(body),
        })
        .collect();
    let typed = front::body(check, expected, |check| {
        let term = rows.tree(check, written, expected)?;
        Ok(crate::expression::door(check, (term, expected)))
    })?;
    Ok(typed.term())
}

/// A binding by a pattern, as statements of the sequence being written:
/// the pattern on a value, and the branches after `else`. `expected` is
/// the type of the block, which each of those branches gives.
#[expect(clippy::too_many_arguments, reason = "the parts of the statement")]
pub(crate) fn bind_rows<'s>(
    check: &mut Ck<'s>,
    writing: &mut Writing<'s>,
    node: Node,
    scrutinee: Node,
    pattern: Node,
    others: &[(Node, Node)],
    (term, type_, value): (Term, Value<Unknown>, Value<Unknown>),
    subject: Subject,
    expected: Value<Unknown>,
) -> Elab<()> {
    let depth = check.run().writer.depth();
    let mut rows = Rows {
        places: vec![Place {
            at: Stands::Root(term, depth),
            type_,
            value,
        }],
        node,
        scrutinee,
        subject: Some(subject),
        order: None,
        from: HashMap::new(),
        taken: HashMap::new(),
    };
    if others.is_empty() && has_sides(check, pattern) {
        return rows.bind_sides(check, writing, pattern, expected);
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
    rows.statements(check, writing, written, expected)
}

impl Rows {
    /// The term of a place where the walk stands, and the place as a
    /// subject: a name is mentioned there.
    fn mention(&mut self, check: &mut Ck<'_>, place: usize) -> Elab<(Typed<Unknown>, Subject)> {
        let Place { at, type_, value } = self.places[place];
        match at {
            Stands::Root(term, depth) => {
                let term = check.run_mut().raised(term, depth);
                let subject = self.subject.take().unwrap_or_else(|| check.subject());
                Ok((crate::expression::door(check, (term, type_)), subject))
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

    /// A name a statement that takes a value apart binds, whose binder
    /// the elaborator opens itself until the rule of that statement
    /// writes it. It goes with the door.
    fn door_name<'s>(
        check: &mut Ck<'s>,
        writing: &mut Writing<'s>,
        name: Option<Token>,
        binding: Value<Unknown>,
    ) -> Elab<u32> {
        let written = writing.written(check, name)?;
        let interned = written.map(|written| check.run_mut().writer.name(written));
        check.named_in(&mut writing.sequence, interned);
        Ok(writing.entered(check, written, binding))
    }

    /// The statement that opens a place, by its rule: a name for each
    /// field, those `names` gives named. The answer is the level and the
    /// binding of each name.
    fn opened<'s>(
        check: &mut Ck<'s>,
        writing: &mut Writing<'s>,
        value: Typed<Unknown>,
        subject: &Subject,
        names: &[Option<Token>],
    ) -> Elab<Vec<(u32, Value<Unknown>)>> {
        let mut written = Vec::with_capacity(names.len());
        for name in names {
            written.push(writing.written(check, *name)?);
        }
        let interned: Vec<Option<luminus_terms::Name>> = written
            .iter()
            .map(|written| written.map(|written| check.run_mut().writer.name(written)))
            .collect();
        let mut bindings = Vec::with_capacity(names.len());
        check.open_statement(
            &mut writing.sequence,
            value,
            subject,
            names.len(),
            |_, field, binding| {
                bindings.push(binding);
                interned[field]
            },
        )?;
        Ok(bindings
            .into_iter()
            .zip(written)
            .map(|(binding, written)| (writing.entered(check, written, binding), binding))
            .collect())
    }

    /// The term of a place and the local it is, where it is one, for a
    /// statement that binds a name to it: the statement says the use.
    fn named(
        &self,
        check: &mut Ck<'_>,
        place: usize,
    ) -> (Term, Option<luminus_kernel::Local<Unknown>>) {
        let local = match self.places[place].value {
            Value::Local(local) => Some(local),
            _ => None,
        };
        let term = match self.places[place].at {
            Stands::Root(term, depth) => check.run_mut().raised(term, depth),
            Stands::Level(level) => check.run_mut().writer.raw().at(level),
        };
        (term, local)
    }

    /// Where a split of a place is blamed: the scrutinee as written, or
    /// the pattern that takes a field apart.
    fn blamed(&self, place: usize, pattern: Node) -> Node {
        match self.places[place].at {
            Stands::Root(..) => self.scrutinee,
            Stands::Level(_) => pattern,
        }
    }

    /// Whether a place is taken apart by its fields, or by a `match`.
    fn kind(&self, check: &mut Ck<'_>, place: usize, pattern: Node) -> Elab<Kind> {
        let type_ = self.places[place].type_;
        let statement = check.run().statement;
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
                of = crate::expression::address(mentioned.block);
                check
                    .run()
                    .constructors(mentioned.block, mentioned.member)
                    .map(<[Constructor]>::to_vec)
            }
            (Shape::Unknown { unknown, .. }, _) => {
                return Err(Stop::Refusal(luminus_kernel::Refusal::Stuck(unknown)));
            }
            _ => None,
        };
        match constructors.filter(|_| check.has_constructors(type_).unwrap_or(false)) {
            Some(constructors) => Ok(Kind::Variant(constructors, of)),
            None => {
                let blamed = self.blamed(place, pattern);
                Err(check.run_mut().error(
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
    fn read(&self, check: &mut Ck<'_>, rows: Vec<Row>) -> Elab<Vec<Row>> {
        let statement = check.run().statement;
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
        check: &mut Ck<'_>,
        place: usize,
        pattern: Node,
        signs: &[luminus_kernel::Sign],
        fields: usize,
    ) -> Elab<Vec<(usize, Node)>> {
        let statement = check.run().statement;
        let entries: Option<Children<'_>> = match statement.pattern(pattern) {
            Pattern::Constructor { fields, .. } => fields,
            Pattern::UnnamedConstructor { fields } | Pattern::Tuple { fields } => Some(fields),
            _ => None,
        };
        let callee = builds(check, self.places[place].type_)?;
        let read = read_entries(
            check,
            pattern,
            entries.into_iter().flatten(),
            signs,
            callee,
            Entries::Patterns,
            true,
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
        check: &mut Ck<'_>,
        rows: &[Row],
        place: usize,
        signs: &[luminus_kernel::Sign],
        fields: usize,
        mut keeps: impl FnMut(&mut Ck<'_>, Node) -> Elab<bool>,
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
        check: &Ck<'s>,
        rows: &[Row],
        fields: usize,
        count: usize,
    ) -> Vec<Option<Token>> {
        let statement = check.run().statement;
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
        check: &mut Ck<'s>,
        writing: &mut Writing<'s>,
        rows: &[Row],
        place: usize,
        pattern: Node,
        _expected: Value<Unknown>,
    ) -> Elab<Vec<Row>> {
        let Place {
            type_, value: _, ..
        } = self.places[place];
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
        check: &mut Ck<'s>,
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
    #[expect(
        clippy::type_complexity,
        reason = "the rows and the binders of a branch"
    )]
    fn enter_fields<'s>(
        &mut self,
        check: &mut Ck<'s>,
        rows: &[Row],
        place: usize,
        number: u32,
        fields: &[Value<Unknown>],
    ) -> Elab<(
        Vec<Row>,
        Vec<(luminus_terms::Variable, Option<luminus_terms::Name>)>,
    )> {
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
        let statement = check.run().statement;
        let mut bound = Vec::with_capacity(fields.len());
        for (position, (field, name)) in fields.iter().zip(names).enumerate() {
            self.from.insert(
                self.places.len(),
                (
                    place,
                    signs.get(position).and_then(|sign| sign.name.clone()),
                ),
            );
            let run = check.run_mut();
            let level = run.scope.len() as u32;
            let variable = run.writer.raw().bind();
            let written = name.map(|name| statement.token_text(name));
            bound.push((variable, written.map(|written| run.writer.name(written))));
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
        check: &mut Ck<'s>,
        rows: Vec<Row>,
        expected: Value<Unknown>,
    ) -> Elab<Term> {
        let rows = self.read(check, rows)?;
        // A `match` with no row looks at its scrutinee still: no
        // constructor may fit.
        let (place, pattern) = match rows.first() {
            None if self.subject.is_some() => (0, self.scrutinee),
            None => return Err(Wrong::MissingBranch.into()),
            Some(first) => match first.tests.first() {
                Some(test) => *test,
                None => return self.leaf(check, &rows[0], expected),
            },
        };
        match self.kind(check, place, pattern)? {
            Kind::Record if rows.is_empty() => Err(check.run_mut().error(
                Code::ConstructorHasNoBranch,
                at_node(self.node),
                Message::new("the constructor of the type has no branch"),
            )),
            kind @ (Kind::Record | Kind::Through(_)) => {
                let depth = check.run().scope.len();
                let mut writing = Writing::new(check, 1, Some(expected));
                let split = match kind {
                    Kind::Through(count) => {
                        self.through(check, &mut writing, &rows, place, pattern, count)?
                    }
                    _ => self.open(check, &mut writing, &rows, place, pattern, expected)?,
                };
                check.run_mut().fronts.push(Front::Writing(writing));
                let body = check.nested(|check| self.tree(check, split, expected));
                let Some(Front::Writing(writing)) = check.run_mut().fronts.pop() else {
                    return Err(Wrong::Malformed.into());
                };
                let body = crate::expression::door(check, (body?, expected));
                Ok(writing.finish(check, depth, body)?.term())
            }
            Kind::Variant(constructors, of) => {
                let (numbers, own, default) =
                    Self::arms(check, &rows, place, None, of, &constructors)?;
                let Place { type_, value, .. } = self.places[place];
                let (typed, subject) = self.mention(check, place)?;
                let term = typed.term();
                let variable = check.run_mut().writer.raw().bind();
                let motive = write_back(check, expected)?;
                let run = check.run_mut();
                let constant = run.writer.raw().branch(&[(variable, None)], motive);
                let (depth, environment) = (run.scope.len(), run.writer.environment_now());
                // A scrutinee that waits and is no variable is refined
                // nowhere: the type expected is read with each of its
                // occurrences as the constructor of the branch, where
                // the type so read still checks.
                // A scrutinee whose type has one value, a proof or a
                // token, is every value of its type: nothing of the type
                // expected is read as it.
                let waits = matches!(check.weak_head(value)?, Value::Neutral(_))
                    && !matches!(check.class_of(type_), Ok(class) if class.single())
                    && matches!(check.one_value(type_), Ok(None));
                let abstracted = match waits {
                    true => {
                        let variable = check.run_mut().writer.raw().bind();
                        let level = check.run().writer.depth() - 1;
                        let body = luminus_kernel::quote_abstracting(check, expected, value, level);
                        let run = check.run_mut();
                        match body {
                            Ok(body) if body != motive => {
                                Some((body, run.writer.raw().branch(&[(variable, None)], body)))
                            }
                            _ => {
                                run.writer.raw().abandon(level);
                                None
                            }
                        }
                    }
                    false => None,
                };
                let checks = std::cell::Cell::new(abstracted.is_some());
                let written: std::cell::RefCell<Vec<(u32, Branch)>> = Default::default();
                let mut otherwise = None;
                let mut respecting = None;
                let node = self.node;
                let places = self.places.len();
                let missing = std::cell::Cell::new(None);
                stand_at(check, at_node(self.blamed(place, pattern)));
                let eliminated = check.eliminate(
                    type_,
                    value,
                    &subject,
                    environment,
                    &own,
                    default,
                    |check, inside, _| {
                        if let Some((body, _)) = abstracted
                            && check.infer(body, inside).is_err()
                        {
                            checks.set(false);
                        }
                        Ok::<_, Stop>(Value::sort(None))
                    },
                    |check, value| match abstracted {
                        Some((body, _)) if checks.get() => {
                            Ok(check.under(body, environment, value)?)
                        }
                        _ => Ok(expected),
                    },
                    |check, hypothesis| stated(check, node, &hypothesis),
                    |check, offer| {
                        check
                            .run_mut()
                            .writer
                            .stand_in(luminus_kernel::Fresh::NEW, offer.inside);
                        sync_refinement(check);
                        if let Arm::Constructor(number) = offer.arm {
                            let name = constructors[number as usize].name.clone();
                            self.taken.insert(place, Taken::Constructor(name));
                        }
                        let branch = self.branch(check, &rows, &numbers, place, &offer);
                        self.taken.remove(&place);
                        self.places.truncate(places);
                        let run = check.run_mut();
                        run.leave(depth);
                        run.writer.stand_in(luminus_kernel::Fresh::NEW, environment);
                        match offer.arm {
                            Arm::Constructor(number) => {
                                written.borrow_mut().push((number, branch?));
                            }
                            Arm::Default | Arm::Motive | Arm::Respects => {
                                otherwise = Some(branch?);
                            }
                        }
                        Ok(())
                    },
                    |_, number| {
                        missing.set(Some(number));
                        Stop::Reported
                    },
                    |check, respects| match respects {
                        Respects::Branch { field, environment } => {
                            let Some(&(_, branch)) = written.borrow().first() else {
                                return Err(Wrong::MissingBranch.into());
                            };
                            Ok(check.branch_at(branch, environment, &[field])?)
                        }
                        Respects::Proof {
                            inside,
                            names,
                            equation,
                        } => {
                            check
                                .run_mut()
                                .writer
                                .stand_in(luminus_kernel::Fresh::NEW, inside);
                            let proved = respected(check, node, names, equation);
                            let run = check.run_mut();
                            run.leave(depth);
                            run.writer.stand_in(luminus_kernel::Fresh::NEW, environment);
                            let (goal, branch) = proved?;
                            respecting = Some(branch);
                            Ok(goal)
                        }
                    },
                );
                if let Some(number) = missing.take() {
                    let name = constructors[number as usize].name.as_deref();
                    return Err(self.no_branch(check, place, name));
                }
                eliminated?;
                let written = written.into_inner();
                sync_refinement(check);
                let motive = match abstracted {
                    Some((_, motive)) if checks.get() => motive,
                    _ => constant,
                };
                let run = check.run_mut();
                Ok(run
                    .writer
                    .raw()
                    .match_respecting(term, motive, &written, otherwise, respecting))
            }
        }
    }

    /// The constructor each row names at a place, none for a row that
    /// tests nothing there; which constructors have rows of their own,
    /// in order; and whether a row tests nothing there. `but` is a
    /// constructor that is left out of those. O(the rows), beside one
    /// table of the names of the constructors.
    fn arms(
        check: &mut Ck<'_>,
        rows: &[Row],
        place: usize,
        but: Option<u32>,
        of: Option<usize>,
        constructors: &[Constructor],
    ) -> Elab<(Vec<Option<u32>>, Vec<u32>, bool)> {
        let statement = check.run().statement;
        let by_name: HashMap<Option<&str>, u32> = constructors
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
                    return Err(check.run_mut().error(
                        Code::TypeMismatch,
                        at_node(pattern),
                        Message::new("a tuple pattern takes a tuple apart, and this value is none"),
                    ));
                }
            };
            let Some(&number) = by_name.get(&name) else {
                return Err(unknown_constructor(check, pattern, name, constructors));
            };
            check
                .run_mut()
                .may_write(of, &constructors[number as usize], at_node(pattern))?;
            numbers.push(Some(number));
            if Some(number) != but {
                own.push(number);
            }
        }
        own.sort_unstable();
        own.dedup();
        Ok((numbers, own, default))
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
        check: &mut Ck<'s>,
        rows: &[Row],
        numbers: &[Option<u32>],
        place: usize,
        offer: &Offer<'_, Unknown>,
    ) -> Elab<Branch> {
        let held = Self::held(rows, numbers, offer.arm);
        let (inner, mut bound) = match offer.arm {
            Arm::Constructor(number) => {
                self.enter_fields(check, &held, place, number, offer.fields)?
            }
            Arm::Default | Arm::Motive | Arm::Respects => (held, Vec::new()),
        };
        let mut types = Vec::with_capacity(offer.hypotheses.len());
        for hypothesis in offer.hypotheses {
            types.push(hypothesis_type(check, *hypothesis)?);
            let run = check.run_mut();
            bound.push((run.writer.raw().bind(), None));
            run.enter(None, *hypothesis);
        }
        let expected = offer.expected;
        let body = front::body(check, expected, |check| {
            let term = check.nested(|check| self.tree(check, inner, expected))?;
            Ok(crate::expression::door(check, (term, expected)))
        })?
        .term();
        Ok(check
            .run_mut()
            .writer
            .raw()
            .branch_with(&bound, &types, body))
    }

    /// The row taken: each name it bound that is not the name of its
    /// place already is a statement in front of its body.
    fn leaf<'s>(&mut self, check: &mut Ck<'s>, row: &Row, expected: Value<Unknown>) -> Elab<Term> {
        if row.gives == Gives::Rest {
            return Err(Wrong::Malformed.into());
        }
        if self.subject.is_some() && row.names.iter().all(|(_, place)| *place != 0) {
            // No row looks at the scrutinee: it is still a statement of
            // what is written, with no name.
            let type_ = self.places[0].type_;
            self.subject = None;
            let (term, local) = self.named(check, 0);
            let Some(mut writing) = front::take(check) else {
                return Err(Wrong::Malformed.into());
            };
            let bound = writing.bind_local(check, term, type_, None, local);
            front::put(check, writing);
            bound?;
        }
        match row.gives {
            Gives::Body(body) => {
                self.name_places(check, row)?;
                Ok(check_against(check, body, expected)?.term())
            }
            Gives::Names => self.names(check, row, expected),
            Gives::Rest => Err(Wrong::Malformed.into()),
        }
    }

    /// The tuple of the names a side of an or-pattern bound, each field
    /// the place of its name: the sides give one type, which the first
    /// taken makes of its fields.
    fn names<'s>(&mut self, check: &mut Ck<'s>, row: &Row, expected: Value<Unknown>) -> Elab<Term> {
        let statement = check.run().statement;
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
            let (term, local) = self.named(check, place);
            let Place { type_, value, .. } = self.places[place];
            fields.push(crate::expression::TupleField {
                name: written,
                part: Some(crate::expression::FieldPart::Place(term)),
                type_,
                value,
                held: local,
            });
        }
        let (term, found) = crate::expression::tuple_of(check, self.node, fields, true)?;
        crate::unify::fits(check, found, expected, at_node(self.node))?;
        Ok(term)
    }

    /// A binding whose pattern has sides, `p | q = e;`: the `match` of
    /// its sides, each giving the tuple of the names it bound, and the
    /// statement that opens the tuple. The rest of the block is then
    /// read once, with the names as variables, and the block stays flat
    /// (`language/syntax.md`, Rows, Patterns in a binding).
    fn bind_sides<'s>(
        &mut self,
        check: &mut Ck<'s>,
        writing: &mut Writing<'s>,
        pattern: Node,
        expected: Value<Unknown>,
    ) -> Elab<()> {
        let node = self.node;
        let (_, motive) = crate::expression::unknown(check, Value::sort(None), node)?;
        let written = vec![Row {
            tests: vec![(0, pattern)],
            names: Vec::new(),
            gives: Gives::Names,
        }];
        let term = front::body(check, motive, |check| {
            let term = self.tree(check, written, motive)?;
            Ok(crate::expression::door(check, (term, motive)))
        })?
        .term();
        let order = self.order.take().unwrap_or_default();
        let Some((fields, signs)) = field_signs(check, motive)? else {
            return Err(Wrong::Malformed.into());
        };
        let typed = crate::expression::door(check, (term, motive));
        let subject = check.subject();
        stand_at(check, at_node(pattern));
        let statement = check.run().statement;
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
        let _ = (fields, expected);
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
    fn no_branch(&self, check: &mut Ck<'_>, place: usize, name: Option<&str>) -> Stop {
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
        check.run_mut().error(
            Code::ConstructorHasNoBranch,
            at_node(self.node),
            Message::new("no row takes a value of `{pattern}`: add a branch for it")
                .with("pattern", text(&pattern)),
        )
    }

    /// Binds the names of a row to their places, in the sequence of the
    /// front.
    fn name_places<'s>(&mut self, check: &mut Ck<'s>, row: &Row) -> Elab<()> {
        let statement = check.run().statement;
        for &(name, place) in &row.names {
            let written = statement.token_text(name);
            // A field bound under this name is the name already.
            if let Stands::Level(level) = self.places[place].at
                && check
                    .run()
                    .find_depth(written)
                    .is_some_and(|found| found as u32 == level)
            {
                continue;
            }
            let type_ = self.places[place].type_;
            stand_at(check, at_token(name));
            let (term, local) = self.named(check, place);
            let Some(mut writing) = front::take(check) else {
                return Err(Wrong::Malformed.into());
            };
            let bound = writing.bind_local(check, term, type_, Some(name), local);
            front::put(check, writing);
            bound?;
        }
        Ok(())
    }

    /// The rows of a binding, as statements of the sequence being
    /// written: the first row goes on with the block.
    fn statements<'s>(
        &mut self,
        check: &mut Ck<'s>,
        writing: &mut Writing<'s>,
        mut rows: Vec<Row>,
        expected: Value<Unknown>,
    ) -> Elab<()> {
        loop {
            rows = self.read(check, rows)?;
            let Some(first) = rows.first().filter(|row| row.gives == Gives::Rest) else {
                // The pattern of the statement is one of several sides.
                return Err(crate::expression::not_read(
                    check,
                    self.node,
                    "an or-pattern in a binding",
                ));
            };
            let Some(&(place, pattern)) = first.tests.first() else {
                let statement = check.run().statement;
                for &(name, place) in &rows[0].names {
                    let written = statement.token_text(name);
                    if let Stands::Level(level) = self.places[place].at
                        && check
                            .run()
                            .find_depth(written)
                            .is_some_and(|found| found as u32 == level)
                    {
                        continue;
                    }
                    let type_ = self.places[place].type_;
                    stand_at(check, at_token(name));
                    let (term, local) = self.named(check, place);
                    writing.bind_local(check, term, type_, Some(name), local)?;
                }
                return Ok(());
            };
            match self.kind(check, place, pattern)? {
                Kind::Through(count) => {
                    rows = self.through(check, writing, &rows, place, pattern, count)?;
                }
                Kind::Record => {
                    rows = self.open(check, writing, &rows, place, pattern, expected)?;
                }
                Kind::Variant(constructors, of) => {
                    let (all, _, _) = Self::arms(check, &rows, place, None, of, &constructors)?;
                    let Some(taken) = all[0] else {
                        return Err(Wrong::Malformed.into());
                    };
                    let others = &rows[1..];
                    let (numbers, own, default) =
                        Self::arms(check, others, place, Some(taken), of, &constructors)?;
                    let Place { type_, .. } = self.places[place];
                    let (typed, subject) = self.mention(check, place)?;
                    let term = typed.term();
                    let run = check.run();
                    let (depth, environment) = (run.scope.len(), run.writer.environment_now());
                    let mut written: Vec<(u32, Branch)> = Vec::new();
                    let mut otherwise = None;
                    let node = self.node;
                    let places = self.places.len();
                    let mut bindings = Vec::new();
                    let missing = std::cell::Cell::new(None);
                    let signs = match check.fields_at(type_, taken)? {
                        Some(telescope) => {
                            let all = check.signature(&telescope)?;
                            all[telescope.given() as usize..].to_vec()
                        }
                        None => Vec::new(),
                    };
                    stand_at(check, at_node(self.blamed(place, pattern)));
                    let taking = check.take_statement(
                        &mut writing.sequence,
                        typed,
                        &subject,
                        taken,
                        &own,
                        default,
                        |_, _, binding| bindings.push(binding),
                        |check, hypothesis| stated(check, node, &hypothesis),
                        |check, offer| {
                            check
                                .run_mut()
                                .writer
                                .stand_in(luminus_kernel::Fresh::NEW, offer.inside);
                            sync_refinement(check);
                            let branch = self.branch(check, others, &numbers, place, &offer);
                            self.places.truncate(places);
                            let run = check.run_mut();
                            run.leave(depth);
                            run.writer.stand_in(luminus_kernel::Fresh::NEW, environment);
                            match offer.arm {
                                Arm::Constructor(number) => written.push((number, branch?)),
                                Arm::Default | Arm::Motive | Arm::Respects => {
                                    otherwise = Some(branch?);
                                }
                            }
                            Ok::<_, Stop>(())
                        },
                        |_, number| {
                            missing.set(Some(number));
                            Stop::Reported
                        },
                    );
                    if let Some(number) = missing.take() {
                        let name = constructors[number as usize].name.as_deref();
                        return Err(self.no_branch(check, place, name));
                    }
                    taking?;
                    // What the statement learned holds for the rest of
                    // the block.
                    sync_refinement(check);
                    // The fields are names of the sequence, and the
                    // hypotheses after them, which have no name.
                    let first = self.places.len();
                    let held = Self::held(&rows, &all, Arm::Constructor(taken));
                    let split = self.split(check, &held, place, &signs, first, |_, _| Ok(true))?;
                    let hypotheses = bindings.split_off(signs.len());
                    let names = Self::field_names(check, &split, first, bindings.len());
                    let count = (bindings.len() + hypotheses.len()) as u32;
                    self.taken.insert(
                        place,
                        Taken::Constructor(constructors[taken as usize].name.clone()),
                    );
                    for ((binding, name), sign) in bindings.into_iter().zip(names).zip(&signs) {
                        let level = Self::door_name(check, writing, name, binding)?;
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
                    let mut types = Vec::with_capacity(hypotheses.len());
                    for hypothesis in hypotheses {
                        types.push(hypothesis_type(check, hypothesis)?);
                        Self::door_name(check, writing, None, hypothesis)?;
                    }
                    writing.sequence.push_written(Bound::Take {
                        value: term,
                        constructor: taken,
                        count,
                        hypotheses: types,
                        others: written,
                        default: otherwise,
                    });
                    rows = split;
                }
            }
        }
    }
}

/// Whether a pattern has an or-pattern in it, at any depth. O(the
/// pattern), with a stack of its own.
fn has_sides(check: &Ck<'_>, pattern: Node) -> bool {
    let statement = check.run().statement;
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
fn equal_of(check: &mut Ck<'_>, node: Node, equation: &Equation<Unknown>) -> Elab<Value<Unknown>> {
    let sides = [equation.left_type, equation.left, equation.right];
    crate::expression::equal_in_file(check, node, sides)
}

/// The proof a `match` on a class of a quotient owes, that its branch
/// gives one value for related values (`language/syntax.md`, A `match`
/// on a quotient): a local in scope of that type, or one that gives it
/// at the two values and the proof that they are related, the innermost
/// first. The answer is the type proved and the proof as a branch under
/// the three names. O(the scope) comparisons.
fn respected(
    check: &mut Ck<'_>,
    node: Node,
    names: [Value<Unknown>; 3],
    equation: &Equation<Unknown>,
) -> Elab<(Value<Unknown>, Branch)> {
    let goal = equal_of(check, node, equation)?;
    let mut bound = Vec::with_capacity(3);
    for name in names {
        let run = check.run_mut();
        bound.push((run.writer.raw().bind(), None));
        run.enter(None, name);
    }
    // The three names are the innermost of the scope and prove nothing
    // of the branch themselves.
    let outside = check.run().scope.len() - 3;
    let mut proof = None;
    for entry in (0..outside).rev() {
        let candidate = check.run().scope[entry].local;
        let Value::Local(local) = candidate else {
            continue;
        };
        let type_ = check.local_type(local);
        if check.converts_as_it_stands(type_, goal)? {
            proof = Some(write_back(check, candidate)?);
            break;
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
            check.give(&mut telescope, name)?;
        }
        if !fits {
            continue;
        }
        let result = check.result(&telescope)?;
        if check.converts_as_it_stands(result, goal)? {
            let function = write_back(check, candidate)?;
            let mut arguments = Vec::with_capacity(3);
            for name in names {
                arguments.push(write_back(check, name)?);
            }
            proof = Some(
                check
                    .run_mut()
                    .writer
                    .raw()
                    .application(function, &arguments),
            );
            break;
        }
    }
    let Some(proof) = proof else {
        return Err(check.run_mut().error(
            Code::CannotInfer,
            at_node(node),
            Message::new(
                "a `match` on a class of a quotient that gives data owes a proof that related values give one value: bind one before it, a function of two values and the proof that they are related to the `Equal` of the branch at each",
            ),
        ));
    };
    Ok((goal, check.run_mut().writer.raw().branch(&bound, proof)))
}

/// The type a branch states for a hypothesis the rule asks of: the
/// `Equal` in scope at the type and the two sides of its equation
/// (`language/syntax.md`, The hypothesis of a branch). It is made as a
/// value: the names the branch binds are not open in the builder yet, and
/// `hypothesis_type` writes it once they are.
fn stated(
    check: &mut Ck<'_>,
    node: Node,
    hypothesis: &Hypothesis<'_, Unknown>,
) -> Elab<Value<Unknown>> {
    equal_of(check, node, hypothesis.equation)
}

/// The type of a hypothesis of a branch, written under the names bound
/// before it.
fn hypothesis_type(check: &mut Ck<'_>, hypothesis: Value<Unknown>) -> Elab<Term> {
    let Value::Local(local) = hypothesis else {
        return Err(Wrong::Malformed.into());
    };
    let type_ = check.local_type(local);
    crate::expression::write_back(check, type_)
}

/// Checks a pattern that opens a record against its type: a tuple
/// pattern on a tuple, the constructor of the record on a record.
fn opens(check: &mut Ck<'_>, type_: Value<Unknown>, pattern: Node, of_tuple: bool) -> Elab<()> {
    let statement = check.run().statement;
    let written = match statement.pattern(pattern) {
        Pattern::Tuple { .. } if of_tuple => return Ok(()),
        Pattern::Tuple { .. } => {
            return Err(check.run_mut().error(
                Code::TypeMismatch,
                at_node(pattern),
                Message::new("a record is taken apart by its constructor: write `.(...)`"),
            ));
        }
        Pattern::Constructor { name, .. } => Some(statement.token_text(name)),
        _ => None,
    };
    let weak = check.weak_head(type_)?;
    let (of, known) = match check.shape(weak)? {
        (Shape::Rigid(mentioned, _), _) if !of_tuple => (
            crate::expression::address(mentioned.block),
            check
                .run()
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
        return check.run_mut().may_write(of, constructor, at_node(pattern));
    }
    Err(unknown_constructor(check, pattern, written, &known))
}

/// Refuses an or-pattern whose sides do not bind the same names.
fn same_names(check: &mut Ck<'_>, pattern: Node, sides: &[Node]) -> Elab<()> {
    let statement = check.run().statement;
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
    Err(check.run_mut().error(
        Code::NamesOfPathsDisagree,
        at_node(pattern),
        Message::new("each side of an or-pattern binds the same names"),
    ))
}
