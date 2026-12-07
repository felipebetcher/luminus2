//! A binding whose pattern has sides, `p | q = e; rest`, or with `else`,
//! which is the `match` of its rows (`sides`); the errors of a
//! constructor no row takes (`no_branch`); the names of a row bound to
//! their places on the path that goes on (`name_places`, `taken_on`); and
//! an or-pattern whose sides do not bind the same names.
//!
//! Time: O(the pattern) for each or-pattern, with a stack of its sides.

use crate::patterns::rows::{Join, Named, Place, Row, Rows, Stands, Taken};
use crate::patterns::tree::Arms;
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Name, Node, Pattern};
use luminus_checker_report::blame::text;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Stop, Stopping, name as at_name, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::call::checked::stand_at;
use luminus_checker_tokens::in_front::Writing;
use luminus_checker_tokens::search::motives::{motive_read_off, stated};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::{Code, Message};
use luminus_names::names::Constructor;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::ReadsCountKept;
use luminus_rules::TypingReads;
use luminus_rules::{Arm, Next, RestStep, Wrong};

impl Rows {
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
    pub(super) fn sides<'s>(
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
        let statement = check.checker.here.statement();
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
        let kind = check.checker.rules.count_kept().position_here().kind();
        let node = self.node;
        // The label gives the type of the block, which it reads before the
        // ends of the part the block ends are walked: their meeting is
        // decided first (`meetings.rs`).
        crate::meetings::decided_early::decided_before(check, node, writing.ends)?;
        let expected = check.typing().sequence_type(&mut writing.sequence)?;
        let mut bound = Vec::with_capacity(all.len());
        // The entry takes the subject the statement entered, so the label
        // stands in front from inside it.
        let at = check.checker.rules.counting().statement_depth();
        let made = luminus_checker_tokens::in_front::write_in_front(check, at, (), |check, ()| {
            writing.reserve(&mut check.tokens(), all.len() + 1);
            let binding =
                crate::paths::labels::label_bound(check, &mut writing.sequence, |check| {
                    Self::join_signature(
                        check,
                        (kind, node),
                        (&names, &carried, &[]),
                        (expected, false, None),
                    )
                })?;
            check.checker.scope.enter(None, binding.name());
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
            stand_at(check.tokens().checker, at_node(pattern));
            let parameters = crate::paths::labels::label_ended(
                &mut check.asking(),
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
                Some(at) => writing.entered_standing_for(
                    &mut check.tokens(),
                    name,
                    local,
                    carried[at].origin,
                ),
                None => {
                    writing.entered(&mut check.tokens(), name, local);
                }
            }
        }
        Ok(())
    }

    /// The error of the one constructor of a record, or of a tuple type,
    /// at a place no row takes: named by the type of the place.
    pub(super) fn record_has_no_branch(&self, check: &mut Checker<'_>, place: usize) -> Stop {
        let type_ = luminus_checker_report::printer::printed(check, self.places[place].type_);
        check.error_found_by(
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
    pub(super) fn no_branch(
        &self,
        check: &mut Checker<'_>,
        place: usize,
        name: Option<&str>,
    ) -> Stop {
        // The constructor of a record, which only a `match` with no row
        // looks at, is named by its type.
        if name.is_none() && !self.from.contains_key(&place) {
            return self.record_has_no_branch(&mut *check, place);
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
        check.error_found_by(
            Code::ConstructorHasNoBranch,
            self.section,
            at_node(self.node),
            Message::new("no row takes a value of `{pattern}`: add a branch for it")
                .with("pattern", text(&pattern)),
        )
    }

    /// Binds the names of a row to their places, in the sequence the path
    /// writes into, and gives each that has one its cell (`place.rs`,
    /// `binder_cells`), at `at`: the one place a name a row binds gets
    /// both, whether its leaf is a body or the rest of the block.
    pub(super) fn name_places<'s>(
        &mut self,
        check: &mut Walking<'s>,
        row: &Row,
        at: Node,
    ) -> Stopping<()> {
        let statement = check.checker.here.statement();
        for &(name, place) in &row.names {
            let written = statement.text(name);
            // A field bound under this name is the name already.
            if let Stands::Level(level) = self.places[place].at
                && check
                    .checker
                    .scope
                    .find_depth(written)
                    .is_some_and(|found| found as u32 == level)
            {
                continue;
            }
            stand_at(check.tokens().checker, at_name(name));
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
    pub(super) fn taken_on<'s>(
        &mut self,
        check: &mut Walking<'s>,
        writing: &mut Writing<'s>,
        rows: &[Row],
        (place, pattern): (usize, Node),
        (constructors, of): (&[Constructor], Option<usize>),
    ) -> Stopping<Vec<Row>> {
        let (all, _, _) = Self::arms(
            check.checker(),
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
            check.checker(),
            others,
            place,
            Some(taken),
            of,
            constructors,
            self.places[place].type_,
        )?;
        let Place { type_, value, .. } = self.places[place];
        let (typed, subject) = self.mention(check, place)?;
        let depth = check.checker.scope.entries().len();
        let abstracted = self.abstracted(check, place)?;
        let node = self.node;
        let places = self.places.len();
        let signs = match check.typing().fields_at(type_, taken)? {
            Some(telescope) => {
                let all = check.checker.rules.converting().signature(&telescope)?;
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
            written.push(writing.written(&mut check.tokens(), *name)?);
        }
        let interned: Vec<Option<luminus_rules::terms::Name>> = written
            .iter()
            .map(|written| written.map(|written| check.checker.rules.name(written)))
            .collect();
        stand_at(check.tokens().checker, at_node(self.blamed(place, pattern)));
        let asking =
            check
                .typing()
                .take_statement(&writing.sequence, typed, subject, taken, own, default);
        let asking = self.answered(&mut check.checker, place, constructors, asking)?;
        let motive = motive_read_off(
            &mut check.tokens(),
            asking.expected(),
            value,
            asking.inside(),
            abstracted,
        )?;
        let step = match asking.answer(&mut check.typing(), motive)? {
            Next::Step(step) => step,
            Next::Waits(waiting) => {
                let step =
                    luminus_checker_unification::unify::answered(&mut check.asking(), *waiting)?;
                self.answered(&mut check.checker, place, constructors, step)?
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
        let step = rest.bind(&mut check.typing(), &mut writing.sequence, interned);
        let mut step = self.answered(&mut check.checker, place, constructors, step)?;
        let mut bindings = loop {
            step = match step {
                RestStep::AsksHypothesis(asking) => {
                    let stated = stated(&mut check.tokens(), node, &asking.hypothesis())?;
                    asking.answer(&mut check.typing(), &mut writing.sequence, stated)?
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
            let level = writing.entered(&mut check.tokens(), written, binding);
            let type_ = check.checker.rules.local_type(binding);
            self.from
                .insert(self.places.len(), (place, sign.name.clone()));
            self.places.push(Place {
                at: Stands::Level(level),
                type_,
                value: binding.into(),
            });
        }
        for hypothesis in hypotheses {
            writing.entered(&mut check.tokens(), None, hypothesis);
        }
        Ok(split)
    }
}

/// Whether a pattern has an or-pattern in it, at any depth. O(the
/// pattern), with a stack of its own.
// tidy(ends): a pattern, a tree
pub(super) fn has_sides(
    here: &luminus_checker_state::here::StatementInWork<'_>,
    pattern: Node,
) -> bool {
    let statement = here.statement();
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

/// Refuses an or-pattern whose sides do not bind the same names.
// tidy(ends): the sides of a pattern, trees
pub(super) fn same_names(check: &mut Checker<'_>, pattern: Node, sides: &[Node]) -> Stopping<()> {
    let statement = check.here.statement();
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
    Err(check.error(
        Code::NamesOfPathsDisagree,
        at_node(pattern),
        Message::new("each side of an or-pattern binds the same names"),
    ))
}

/// Whether a row's pattern has sides anywhere: its sides are rows of
/// their own, which may take one body on several paths. O(the nodes of
/// the patterns).
pub(super) fn has_alternatives(check: &Walking<'_>, rows: &[Row]) -> bool {
    rows.iter().any(|row| {
        row.tests
            .iter()
            .any(|test| has_sides(&check.checker.here, test.pattern))
    })
}

/// LUS2056 where the type of a name a row binds names what one path to
/// it has of its own.
pub(super) fn paths_disagree(check: &mut Checker<'_>, at: Node) -> Stop {
    check.error(
        Code::NamesOfPathsDisagree,
        at_node(at),
        Message::new(
            "this body is taken on several paths, and the type of a name its row binds names what one path has of its own: name the parts in each branch",
        ),
    )
}
