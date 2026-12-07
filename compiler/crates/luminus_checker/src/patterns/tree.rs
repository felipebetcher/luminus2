//! The rows written as one tree (`tree`): at each split, the arms of the
//! constructors that have rows, each the tree of the rows it holds walked
//! under the refinement of its path (`split_driven`), and the default
//! arm; the leaf, the row taken (`leaf`). Whether the rows split the
//! scrutinee, and what that split waits on (`splits`, `split_waits`).
//!
//! Time: each split reads every row once, O(rows × their tests), and a
//! row is copied into the branch of each constructor it does not rule
//! out; a body is walked once.

use crate::calls::written::call_with;
use crate::patterns::quotient::respected;
use crate::patterns::rows::{Gives, Kind, Place, Root, Row, Rows, Stands, Taken, Toward, in_block};
use crate::walk::entries::check_against;
use crate::walk::root::Walking;
use luminus_abstract_syntax::{Branch, Head, Node, Pattern, Statement};
use luminus_checker_report::printer::field_signs;
use luminus_checker_state::checker::Checker;
use luminus_checker_state::checker::{Stopping, node as at_node};
use luminus_checker_state::holder::HoldsChecker;
use luminus_checker_tokens::call::called::unknown_constructor;
use luminus_checker_tokens::call::checked::stand_at;
use luminus_checker_tokens::in_front::Writing;
use luminus_checker_tokens::search::motives::{abstracts, motive_read_off, stated};
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_unification::operands::Operand;
use luminus_checker_unification::view::HoldsAsking;
use luminus_diagnostics::{Code, Message};
use luminus_names::names::Constructor;
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::terms::ConstructorNumber;
use luminus_rules::{
    Arm, BranchPart, Expected, Fresh, MatchEnds, Nesting, Offer, Refusal, SplitKind, SplitStep,
    Typed, Value, Wrong,
};
use luminus_structures::Map;

impl Rows {
    /// The rows written as one tree, whose leaf is the body of the row
    /// taken or, on the path of the row that goes on, the rest of the
    /// block. On that path each split is a statement of the block's
    /// sequence and the walk goes on in the same loop, so a chain of
    /// patterns stays flat; every other split writes a term, whose
    /// branches are trees of their own. The answer is the term, and none
    /// on the path that goes on.
    pub(super) fn tree<'s>(
        &mut self,
        check: &mut Walking<'s>,
        mut rows: Vec<Row>,
        toward: Toward,
    ) -> Stopping<Option<Typed>> {
        loop {
            rows = self.read(&mut check.checker, rows)?;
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
    pub(super) fn value<'s>(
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
                match Self::constructors(check.checker(), self.places[place].type_)? {
                    Some(variant) => variant,
                    None => return Err(self.record_has_no_branch(&mut check.checker, place)),
                }
            }
            kind @ (Kind::Record | Kind::Through(_) | Kind::Variant(..)) => kind,
        };
        match kind {
            kind @ (Kind::Record | Kind::Through(_)) => {
                let depth = check.checker.scope.entries().len();
                let mut writing = Writing::new(&mut check.tokens(), 1, Some(expected));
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
                writing.finish(&mut check.tokens(), depth, body?)
            }
            Kind::Variant(constructors, of) => {
                let (numbers, own, default) = Self::arms(
                    check.checker(),
                    &rows,
                    place,
                    None,
                    of,
                    &constructors,
                    self.places[place].type_,
                )?;
                let value = self.places[place].value;
                let (typed, subject) = self.mention(check, place)?;
                let depth = check.checker.scope.entries().len();
                let abstracted = self.abstracted(check, place)?;
                let node = self.node;
                let places = self.places.len();
                stand_at(check.tokens().checker, at_node(self.blamed(place, pattern)));
                let asking = check
                    .typing()
                    .eliminate(Fresh::NEW, typed, &subject, own, default);
                let asking = self.answered(&mut check.checker, place, &constructors, asking)?;
                let motive = motive_read_off(
                    &mut check.tokens(),
                    expected,
                    value,
                    asking.inside(),
                    abstracted,
                )?;
                let step = asking.answer(&mut check.typing(), motive);
                let step = self.answered(&mut check.checker, place, &constructors, step)?;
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
                            check.checker.scope.leave(depth);
                            asking.answer(&mut check.typing(), proved?)?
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
    pub(super) fn abstracted(&self, check: &mut Walking<'_>, place: usize) -> Stopping<bool> {
        let Place { type_, value, .. } = self.places[place];
        let abstracted = abstracts(check.checker(), value, type_)?;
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
    pub(super) fn split_driven<'s, K: SplitKind>(
        &mut self,
        check: &mut Walking<'s>,
        mut step: SplitStep<K>,
        arms: &Arms<'_>,
    ) -> Stopping<K::Ends> {
        let node = self.node;
        loop {
            let next = match step {
                SplitStep::AsksHypothesis(asking) => {
                    let stated = stated(&mut check.tokens(), node, &asking.hypothesis())?;
                    asking.answer(&mut check.typing(), stated)
                }
                SplitStep::AsksBranch(mut asking) => {
                    // The split took the place before its first branch.
                    if arms.place == 0 {
                        self.paths_begin(check)?;
                    }
                    let offer = asking.offer(&check.typing())?;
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
                    check.checker.scope.leave(arms.depth);
                    asking.answer(&mut check.typing(), branch?)
                }
                SplitStep::Waits(waiting) => {
                    luminus_checker_unification::unify::answered(&mut check.asking(), *waiting)?
                }
                SplitStep::Ends(ends) => return Ok(ends),
            };
            step = self.answered(&mut check.checker, arms.place, arms.constructors, next)?;
        }
    }

    /// What a step of the rule of a split answers, with its
    /// refusal of a constructor that fits and has no branch said as the
    /// rows name it (LUS2014).
    pub(super) fn answered<T>(
        &self,
        check: &mut Checker<'_>,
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
                Err(self.no_branch(&mut *check, place, name))
            }
            Err(refusal) => Err(refusal.into()),
        }
    }

    /// The constructor each row names at a place, none for a row that
    /// tests nothing there; which constructors have rows of their own,
    /// in order; and whether a row tests nothing there. `but` is a
    /// constructor that is left out of those. O(the rows), beside one
    /// table of the names of the constructors.
    pub(super) fn arms(
        check: &mut luminus_checker_state::checker::Checker<'_>,
        rows: &[Row],
        place: usize,
        but: Option<ConstructorNumber>,
        of: Option<usize>,
        constructors: &[Constructor],
        type_: Value,
    ) -> Stopping<(Vec<Option<ConstructorNumber>>, Vec<ConstructorNumber>, bool)> {
        let statement = check.here.statement();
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
                    return Err(check.error_found_by(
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
            check.may_write(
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
    pub(super) fn held(rows: &[Row], numbers: &[Option<ConstructorNumber>], arm: Arm) -> Vec<Row> {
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
    // tidy(as_it_stands): the value of a place of the rows, as made: the scrutinee, the local a
    // binder bound or a field of one; whether it is a local of the scope is a question of its form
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
            check.checker.scope.enter(None, *hypothesis);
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
            (Place { value, .. }, Some(_))
                if let Some(local) = value.as_it_stands().local()
                    && check.checker.scope.locals().contains_key(&local) =>
            {
                Some((self.root.take(), self.root_is))
            }
            (
                Place {
                    at: Stands::Root, ..
                },
                Some(given_back),
            ) if path.is_some() && self.address.is_none() => {
                check.typing().given_up(given_back);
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
                check.typing().given_up(given_back);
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
        check.tokens.enter_unreached(dead);
        let ends = self.ends(check);
        let body = luminus_checker_tokens::in_front::body(check, (expected, ends), |check| {
            check.nested(|check| self.value(check, inner, expected))
        });
        check.tokens.leave_unreached(dead);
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
                        // block around it (`path_end.rs`).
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
        let statement = check.checker.here.statement();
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
            let part = crate::loops::handed::current_standing(check.checker(), origin)?;
            operands.push(Operand::Walked { node: body, part });
        }
        stand_at(check.tokens().checker, at_node(body));
        let subject = check.checker.rules.counting().subject();
        let function = check.typing().variable(Fresh::NEW, local)?;
        // The facts of the path, which the call leaves out, are proved
        // here, where the hypotheses of the path are in scope.
        let called = crate::statement_end::ends::ended(check, |check| {
            call_with(check, body, function, subject, operands, None)
        })?;
        luminus_checker_tokens::call::checked::checked(&mut check.tokens(), body, called, expected)
    }
}

/// What the driver of a split reads of the rows around it: the rows its
/// branches hold, the constructor each names, the place taken apart and
/// its constructors, whether the rows of a branch are told which
/// constructor took the place, and the depth of the scope and the places
/// to come back to after each branch.
pub(super) struct Arms<'r> {
    pub(super) rows: &'r [Row],
    pub(super) numbers: &'r [Option<ConstructorNumber>],
    pub(super) place: usize,
    pub(super) constructors: &'r [Constructor],
    pub(super) names_taken: bool,
    pub(super) depth: usize,
    pub(super) places: usize,
}

/// Whether the rows split the scrutinee, and so read its type: a row
/// tests a constructor or a tuple on it, through the sides of an
/// or-pattern, or there is no row, and a `match` with none looks at it
/// still. Rows that only name it read nothing of it, as a binding by a
/// name does not. `rest` is the pattern of a binding. O(the heads of the
/// patterns).
// tidy(ends): a pattern, a tree
pub(super) fn splits(statement: Statement<'_>, branches: &[Branch], rest: Option<Node>) -> bool {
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
/// keeps its step on the unknown (`matches.rs`, `match_on`); a
/// binding by a pattern, whose rest of the block reads what it takes
/// apart, reads it where its statement ends (`block.rs`). `rest` is
/// the pattern of a binding. O(what `fits_wait` costs).
pub(crate) fn split_waits(
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    type_: Value,
    value: Value,
    branches: &[Branch],
    rest: Option<Node>,
) -> Stopping<Option<luminus_rules::terms::Unknown>> {
    if !splits(check.checker.here.statement(), branches, rest) {
        return Ok(None);
    }
    if let Some(on) = check.checker.rules.converting().waits_on(type_)? {
        return Ok(Some(on));
    }
    if opened_by_fields(check.checker(), type_)? {
        return Ok(None);
    }
    if let Some(on) = check.checker.rules.converting().waits_on(value)? {
        return Ok(Some(on));
    }
    let patterns: Vec<Node> = rest
        .into_iter()
        .chain(branches.iter().map(|branch| branch.pattern))
        .collect();
    fits_wait(&mut check.asking(), type_, value, &patterns)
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
    check: &mut luminus_checker_unification::view::Asking<'_, '_>,
    type_: Value,
    value: Value,
    patterns: &[Node],
) -> Stopping<Option<luminus_rules::terms::Unknown>> {
    let stands = luminus_checker_unification::shapes::Stands::AsItStands;
    let Some((asked, _)) =
        luminus_checker_unification::shapes::called(&mut check.asking(), stands, type_)?
    else {
        return Ok(None);
    };
    let Some(constructors) = check
        .checker
        .members
        .constructors(asked.block, asked.member)
    else {
        return Ok(None);
    };
    let names: Vec<Option<String>> = constructors
        .iter()
        .map(|constructor| constructor.name.clone())
        .collect();
    let statement = check.checker.here.statement();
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
    let environment = check.checker.rules.writer().environment_now();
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
fn opened_by_fields(
    check: &mut luminus_checker_state::checker::Checker<'_>,
    type_: Value,
) -> Stopping<bool> {
    Ok(field_signs(check, type_)?.is_some()
        && check.rules.converting().equal_sides(type_)?.is_none())
}
