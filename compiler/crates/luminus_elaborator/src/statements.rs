//! A block and its statements (`language/syntax.md`, Blocks).
//!
//! A block is a loop over its statements, each by the rule of a statement
//! of a sequence, and is written as one sequence. A pattern that takes a
//! tuple or a record apart is one statement that opens the value, and a
//! pattern inside it one more statement on that field, so patterns are
//! flat in the sequence whatever their nesting. A `match` on a record is
//! written the same way, since a record is taken apart by its fields
//! alone. A block with no value gives the tuple of no field.
//!
//! The names of a block fill the frames of the kernel's sequence in
//! chunks, since how many names a pattern binds is known only once the
//! type of its value is: each chunk is twice the one before, so a name is
//! found through O(log statements) frames while the block is elaborated,
//! and the sequence written is one, whose names the kernel holds in one
//! frame.
//!
//! The sequence of a block is held by the front while a statement's value
//! is walked (`front.rs`), and taken to add the statement once it is. A
//! binder of the block, or of the function, lambda or branch whose body
//! the block is, that has a cell gets it where it is bound (`places.rs`).
//!
//! Time: O(1) for each statement beside the walk of its parts, and
//! O(log statements) for each name found while the block is elaborated.

use luminus_diagnostics::{Code, Message};

use luminus_kernel::{Expected, Fresh, Refusal, Sequence, Shape, Standing, Typed, Value};
use luminus_syntax::{Children, Expression, Node, Pattern, StatementForm, Token};
use luminus_terms::Class;

use crate::constructors::{Which, construct, marked_type};
use crate::elaboration::{Elab, Elaborator, Stop, blame, node as at_node, token as at_token};
use crate::expression::{
    check_against, checked, infer, not_built, operand, role_mention, stand_at, text, unknown_at,
    with_its_type, written_type,
};
use crate::front::{self, Front, named};
use crate::marks::{Marking, marking};
use crate::names::Stands;
use crate::paths::{Leaves, leave};
use crate::roles::Role;
use crate::tuples::tuple;
use crate::unify::{Since, settle_statement};
use crate::unknowns::Purpose;

/// The statements of a block being written as one sequence, and the frame
/// of the kernel's sequence its names fill.
pub(crate) struct Writing<'s> {
    pub(crate) sequence: Sequence,
    /// The names the statement in work bound, to refuse one bound twice.
    in_statement: Vec<&'s str>,
    /// What the parts bound in front of its statements hold: where one
    /// gives a new value, or leans on a member not decided yet, the
    /// sequence does, to whatever it stands in.
    pub(crate) holds: luminus_kernel::Holds,
    /// Where the statement in work began: what is bound in front of it
    /// stands there (`Check::front_opens`).
    pub(crate) statement: luminus_kernel::StatementDepth,
    /// Which sequence of the definition it is: a statement reserved in
    /// front in it is settled once its part is walked (`front::settle`).
    pub(crate) serial: u32,
    /// How deep the scope was where it began.
    pub(crate) depth: usize,
    /// The part in work the block of the sequence ends, where it ends
    /// one (`writes.rs`, `hand_on`).
    pub(crate) ends: Option<usize>,
    /// Whether a block with no statement of its own stands in the
    /// statement in work: its value is a part of that statement, and a
    /// name given to it is bound in front of it, not after it.
    pub(crate) lent: bool,
}

impl<'s> Writing<'s> {
    /// A sequence of `names` names or more, of the type expected of it
    /// where one is.
    pub(crate) fn new(
        check: &mut Elaborator<'s>,
        names: usize,
        expected: Option<Expected>,
    ) -> Self {
        let run = &mut check.elaboration;
        let serial = run.sequences_ended.len() as u32;
        run.sequences_ended.push(false);
        Self {
            sequence: check.sequence(Fresh::NEW, expected, names.max(1)),
            in_statement: Vec::new(),
            holds: luminus_kernel::Holds::default(),
            statement: check.statement_depth(),
            serial,
            depth: check.elaboration.scope.len(),
            lent: false,
            ends: None,
        }
    }

    /// Makes room for `names` more names: where the frame has none left,
    /// a frame twice as large goes on inside it.
    pub(crate) fn reserve(&mut self, check: &mut Elaborator<'s>, names: usize) {
        check.room(&mut self.sequence, names);
    }

    /// A statement that binds a part the walk makes in its value, of a
    /// type found for it, to a name or to none: a place a pattern took.
    /// The answer is the level of its binder.
    pub(crate) fn bind_place(
        &mut self,
        check: &mut Elaborator<'s>,
        value: impl FnOnce(&mut Elaborator<'s>) -> Elab<Typed>,
        type_: Value,
        mark: Option<Class>,
        name: Option<Token>,
    ) -> Elab<u32> {
        let written = self.written(check, name)?;
        let binding = self.bound(check, value, type_, mark, written)?;
        Ok(self.entered(check, written, binding))
    }

    /// A statement that binds a value written back to a name of the
    /// scope, which it hides from here on: where a branch learns that a
    /// variable is a value and the term cannot say so, the name of the
    /// variable is bound to the value.
    pub(crate) fn bind_in_place_of(
        &mut self,
        check: &mut Elaborator<'s>,
        value: Value,
        type_: Value,
        written: &'s str,
        mark: Option<Class>,
    ) -> Elab<()> {
        let binding = self.bound(
            check,
            |check| {
                let of = check.written_typed(type_)?;
                let asked = check.as_expected(&of)?;
                Ok(crate::unify::written_back(check, value, asked)?)
            },
            type_,
            mark,
            Some(written),
        )?;
        check.elaboration.enter(Some(written), binding);
        Ok(())
    }

    /// The statement that binds what `value` makes where the statement
    /// stands, of a type, held as a mark says, and the binding the rule
    /// gives it.
    fn bound(
        &mut self,
        check: &mut Elaborator<'s>,
        value: impl FnOnce(&mut Elaborator<'s>) -> Elab<Typed>,
        type_: Value,
        mark: Option<Class>,
        written: Option<&'s str>,
    ) -> Elab<Value> {
        self.reserve(check, 1);
        let declaring = check.bind_type(Fresh::NEW, mark, false);
        let written_type = check.written_typed(type_)?;
        let binding = declaring.answer(check, Some(written_type))?;
        let value = value(check)?;
        let valued = binding.answer(check, value)?;
        let valued = crate::unify::next(check, valued)?;
        let name = written.map(|written| check.writer_mut().name(written));
        Ok(valued.bound(check, &mut self.sequence, name)?)
    }

    /// The text of a name a pattern binds, refused where the pattern binds
    /// it twice.
    pub(crate) fn written(
        &mut self,
        check: &mut Elaborator<'s>,
        name: Option<Token>,
    ) -> Elab<Option<&'s str>> {
        let run = &mut check.elaboration;
        let written = name.map(|name| run.statement.token_text(name));
        if let (Some(name), Some(written)) = (name, written) {
            if self.in_statement.contains(&written) {
                return Err(run.error_found_by(
                    Code::NameDefinedTwice,
                    "syntax.md#match",
                    at_token(name),
                    Message::new("`{name}` is bound twice by this pattern")
                        .with("name", text(written)),
                ));
            }
            self.in_statement.push(written);
        }
        Ok(written)
    }

    /// Brings into scope a name the rule of a statement bound, whose
    /// binder the rule opened. The answer is the level of the binder, by
    /// which it is mentioned.
    pub(crate) fn entered(
        &mut self,
        check: &mut Elaborator<'s>,
        written: Option<&'s str>,
        binding: Value,
    ) -> u32 {
        let run = &mut check.elaboration;
        let level = run.scope.len() as u32;
        run.enter(written, binding);
        level
    }

    /// Enters a binding of the sequence that stands for a local handed
    /// on (`loops.rs`, `Handed`).
    pub(crate) fn entered_standing_for(
        &mut self,
        check: &mut Elaborator<'s>,
        written: Option<&'s str>,
        binding: Value,
        origin: luminus_kernel::Local,
    ) {
        check
            .elaboration
            .enter_standing_for(written, binding, None, origin);
    }

    /// The sequence of the statements over a result, and the scope as it
    /// was at `depth`.
    pub(crate) fn finish(
        self,
        check: &mut Elaborator<'s>,
        depth: usize,
        result: Typed,
    ) -> Elab<Typed> {
        // A part bound in front was counted as bound for the statement
        // it stood in. The statement that names it is of this sequence,
        // which the rules read as they read any statement whose value
        // is a new one: what holds a new value gives one, and what
        // leans on a member not decided yet leans on it too.
        let mut holds = self.holds;
        let run = &mut check.elaboration;
        run.sequences_ended[self.serial as usize] = true;
        let serial = self.serial;
        run.logs.held_late.retain(|(of, verdict, members)| {
            if *of == serial {
                holds.join(*verdict, members);
            }
            *of != serial
        });
        // A statement reserved in it whose part is not walked yet is a
        // call whose verdict is not known: the sequence leans on it.
        for &(of, unknown) in &run.reservations_open {
            if of == serial {
                holds.join(
                    luminus_kernel::Verdict::Undecided,
                    &[luminus_kernel::Leaned::Reserved(unknown)],
                );
            }
        }
        check.gives(&holds);
        let ended = check
            .sequence_ends(Fresh::NEW, self.sequence, result)
            .map_err(Stop::from)
            .and_then(|ended| crate::unify::next(check, ended));
        check.elaboration.leave(depth);
        ended
    }

    /// Starts a new statement: a name may be bound once in each.
    pub(crate) fn new_statement(&mut self) {
        self.in_statement.clear();
    }
}

/// A block: its statements in a loop, each by the rule of a statement of
/// a sequence, then its value, against the type expected where there is
/// one. O(1) for each statement beside its walk, and no nesting for their
/// number.
pub(crate) fn block<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    items: Children<'s>,
    has_value: bool,
    expected: Option<Expected>,
) -> Elab<Typed> {
    let mut items: Vec<Node> = items.collect();
    let mut value = if has_value { items.pop() } else { None };
    // A jump that ends a block as its last statement ends it as its
    // value would (`language/values.md`, `loop`).
    if value.is_none()
        && let Some(&last) = items.last()
        && let StatementForm::Expression(jump) = check.elaboration.statement.statement(last)
        && crate::loops::is_jump(check, jump)
    {
        items.pop();
        value = Some(jump);
    }
    block_in(check, node, items, value, expected)
}

/// Replays the count of the statement just finished (`luminus_kernel`,
/// `Check::count_finished`), where the replay reads it as the replay of
/// the whole definition would: where its block is a part of no statement
/// of another, so the parts being walked around it stand where they are
/// walked, and every unknown made so far is solved, so no class it reads
/// waits. Else it is replayed with a later statement, or where the
/// definition is whole. O(the sequences open), beside the replay.
fn count_finished(check: &mut Elaborator<'_>) {
    if check.limits().tuning.replayed != luminus_kernel::Replayed::AtEachStatement {
        return;
    }
    let sequences = check
        .elaboration
        .context
        .iter::<Front>()
        .filter(|(_, front)| matches!(front, Front::Writing(_) | Front::Closed))
        .count();
    if sequences != 1 {
        return;
    }
    let seen = crate::elaboration::solved_so_far(check);
    let solved = seen.is_some_and(|seen| crate::elaboration::unknowns(check).seen_solved_to(seen));
    check.count_finished(solved);
}

/// A block's statements, then its value: where it is an end of a part in
/// work, what that part's end gives (`paths.rs`, `leave`).
fn block_in<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    items: Vec<Node>,
    value: Option<Node>,
    expected: Option<Expected>,
) -> Elab<Typed> {
    // The binders of the function, lambda or branch whose body the block
    // is that have a cell get it at its head (`places.rs`).
    let owed = crate::places::body_binders(check, node);
    if items.is_empty() && owed.is_empty() {
        // What the value leaves out is answered by a hypothesis while the
        // scope of the block stands; the rest waits for the statement
        // around the block.
        let since = Since::begin(check);
        let depth = check.elaboration.scope.len();
        let lent = lend(check, true);
        let written = leave(check, node, value, Leaves::Block(depth), expected);
        lend(check, lent);
        crate::unify::settle_hypotheses(check, since)?;
        return written;
    }
    let run = &check.elaboration;
    let depth = run.scope.len();
    // A name the block binds to a module is bound to the end of the
    // block.
    let aliases = run.aliases;
    // The block is a front: a part of a statement, or of its value, that
    // gives a new value is bound in it.
    let mut writing = Writing::new(check, items.len(), expected);
    writing.ends = crate::writes::ends_at(check, node);
    check.elaboration.context.push(Front::Writing(writing));
    let mut walked = Ok(());
    if !owed.is_empty() {
        let begun = check.statement_depth();
        if let Some(Front::Writing(writing)) =
            check.elaboration.context.last_mut::<crate::front::Front>()
        {
            writing.statement = begun;
        }
        let since = Since::begin(check);
        walked = crate::places::binder_cells(check, node, &owed)
            .and_then(|()| settle_statement(check, since))
            .map_err(|stop| blame(check, stop, at_node(node)));
    }
    for item in items {
        if walked.is_err() {
            break;
        }
        let first = check.elaboration.scope.len();
        let begun = check.statement_depth();
        if let Some(Front::Writing(writing)) =
            check.elaboration.context.last_mut::<crate::front::Front>()
        {
            writing.statement = begun;
        }
        let since = Since::begin(check);
        let thawed = check.elaboration.logs.thawed.len();
        let cased = check.elaboration.logs.cased.len();
        walked = statement(check, item)
            .and_then(|()| settle_statement(check, since))
            .and_then(|()| crate::tokens::refrozen(check, thawed))
            .and_then(|()| crate::tokens::rejoined(check, cased))
            // A cell of a value in no place ends with its statement.
            .and_then(|()| crate::cells::ended_with_statement(check, item, first))
            .map_err(|stop| blame(check, stop, at_node(item)));
        if walked.is_err() {
            break;
        }
        count_finished(check);
    }
    // A statement that takes a value apart with other branches gave the
    // block the type those branches have.
    let expected = match check.elaboration.context.last::<crate::front::Front>() {
        Some(Front::Writing(writing)) => writing.sequence.expected(),
        _ => None,
    };
    // The block's value leaves it, and the cells it bound end on the way
    // (`paths.rs`).
    let walked = walked.and_then(|()| {
        let since = Since::begin(check);
        let written = leave(check, node, value, Leaves::Block(depth), expected)?;
        crate::unify::settle_hypotheses(check, since)?;
        Ok(written)
    });
    check.elaboration.aliases = aliases;
    let Front::Writing(writing) = check.elaboration.context.pop::<Front>() else {
        return Err(luminus_kernel::Wrong::Malformed.into());
    };
    writing.finish(check, depth, walked?)
}

/// Says whether the sequence in work is lent to a block with no
/// statement of its own (`Writing::lent`), and gives what it said before.
fn lend(check: &mut Elaborator<'_>, lent: bool) -> bool {
    match check.elaboration.context.last_mut::<crate::front::Front>() {
        Some(Front::Writing(writing)) => std::mem::replace(&mut writing.lent, lent),
        Some(Front::Body(_, _, _, body)) => std::mem::replace(body, lent),
        _ => false,
    }
}

/// The sequence of the block in work, taken to add a statement to it.
pub(crate) fn writing<'s>(check: &mut Elaborator<'s>) -> Elab<Writing<'s>> {
    front::take(check).ok_or_else(|| luminus_kernel::Wrong::Malformed.into())
}

/// Whether a value takes the type expected of it, where a `Unit` is
/// expected and it is asked whether it has one: a constructor and a hole
/// do, and a block and a `match` hand the type on to what they end in,
/// which is asked there. Any other is walked first and LUS2027 where it
/// is no `Unit`.
pub(crate) fn takes_its_type(check: &Elaborator<'_>, value: Node) -> bool {
    matches!(
        check.elaboration.statement.expression(value),
        Expression::Constructor { .. }
            | Expression::UnnamedConstructor { .. }
            | Expression::Hole
            | Expression::Block { .. }
            | Expression::Match { .. }
    )
}

/// The term and the type of what a block ends in (`language/syntax.md`,
/// Blocks). A block with no value is, where a type is expected, the
/// value of that type with every entry left out: the tuple, or the one
/// constructor of a `type`, each field found as a binder left out is.
/// Where nothing is expected it is the value of `Unit`. A value given
/// where the `Unit` of a function with no `->` is expected, and that is
/// no `Unit`, is LUS2027. A tuple where the type expected is an unknown
/// gives its own type, which solves the unknown: the motive of a `match`
/// or the value of a meeting is solved by an end (`language/syntax.md`,
/// `match`, The motive), and a tuple, which waits for the type expected
/// of it elsewhere, would wait on what only it fixes.
pub(crate) fn block_value(
    check: &mut Elaborator<'_>,
    node: Node,
    value: Option<Node>,
    expected: Option<Expected>,
) -> Elab<Typed> {
    match (value, expected) {
        (Some(value), Some(expected))
            if matches!(
                check.elaboration.statement.expression(value),
                Expression::Tuple { .. }
            ) && check.waits_on(expected.type_())?.is_some() =>
        {
            let typed = infer(check, value)?;
            checked(check, value, typed, expected)
        }
        (Some(value), Some(expected)) => {
            if !takes_its_type(check, value)
                && matches!(check.is_the_unit(expected.type_()), Ok(true))
            {
                let typed = infer(check, value)?;
                if !matches!(check.is_the_unit(typed.type_()), Ok(true) | Err(_)) {
                    return Err(check.elaboration.error_found_by(
                        Code::BlockHasValue,
                        "syntax.md#blocks",
                        at_node(value),
                        Message::new("no value is expected here: end the statement with `;`"),
                    ));
                }
                return checked(check, value, typed, expected);
            }
            check_against(check, value, expected)
        }
        (Some(value), None) => infer(check, value),
        (None, None) => unit(check, node),
        (None, Some(expected)) => {
            // The body of a lambda with an environment closes it before
            // its end meets the result, which may be of its type
            // (`environment.rs`).
            if check.elaboration.of_statement.body == Some(node) {
                crate::environment::closes(check)?;
            }
            let weak = check.weak_head(expected.type_())?;
            match check.shape(weak)? {
                // A body that ends with no value leaves every field of a
                // result tuple out; in a branch no value reaches, it is
                // the refutation of the branch.
                (Shape::TupleType, _) => {
                    let dead = check.elaboration.unreached > 0;
                    match dead
                        .then(|| refuted_body(check, node, expected, true))
                        .transpose()?
                    {
                        Some(Some(typed)) => Ok(typed),
                        _ => tuple(check, node, std::iter::empty(), expected),
                    }
                }
                (Shape::Rigid(..), _) if alone(check, weak)?.is_some() => {
                    construct(check, node, expected, Which::Only, None)
                }
                (Shape::Unknown { .. }, _) => {
                    let typed = unit(check, node)?;
                    checked(check, node, typed, expected)
                }
                // Where the hypotheses in scope contradict, the body is
                // the refutation.
                _ => match refuted_body(check, node, expected, check.elaboration.unreached > 0)? {
                    Some(typed) => Ok(typed),
                    None => Err(no_value(check, node)),
                },
            }
        }
    }
}

/// The constructor a value of a type is of, told by the type alone: the
/// one it has, or the one its indices leave that can be built
/// (`Check::alone`). None where it waits. It reads the indices where it
/// stands (`heads::where_it_stands`).
pub(crate) fn alone(check: &mut Elaborator<'_>, type_: Value) -> Elab<Option<u32>> {
    match crate::heads::refusing_where_it_stands(check, |check| check.alone(type_))? {
        Ok(alone) => Ok(alone),
        Err(Refusal::Stuck(_)) => Ok(None),
        Err(Refusal::Wrong(wrong) | Refusal::Differs(wrong, _)) => Err(wrong.into()),
    }
}

/// A body with no value where the hypotheses in scope contradict
/// (`language/syntax.md`, A branch that contradicts): the `match` with no
/// branch on a hole of `Empty` the contradiction decides where it stands
/// (`deciders.rs`), written by the rule of a `match`, so the count reads
/// that the path ends there and excuses what it leaves, as the kernel's
/// walk of the finished term reads it. In a branch for a constructor
/// unification leaves out, whose hypotheses contradict, the hole may be
/// decided only at the end of the statement, as the binder of `absurd()`
/// is: `dead` says the body is in such a branch. None elsewhere.
pub(crate) fn refuted_body(
    check: &mut Elaborator<'_>,
    node: Node,
    expected: Expected,
    dead: bool,
) -> Elab<Option<Typed>> {
    use crate::elaboration::Tried;
    let Some(empty) = role_mention(check, Role::Empty)? else {
        return Ok(None);
    };
    let tried = crate::elaboration::attempt(check, |check| {
        let asked = check.as_expected(&empty)?;
        let (hole, proof) = unknown_at(check, asked, at_node(node), Purpose::Hole { owed: None })?;
        let empty_type = asked.type_();
        let decided = crate::deciders::contradicted(check, hole, empty_type, at_node(node))?;
        if !decided && !dead {
            return Ok(Tried::GivenUp(()));
        }
        let subject = check.subject();
        let asking = check.eliminate(Fresh::NEW, proof, &subject, Vec::new(), false)?;
        let mut step: luminus_kernel::SplitStep<luminus_kernel::OfMatch> =
            asking.answer(check, luminus_kernel::Motive::Constant(expected))?;
        loop {
            step = match step {
                luminus_kernel::SplitStep::AsksHypothesis(asking) => {
                    let stated = crate::rows::stated(check, node, &asking.hypothesis())?;
                    asking.answer(check, stated)?
                }
                luminus_kernel::SplitStep::Waits(waiting) => {
                    crate::unify::answered(check, *waiting)??
                }
                luminus_kernel::SplitStep::Ends(luminus_kernel::MatchEnds::Typed(typed)) => {
                    return Ok(Tried::Kept(typed));
                }
                luminus_kernel::SplitStep::AsksBranch(_) | luminus_kernel::SplitStep::Ends(_) => {
                    return Err(luminus_kernel::Wrong::Malformed.into());
                }
            };
        }
    })?;
    Ok(match tried {
        Tried::Kept(typed) => Some(typed),
        Tried::GivenUp(()) => None,
    })
}

/// A statement of `Empty` the contradiction in scope decides, bound where
/// the walk stands: the path then holds a value of a type no constructor
/// of which can be built, so it has ended there and what it leaves is
/// excused (`language/syntax.md`, A branch that contradicts; the count's
/// `never_returns`). False, with nothing bound, where the hypotheses in
/// scope do not contradict. O(one decided goal).
pub(crate) fn contradiction_bound(check: &mut Elaborator<'_>, node: Node) -> Elab<bool> {
    use crate::elaboration::Tried;
    let Some(empty) = role_mention(check, Role::Empty)? else {
        return Ok(false);
    };
    let tried = crate::elaboration::attempt(check, |check| {
        let mut decided = false;
        let mut walk = |check: &mut Elaborator<'_>| {
            let asked = check.as_expected(&empty)?;
            let (hole, proof) =
                unknown_at(check, asked, at_node(node), Purpose::Hole { owed: None })?;
            decided = crate::deciders::contradicted(check, hole, asked.type_(), at_node(node))?;
            Ok(proof)
        };
        bind_walked(check, node, &mut walk)?;
        Ok(match decided {
            true => Tried::Kept(()),
            false => Tried::GivenUp(()),
        })
    })?;
    Ok(matches!(tried, Tried::Kept(())))
}

/// The error of a block with no value where the type expected has no
/// value with every entry left out.
pub(crate) fn no_value(check: &mut Elaborator<'_>, node: Node) -> Stop {
    check.elaboration.error_found_by(
        Code::BlockHasNoValue,
        "syntax.md#blocks",
        at_node(node),
        Message::new(""),
    )
}

/// The prelude's `Unit` as a type, typed by the rule of a mention.
pub(crate) fn unit_typed(check: &mut Elaborator<'_>, node: Node) -> Elab<Typed> {
    match role_mention(check, Role::Unit)? {
        Some(unit) => Ok(unit),
        None => Err(check.elaboration.error_found_by(
            Code::UnknownName,
            "library.md#roles",
            at_node(node),
            Message::new(
                "a function with no `->` and a block with no value read the role `Unit`, which no declaration of this run plays",
            ),
        )),
    }
}

/// The value of `Unit` and its type: what a block with no value is where
/// nothing is expected of it.
pub(crate) fn unit(check: &mut Elaborator<'_>, node: Node) -> Elab<Typed> {
    let type_ = unit_typed(check, node)?;
    let expected = check.as_expected(&type_)?;
    construct(check, node, expected, Which::Only, None)
}

/// What a value a block binds by name is: a `type`, a function whose
/// signature was read (`local.rs`), or any other value.
enum ByName {
    Type,
    Function(crate::local::Function),
    Value,
}

/// What a value a block binds by name is: a `type` is a member of its
/// own, and so is a function with a key where code runs, whose signature
/// is read here, once (`local.rs`).
fn bound_by_name(check: &mut Elaborator<'_>, value: Node) -> Elab<ByName> {
    let statement = check.elaboration.statement;
    let form = match marking(statement, value) {
        Marking::Type(_, operand) => operand,
        _ => value,
    };
    let in_front = check.elaboration.context.any::<crate::front::Front>();
    if matches!(statement.expression(form), Expression::Type { .. }) {
        return Ok(match in_front {
            true => ByName::Type,
            false => ByName::Value,
        });
    }
    if matches!(
        check.standing(),
        luminus_kernel::Standing::Erased | luminus_kernel::Standing::Constant { .. }
    ) || !in_front
        || !matches!(
            statement.expression(value),
            Expression::Function { body: Some(_), .. }
        )
    {
        return Ok(ByName::Value);
    }
    crate::local::read(check, value).map(ByName::Function)
}

/// A value a block binds by name that is not a plain value (`bound_by_name`):
/// the member of its own, or the function with the signature read.
fn member_or_function(
    check: &mut Elaborator<'_>,
    item: Node,
    (name, value): (Token, Node),
    by_name: ByName,
) -> Elab<()> {
    let statement = check.elaboration.statement;
    match by_name {
        ByName::Type => {
            let (class, form) = match marking(statement, value) {
                Marking::Type(class, operand) => (Some(class), operand),
                _ => (None, value),
            };
            crate::local::type_(check, name, class, form)
        }
        ByName::Function(crate::local::Function::Member(signature)) => {
            crate::local::function(check, name, value, signature)
        }
        ByName::Function(crate::local::Function::InBody(signature)) => {
            let mut signature = Some(signature);
            let mut walk = |check: &mut Elaborator<'_>| {
                let signature = signature.take().ok_or(luminus_kernel::Wrong::Malformed)?;
                crate::expression::infer_function(check, value, signature)
            };
            let (_, binding) = bind_with(check, Some(name), None, value, Some(&mut walk))?;
            addressed(check, item, name, binding)
        }
        ByName::Value => Err(luminus_kernel::Wrong::Malformed.into()),
    }
}

/// A binding of the source just made: one that hides a variable a loop
/// in work writes is marked so (`writes.rs`, `hiding`), and one that has a
/// cell (`places.rs`, `has_cell`) has its name stand for the cell from
/// here on.
pub(crate) fn addressed<'s>(
    check: &mut Elaborator<'s>,
    item: Node,
    name: Token,
    binding: Value,
) -> Elab<()> {
    crate::writes::hiding(check, check.elaboration.statement.token_text(name), binding);
    let Value::Local(local) = binding else {
        return Ok(());
    };
    if !crate::places::has_cell(check, name, local)? {
        return Ok(());
    }
    crate::cells::bind(check, item, name, local)
}

pub(crate) fn statement<'s>(check: &mut Elaborator<'s>, item: Node) -> Elab<()> {
    let source = check.elaboration.statement;
    if module_bound(check, item)? {
        return Ok(());
    }
    // A `type` a block binds by name, and a function with a key where
    // code runs, is a member of its own (`local.rs`).
    let by_name = match source.statement(item) {
        StatementForm::Definition {
            name,
            declared_type: None,
            value,
            ..
        } => Some((name, value, bound_by_name(check, value)?)),
        StatementForm::Binding {
            pattern,
            value,
            exits: None,
        } => match source.pattern(pattern) {
            Pattern::Name(name) => Some((name, value, bound_by_name(check, value)?)),
            _ => None,
        },
        _ => None,
    };
    if let Some((name, value, by_name)) = by_name
        && !matches!(by_name, ByName::Value)
    {
        return member_or_function(check, item, (name, value), by_name);
    }
    match source.statement(item) {
        StatementForm::Definition {
            name,
            declared_type: Some(declared_type),
            value,
            ..
        } if crate::starts::is_start(check.elaboration.statement, value)
            && crate::starts::binding(check, item, name, declared_type, value)? =>
        {
            Ok(())
        }
        StatementForm::Definition {
            name,
            declared_type,
            value,
            ..
        } => {
            let (_, binding) = bind(
                check,
                Some(name),
                declared_type.map(Declared::Written),
                value,
            )?;
            addressed(check, item, name, binding)
        }
        // A loop as a statement gives no value: its exits give none, and
        // a `break` with one is LUS2027 (`paths.rs`).
        StatementForm::Expression(value)
            if matches!(
                check.elaboration.statement.expression(value),
                Expression::Loop { .. }
            ) =>
        {
            let unit = unit_typed(check, value)?;
            let unit = check.value(&unit)?;
            bind(check, None, Some(Declared::Of(unit, false)), value).map(|_| ())
        }
        StatementForm::Expression(value) => bind(check, None, None, value).map(|_| ()),
        StatementForm::Binding {
            pattern,
            value,
            exits,
        } => {
            let others: Vec<(Node, Node)> = exits
                .into_iter()
                .flatten()
                .filter_map(|branch| source.branch(branch))
                .map(|branch| (branch.pattern, branch.body))
                .collect();
            match source.pattern(pattern) {
                Pattern::Name(name) if others.is_empty() => {
                    let (_, binding) = bind(check, Some(name), None, value)?;
                    addressed(check, item, name, binding)
                }
                Pattern::Hole if others.is_empty() => bind(check, None, None, value).map(|_| ()),
                _ => {
                    // The rows decide where the value stands, so it is
                    // walked apart (`rows.rs`).
                    let began = check.began();
                    let since = Since::begin(check);
                    // A tuple pattern on an operator names its result
                    // and its equation.
                    let walked = check.walked_apart(|check| {
                        match (source.pattern(pattern), source.expression(value)) {
                            (Pattern::Tuple { .. }, Expression::Operation { operands, .. }) => {
                                stand_at(check, at_node(value));

                                crate::operators::operation(
                                    check,
                                    value,
                                    operands,
                                    None,
                                    crate::operators::Read::Whole,
                                )
                                .map_err(|stop| blame(check, stop, at_node(value)))
                            }
                            // And so on the function of an operation.
                            (Pattern::Tuple { .. }, Expression::Operand { primary, postfixes }) => {
                                let whole = crate::operators::Read::Whole;
                                operand(check, value, primary, postfixes, whole)
                            }
                            _ => infer(check, value),
                        }
                    })?;
                    // The pattern is the last thing its statement does with
                    // the value: where the value's type waits, what the
                    // statement left open is filled first, as at its end, so
                    // a lambda that waited for its statement, and its
                    // environment, fix the type the rows open
                    // (`language/syntax.md`, Lambdas).
                    if check.waits_on(walked.type_())?.is_some() {
                        settle_statement(check, since)?;
                    }
                    // A value a pattern opens has a name.
                    let typed = named(check, value, &began, walked)?;
                    let typed = with_its_type(check, typed, &began)?;
                    let type_ = typed.type_();
                    let mut writing = writing(check)?;
                    writing.new_statement();
                    // The other branches give the value of the block, and
                    // a proof is taken apart for what the block gives.
                    let of_proof = matches!(check.is_proposition(type_), Ok(true));
                    let typed_block = match others.is_empty() && !of_proof {
                        true => Ok(()),
                        false => block_type(check, &mut writing),
                    };
                    if let Err(stop) = typed_block {
                        front::put(check, writing);
                        return Err(stop);
                    }
                    let written = value;
                    let value = check.value(&typed)?;
                    let bound = crate::rows::bind_rows(
                        check,
                        &mut writing,
                        "syntax.md#blocks",
                        item,
                        written,
                        pattern,
                        &others,
                        (typed, value),
                    );
                    front::put(check, writing);
                    bound?;
                    // A field the pattern binds that has a cell gets it.
                    crate::places::pattern_cells(check, item, pattern)
                }
            }
        }
        StatementForm::Write { name, steps, value } => {
            crate::writes::write(check, item, name, steps, value)
        }
        _ => Err(not_built(
            check,
            item,
            "this statement in a block",
            "syntax.md#blocks",
        )),
    }
}

/// A statement of a block that binds a module, a field of one, or names
/// by a pattern on a module: each name is bound, to the end of the
/// block, to what the path ends in, and the sequence gets no statement,
/// since a module has no term. Answers whether the statement was one.
fn module_bound<'s>(check: &mut Elaborator<'s>, item: Node) -> Elab<bool> {
    let source = check.elaboration.statement;
    let (pattern, value) = match source.statement(item) {
        StatementForm::Definition {
            name,
            declared_type: None,
            value,
            ..
        } => (Err(name), value),
        StatementForm::Binding {
            pattern,
            value,
            exits: None,
        } => match source.pattern(pattern) {
            Pattern::Name(name) => (Err(name), value),
            Pattern::Tuple { fields } => (Ok(fields), value),
            _ => return Ok(false),
        },
        _ => return Ok(false),
    };
    let Some(stands) = crate::resolve::stands_for(check, value)? else {
        return Ok(false);
    };
    let run = &mut check.elaboration;
    match (pattern, stands) {
        (Err(name), stands) => run.bind_alias(source.token_text(name), stands),
        (Ok(fields), Stands::Module(module)) => {
            for entry in fields {
                let entry = source.entry(entry);
                let Pattern::Name(bound) = source.pattern(entry.value) else {
                    return Err(run.error_found_by(
                        Code::StatementNotAllowedHere,
                        "syntax.md#modules-and-visibility",
                        at_node(entry.value),
                        Message::new(
                            "an entry of a pattern on a module is `name` or `name = other`",
                        ),
                    ));
                };
                let field = entry.name.unwrap_or(bound);
                match run.field(module, source.token_text(field)) {
                    (crate::names::Found::Public, Some(stands)) => {
                        run.bind_alias(source.token_text(bound), stands);
                    }
                    (found, _) => {
                        return Err(crate::resolve::no_field(run, module, field, found));
                    }
                }
            }
        }
        // A pattern on a value takes the value apart.
        (Ok(_), _) => return Ok(false),
    }
    Ok(true)
}

/// The rule of a statement that binds one name: its declared type and its
/// value against it, or its value and the type found for it written back.
/// The sequence is that of the front, which stays one while the value is
/// walked, so that a part of the value is bound in front of the
/// statement. The answer is the level of the name, and the binding.
/// The type a statement that binds one name declares.
#[derive(Clone, Copy)]
pub(crate) enum Declared {
    /// As the source writes it.
    Written(Node),
    /// The type of the local a write hides, and whether that local is a
    /// constant, which the write keeps.
    Of(Value, bool),
}

/// A statement of the block in work that binds a value the source writes
/// to no name, of a type: the value of an exit of a loop, which runs as a
/// statement does whatever its type (`writes.rs`, `exit`). The answer is
/// the name.
/// In a sequence lent to a block with no statement of its own, the value
/// is a part of the statement in work, and is bound in front of it.
pub(crate) fn bind_unnamed(
    check: &mut Elaborator<'_>,
    value: Node,
    type_: Option<Value>,
) -> Elab<Value> {
    let begun = check.statement_depth();
    if let Some(Front::Writing(writing)) =
        check.elaboration.context.last_mut::<crate::front::Front>()
        && !writing.lent
    {
        writing.statement = begun;
    }
    let declared = type_.map(|type_| Declared::Of(type_, false));
    bind(check, None, declared, value).map(|(_, binding)| binding)
}

/// The statement of a write, `mutable name = value;`: a new local of the
/// name, of the type of the local it hides (`writes.rs`, `write`).
pub(crate) fn bind_written(
    check: &mut Elaborator<'_>,
    name: Token,
    (type_, constant): (Value, bool),
    value: Node,
) -> Elab<Value> {
    bind(
        check,
        Some(name),
        Some(Declared::Of(type_, constant)),
        value,
    )
    .map(|(_, local)| local)
}

/// What gives the value of a statement the checker writes, in place of
/// the walk of its node.
pub(crate) type Walk<'a, 's> = &'a mut dyn FnMut(&mut Elaborator<'s>) -> Elab<Typed>;

pub(crate) fn bind<'s>(
    check: &mut Elaborator<'s>,
    name: Option<Token>,
    declared: Option<Declared>,
    value: Node,
) -> Elab<(u32, Value)> {
    bind_with(check, name, declared, value, None)
}

/// A statement that binds a value with no name, which `walk` gives: a
/// part the checker writes where the source writes another form, as a
/// write of a cell (`writes.rs`, `write`). `node` is where it is blamed.
pub(crate) fn bind_walked<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    walk: Walk<'_, 's>,
) -> Elab<()> {
    bind_with(check, None, None, node, Some(walk)).map(|_| ())
}

/// As `bind_walked`, and the value of the binding.
pub(crate) fn bind_walked_value<'s>(
    check: &mut Elaborator<'s>,
    node: Node,
    walk: Walk<'_, 's>,
) -> Elab<Value> {
    bind_with(check, None, None, node, Some(walk)).map(|(_, binding)| binding)
}

/// A statement of the block in work that opens a local of a record or a
/// tuple into a name for each field, as `names` writes them, a field with
/// none written given none: the locals.
pub(crate) fn opened_statement<'s>(
    check: &mut Elaborator<'s>,
    whole: luminus_kernel::Local,
    names: &[Option<&'s str>],
) -> Elab<Vec<luminus_kernel::Local>> {
    let count = names.len();
    let interned: Vec<Option<luminus_terms::Name>> = names
        .iter()
        .map(|name| name.map(|name| check.writer_mut().name(name)))
        .collect();
    let mut writing = writing(check)?;
    writing.new_statement();
    writing.reserve(check, count);
    let mut bindings = Vec::with_capacity(count);
    let opened = (|| {
        let subject = check.subject();
        let part = check.variable(Fresh::NEW, whole)?;
        bindings = check.open_statement(&mut writing.sequence, part, &subject, &interned)?;
        Ok::<_, Stop>(())
    })();
    let mut locals = Vec::with_capacity(count);
    for (binding, name) in bindings.into_iter().zip(names) {
        writing.entered(check, *name, binding);
        if let Value::Local(local) = binding {
            locals.push(local);
        }
    }
    front::put(check, writing);
    opened?;
    Ok(locals)
}

fn bind_with<'s>(
    check: &mut Elaborator<'s>,
    name: Option<Token>,
    declared: Option<Declared>,
    value: Node,
    walk: Option<Walk<'_, 's>>,
) -> Elab<(u32, Value)> {
    let (mark, constant, declared) = match declared {
        Some(Declared::Written(declared_type)) => {
            let (mark, constant, type_node) = marked_type(check, declared_type);
            (mark, constant, Some(Declared::Written(type_node)))
        }
        Some(Declared::Of(type_, constant)) => {
            (None, constant, Some(Declared::Of(type_, constant)))
        }
        None => (None, false, None),
    };
    // `name = constant e;` binds a constant as `name: constant T = e;`
    // does.
    let (constant, value) = match marking(check.elaboration.statement, value) {
        Marking::Constant(operand) => (true, operand),
        _ => (constant, value),
    };
    // Where nothing runs, `constant` changes nothing.
    let constant = constant
        && !matches!(
            check.standing(),
            Standing::Erased | Standing::Constant { .. }
        );
    // The declared type is filled as at the end of a statement before
    // the value is read against it, as a signature is.
    let since = Since::begin(check);
    let declaring = check.bind_type(Fresh::NEW, mark, constant);
    let written = match declared {
        Some(Declared::Written(type_node)) => Some(written_type(check, type_node)?),
        Some(Declared::Of(type_, _)) => Some(check.written_typed(type_)?),
        None => None,
    };
    let binding = declaring.answer(check, written)?;
    settle_statement(check, since)?;
    let run = &mut check.elaboration;
    run.statements_made += 1;
    run.context
        .push(crate::context::OpenStatement(run.statements_made));
    // A part that jumps out of itself, with the rest of its sequence
    // after it, is the entry of a label in front of the statement.
    let typed = match binding.expected() {
        _ if let Some(walk) = walk => walk(check),
        _ if crate::labels::jumps_out(check, value) => {
            crate::labels::label(check, value, binding.expected())
        }
        Some(expected) => check_against(check, value, expected),
        None => infer(check, value),
    };
    check
        .elaboration
        .context
        .pop::<crate::context::OpenStatement>();
    let typed = typed?;
    // The name is blamed where it is written.
    stand_at(check, name.map_or(at_node(value), at_token));
    let mut writing = writing(check)?;
    writing.in_statement.clear();
    writing.reserve(check, 1);
    let named = writing.written(check, name).and_then(|written| {
        let name = written.map(|written| check.writer_mut().name(written));
        let valued = binding.answer(check, typed)?;
        let valued = crate::unify::next(check, valued)?;
        let binding = valued.bound(check, &mut writing.sequence, name)?;
        Ok((writing.entered(check, written, binding), binding))
    });
    front::put(check, writing);
    let (level, binding) = named?;
    front::decided_late(check, binding)?;
    Ok((level, binding))
}

/// Gives the block in work a type, which the other branches of a
/// statement that takes a value apart give: the type expected of the
/// block, or one left to be found.
fn block_type(check: &mut Elaborator<'_>, writing: &mut Writing<'_>) -> Elab<()> {
    check.sequence_type(&mut writing.sequence)?;
    Ok(())
}
