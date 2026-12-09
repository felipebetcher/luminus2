//! The end of a statement and of a definition: what woke is asked
//! again, the stages run over what the statement left open, and a walk
//! that can choose for itself does (`settle_statement`).
//!
//! **A statement is settled before what it walked is read.** A statement
//! begun is an `Unsettled`, which only `Unsettled::begin` makes and its
//! end takes, once. Most statements are walked and ended in one place,
//! by a bracket: `ended`, which gives what the statement walked, or
//! `settled`, which hands it on as a `Settled`, which nothing else
//! makes, for a step that reads a value as its statement left it, as the
//! rows of a `match` take their scrutinee apart (`matches.rs`,
//! `case_on`): it takes a `Settled`, and no path hands it one whose end
//! did not run. A signature holds its `Unsettled` until the body reads
//! it (`function.rs`, `Signature`). This is evidence of a fact that does
//! not go back, as rustc's `ErrorGuaranteed`: an attempt given up takes
//! back the value with its statement.
//!
//! When a definition ends, each comparison still owed is asked once
//! more with two calls of one definition compared by their arguments
//! (`language/syntax.md`, Unification), under a checkpoint; one the
//! rules do not discharge is given up, with every unknown it solved.
//! What those wake is taken up, and the comparisons it makes are asked
//! so in turn, until a round makes none.
//! A step woken that nothing took up then is a fault of the compiler,
//! said where the step stands (`unknowns::woken_left`).
//! What waits after that is "cannot infer" for the oldest unknown left,
//! or, where that is the type of a block, a loop or a `match` that
//! nothing expected, for the part of that type its walk left open, said
//! by what the part is (`of_the_type`);
//! a comparison owed past it is asked once more where the block ends,
//! by the rules (`Check::block_ends`). A definition that holds a part
//! that failed (`Purpose::Failed`) fails there instead, and says nothing
//! of what it leaves open, which may rest on that part, as Lean says no
//! unfilled hole of a declaration that logged an error.
//!
//! **The end of a statement** fills what the statement left open by one
//! list of stages, run by one driver (`stages`): the search for a token
//! (`luminus_checker_tokens`), the value of a type that has one, the table of instances
//! (`operation.rs`), a hypothesis in scope, the deciders of goals
//! (`luminus_checker_search`, `driver.rs`), and the default. The same driver runs the list where
//! binders close before their statement ends, where an unknown a stage
//! waited on is solved, and where the definition ends; what differs is
//! which stages take which unknown and when the deciders are asked. A
//! later phase gives its answer at its stage, and adds no other pass.
//!
//! **A default** is put in last, after every other stage of every
//! unknown of its statement, as Rust's fallbacks run after every
//! obligation it can select, since a default given early fixes what the
//! statement would fix otherwise. It is the equation of its binder with
//! the default read at the call, as Lean's `optParam` is the default
//! instantiated at the earlier arguments. Lean's term may hold a
//! metavariable under a delayed assignment; ours holds no unknown under a
//! substitution that is no renaming, so where the default reads such an
//! unknown (a binder of an earlier field that the end of the definition
//! fixes) the equation waits on it as any comparison, woken by its
//! solution, as Agda wakes a constraint blocked on a metavariable. One
//! comparison a call, asked again once for each unknown it waited on.
//!
//! **Where a stage stands.** Each unknown holds where it was made
//! (`Standing`), and a stage that reads the hypotheses or the locals of a
//! scope to decide one takes an `Own`, which only `in_own_scope` makes,
//! standing there: so no stage decides an unknown from another scope. A
//! walk kept to be taken up and a call of a join point with a fuel stand
//! where their unknown was made. A token is searched for where its call
//! ends, and the stage of the search answers one that waited there.
//!
//! **The decisions of proofs.** First the hypothesis in scope: a fact is
//! the search's (`luminus_checker_tokens`, `facts.rs`); an unknown whose type is a
//! proposition, or a `type` of class `ghost` stated of values
//! (`Check::found_in_scope`), or a goal
//! whose head has a decider (`unify::answers`), takes the
//! innermost variable in scope, or field at any depth of a record or of a
//! tuple in scope, whose type converts with it. Those whose type still
//! holds an unknown when the other stages of the statement are done are
//! answered together, by the hypotheses that unify with each, innermost
//! first, the next tried where a later one is left with no answer
//! (`propositions_with_unknowns`). The hypotheses of the
//! scope are kept by the head of their type and entered when one is first
//! asked for, so a question costs the hypotheses of one former
//! (`Hypotheses`). Then the decider of the goal's head, through one
//! driver (`luminus_checker_search`, `driver.rs`). A type
//! written under binders that close before their statement ends, and the
//! value of a block, are answered while their scope stands, once they
//! are walked (`luminus_checker_tokens`, `stages.rs`, `settled_in_scope`).
//! The signature
//! of a function written with its body, compared first with the type
//! expected of the function, and the written type of a binding, are each
//! ended so before what they type is read (`function.rs`, `Before`).
//! A proposition a call leaves out whose type holds no unknown is
//! answered where it stands, by a hypothesis or a decider, before the
//! tokens of its statement (`answered_where_it_stands`, `call.rs`,
//! `left_out`): one that no stage answers there is left for the end of
//! its statement, which says why, so a part that marks its holes after
//! its call (`literals.rs`, `fit_holes`) still says its own error.
//!
//! Time: O(the unknowns and walks the statement made) for each stage,
//! beside what each solution wakes.

use crate::walk::root::Walking;
use crate::walk::steps::{drain, take_up_chosen};
use luminus_abstract_syntax::TypeSource;
use luminus_checker_asking::unify::{Since, at_an_end};
use luminus_checker_asking::view::Asking;
use luminus_checker_asking::view::HoldsAsking;
use luminus_checker_report::blame::{open_message, open_section};
use luminus_checker_state::checker::Stopping;
use luminus_checker_state::unknowns::Purpose;
use luminus_checker_tokens::view::HoldsTokens;
use luminus_checker_tokens::waits::stages::{
    Boundary, Ending, Over, ask_at_last, propositions_with_unknowns, stages,
};
use luminus_diagnostics::{Code, Diagnostic, Message};
use luminus_names::names::{At, Place};
use luminus_rules::HoldsConverting;
use luminus_rules::HoldsCounting;
use luminus_rules::HoldsTyping;
use luminus_rules::TypingReads;
use luminus_rules::Value;
use luminus_rules::terms::Read as _;

/// Walks `walk` as a statement of its own and ends it (`Unsettled`): what
/// it walked comes out only once the statement is settled, as a
/// `Settled` for the step that asks for one.
pub(crate) fn settled<'s, T>(
    check: &mut Walking<'s>,
    walk: impl FnOnce(&mut Walking<'s>) -> Stopping<T>,
) -> Stopping<Settled<T>> {
    let unsettled = Unsettled::begin(&mut check.asking());
    let walked = walk(check)?;
    unsettled.settle(check, walked)
}

/// As `settled`, where no step asks what was walked as its statement
/// left it: what it walked, once the statement ended.
/// A statement inside it is no value of an end, whatever this one is.
pub(crate) fn ended<'s, T>(
    check: &mut Walking<'s>,
    walk: impl FnOnce(&mut Walking<'s>) -> Stopping<T>,
) -> Stopping<T> {
    let unsettled = Unsettled::begin(&mut check.asking());
    let value_of_an_end = check.statement_walk.value_of_an_end();
    let inside = crate::walk::statement::ValueOfAnEnd(false);
    let walked = luminus_structures::setting::with(check, inside, walk)?;
    let this = crate::walk::statement::ValueOfAnEnd(value_of_an_end);
    luminus_structures::setting::with(check, this, |check| unsettled.end(check))?;
    Ok(walked)
}

/// A statement begun whose end has not run: where it began among the
/// unknowns and the walks. Only `begin` makes one, and `settle` or `end`
/// takes it, so a statement is ended once; it is not `Clone`. One
/// dropped (`left_open`) leaves its unknowns to the end of the statement
/// around it, or of the definition.
#[must_use = "a statement begun is ended by `settle` or `end`"]
pub(crate) struct Unsettled {
    since: Since,
}

impl Unsettled {
    /// A statement that begins where the walk stands.
    pub(crate) fn begin(check: &mut Asking<'_, '_>) -> Self {
        Self {
            since: Since::begin(check.checker),
        }
    }

    /// Ends the statement and hands on what it walked, which nothing could
    /// read as settled before.
    fn settle<T>(self, check: &mut Walking<'_>, walked: T) -> Stopping<Settled<T>> {
        self.end(check)?;
        Ok(Settled(walked))
    }

    /// Ends the statement, where no step asks what it walked as it left it.
    pub(crate) fn end(self, check: &mut Walking<'_>) -> Stopping<()> {
        settle_statement(check, self.since)
    }

    /// Leaves what the statement made to the end around it, of the
    /// statement it is in or of the definition, which settles it there.
    pub(crate) fn left_open(self) {}
}

/// What a statement walked, once the end of that statement ran: what it
/// fixes where it ends (the requests that wait for that end, the
/// defaults, a lambda's environment) is fixed in it. Only
/// `Unsettled::settle` makes one, and `read_in_cell` the tag read through
/// an address of one, so a step that takes one, as the rows of a `match`
/// take the scrutinee (`matches.rs`, `case_on`), cannot be handed a
/// value whose statement is still open.
pub(crate) struct Settled<T>(T);

impl<T> Settled<T> {
    /// What the statement walked.
    pub(crate) fn walked(self) -> T {
        self.0
    }

    /// What the statement walked, read where it stands.
    pub(crate) fn get(&self) -> &T {
        &self.0
    }

    /// The end of the statement, where a step that reads the value may
    /// force what it waits on (`luminus_checker_tokens`, `stages.rs`,
    /// `Boundary`).
    // tidy(forces_wait statement_ends): the end of a statement, read off what it settled
    // (`Settled`): the rows of a `match` or of a binding by a pattern take the scrutinee apart
    // there, and what follows reads what they take apart
    pub(crate) fn boundary(&self) -> Boundary {
        Boundary::statement_ends()
    }
}

impl Settled<luminus_rules::Typed> {
    /// The scrutinee its statement walked, named where it began
    /// (`bound_in_front.rs`, `named_with_its_type`), and its value. Whether the
    /// part needs a statement in front is read off what the part calls,
    /// which the end may fix, so it is named after the end; and binding it
    /// in front may make unknowns of its own, so the naming is a statement
    /// of its own, ended before the name is handed on.
    pub(crate) fn named(
        self,
        check: &mut Walking<'_>,
        scrutinee: luminus_abstract_syntax::Node,
        began: luminus_rules::Began,
    ) -> Stopping<Settled<crate::patterns::matches::Scrutinee>> {
        let unsettled = Unsettled::begin(&mut check.asking());
        let named =
            crate::front::bound_in_front::named_with_its_type(check, scrutinee, began, self.0)?;
        let value = check.typing().value(&named)?;
        unsettled.settle(check, (named, value))
    }
}

impl Settled<crate::patterns::matches::Scrutinee> {
    /// The scrutinee of a `match` on an address, read in the cell it
    /// points at, in place of the address: `tag`, the value there read
    /// for its tag, and that value (`tags.rs`, `in_cell`), which the rows
    /// take apart; and the address given up, its value and its type. The
    /// one write after a statement ended that is settled as what it
    /// replaces, with no end of its own: the tag is read through the token
    /// found at the address, which leaves nothing open.
    pub(crate) fn read_in_cell(
        self,
        check: &mut Walking<'_>,
        (tag, value): (luminus_rules::Typed, Value),
    ) -> Stopping<(Self, (Value, Value))> {
        let (typed, _) = self.0;
        let address = (check.typing().value(&typed)?, typed.type_());
        check.typing().given_up(typed);
        let tag = luminus_checker_tokens::call::checked::inferred_here(
            &mut check.tokens().checker.rules,
            tag,
        )?;
        Ok((Settled((tag, value)), address))
    }
}

/// Ends a statement: what woke is asked again, and then the stages are
/// run over the unknowns the statement made that are still open
/// (`stages`). Then a walk the statement left waiting that can choose
/// for itself does: a tuple whose type nothing gave makes its own.
///
/// A later statement never changes what a default gave, since it meets
/// the equation, and an unknown that no stage fills stays open for a
/// later statement to fix, until the definition ends. `since` is where
/// the statement began. Each unknown
/// and each walk is looked at once, by the innermost statement around
/// it: O(those the statement made) for each stage, beside what each
/// solution wakes.
fn settle_statement(check: &mut Walking<'_>, since: Since) -> Stopping<()> {
    at_an_end(check, |check| settled_statement(check, since))
}

/// `settle_statement`, where held wakes are taken up.
fn settled_statement(check: &mut Walking<'_>, since: Since) -> Stopping<()> {
    drain(check)?;
    stages_and_woken(check, Over::unsettled(since.unknowns), |check, over| {
        stages(&mut check.tokens(), over, Ending::Statement)?;
        propositions_with_unknowns(&mut check.tokens(), over)
    })?;
    // A request that waits on a part of a loop's head at a log cannot
    // wait past its statement, unless nothing after it reads it, as in
    // the value of an end of a path (`heads::kept_where_requests_wait`).
    if !check.statement_walk.value_of_an_end()
        && luminus_checker_asking::heads::kept_where_requests_wait(
            &mut crate::walk::root::lend!(check, Asking),
            |walk| check.kept.leaves(walk),
        )?
    {
        stages_and_woken(check, Over::unsettled(since.unknowns), |check, over| {
            stages(&mut check.tokens(), over, Ending::Statement)?;
            propositions_with_unknowns(&mut check.tokens(), over)
        })?;
    }
    let mut next = since.walks;
    let mut chose = false;
    while let Some(kept) =
        luminus_checker_state::checker::unknowns(&mut check.checker).unsettled_walk_at(next)
    {
        next += 1;
        if let Some(chosen) = crate::walk::steps::chooses(check, kept)? {
            take_up_chosen(check, chosen)?;
            chose = true;
        }
    }
    // What a walk that chose for itself fixed, as the type of the
    // environment of a lambda, and what it made, are asked of the stages
    // again, where the statement stands (`environment.rs`).
    if chose {
        stages_and_woken(check, Over::unsettled(since.unknowns), |check, over| {
            stages(&mut check.tokens(), over, Ending::Statement)?;
            propositions_with_unknowns(&mut check.tokens(), over)
        })?;
    }
    luminus_checker_state::checker::unknowns(&mut check.checker).unknowns_settled(since.unknowns);
    luminus_checker_state::checker::unknowns(&mut check.checker).walks_settled(since.walks);
    // A reader that read past a wait claimed the way it took waits on
    // that unknown too: one that did not lost the wait.
    let broken =
        luminus_checker_state::unknowns::promises_broken(&mut check.checker, since.promises);
    if !broken.is_empty() {
        for place in broken {
            check.checker.said.say(Diagnostic::new(
                Code::CompilerFault,
                place,
                Message::new(
                    "this read past what is not known yet on the claim that the way it took waits on it, and that way did not: a fault of the compiler",
                ),
            ));
        }
        return Err(luminus_checker_state::checker::Stop::Reported);
    }
    Ok(())
}

/// The stages run at an end over `over`, and then each walk what they
/// solved woke, as one whose type expected a default fixed: what reads an
/// unknown not fixed yet waits for it and is read once it is fixed
/// (`language/syntax.md`, Application). The stages leave a walk to the
/// walk (`steps.rs`, `drain`), so the walk takes it up here, and the
/// stages run again, until nothing woke, over what is still open and what
/// the walks made (`Over::still_open`): a stage that gives way where what
/// it reads waits is offered again, and one closed is not.
///
/// The rounds are as many as the defaults each chained on the walk the
/// one before woke, which a program nests as deep as it writes: nested
/// records whose defaulted function fields a later field's type reads
/// take one round for each level. So a round costs what is still open and
/// what is new, and the end of a statement costs the unknowns it made
/// and, for each round, those still open, beside what each stage costs.
fn stages_and_woken(
    check: &mut Walking<'_>,
    mut over: Over,
    mut run: impl FnMut(&mut Walking<'_>, &Over) -> Stopping<()>,
) -> Stopping<()> {
    loop {
        run(check, &over)?;
        if !crate::walk::steps::drained(check)? {
            return Ok(());
        }
        over = over.still_open(check.tokens().checker);
    }
}

/// Whether the unknown at `index` is left open where the definition
/// ends: not found, not given up, not a value the end of the block
/// decides, and not what a place leaves, which is said of its place.
/// O(1).
fn left_open(check: &mut Walking<'_>, index: usize) -> bool {
    let entry = luminus_checker_state::checker::unknowns(&mut check.checker)
        .at(index)
        .clone();
    let writer = check.checker.rules.writer();
    let found = match entry.role {
        Purpose::Kind => writer.kind_found(entry.unknown).is_some(),
        // None is left here: a definition that holds one failed.
        Purpose::Failed(_) => true,
        Purpose::Late
        | Purpose::Hole
        | Purpose::Binder { .. }
        | Purpose::Token { .. }
        | Purpose::Made
        | Purpose::Part
        | Purpose::Place { .. }
        | Purpose::Left
        | Purpose::LoopValue { .. } => writer.solution(entry.unknown).is_some(),
    };
    // A value the end of the block decides is not found yet.
    let late = check.asking.is_late(entry.unknown);
    // What a place leaves is open while its place is, said of that.
    let left = matches!(entry.role, Purpose::Left);
    !check.checker.rules.entry_given_up(entry.unknown) && !found && !late && !left
}

/// Whether the unknown at `index` is the type of a block, a loop or a
/// `match` that nothing expected, made where it stands. O(1).
fn made_for_its_ends(check: &mut Walking<'_>, index: usize) -> bool {
    let entry = luminus_checker_state::checker::unknowns(&mut check.checker)
        .at(index)
        .clone();
    match entry.role {
        Purpose::LoopValue { .. } => true,
        Purpose::Made => {
            let written = check.checker.here.written(entry.place);
            match written.at {
                At::Node(node) => match written.statement.type_source(node) {
                    TypeSource::EndsIn => true,
                    TypeSource::Named
                    | TypeSource::Own
                    | TypeSource::Constructor { .. }
                    | TypeSource::Lambda
                    | TypeSource::Hole
                    | TypeSource::Literal { .. }
                    | TypeSource::Tuple
                    | TypeSource::List
                    | TypeSource::Array
                    | TypeSource::Arithmetic(_) => false,
                },
                At::Text(_) | At::First(_) | At::Before(_) => false,
            }
        }
        Purpose::Late
        | Purpose::Hole
        | Purpose::Binder { .. }
        | Purpose::Token { .. }
        | Purpose::Part
        | Purpose::Place { .. }
        | Purpose::Left
        | Purpose::Kind
        | Purpose::Failed(_) => false,
    }
}

/// The first part made after the type at `index`, left open, whose type
/// waits on that type at its head: a part whose walk waits to the end
/// (`Purpose::Part`), or a place whose part's walk is kept on it
/// (`Purpose::Place`). O(the unknowns made after it).
fn of_the_type(check: &mut Walking<'_>, index: usize, count: usize) -> Stopping<Option<usize>> {
    let type_ = luminus_checker_state::checker::unknowns(&mut check.checker)
        .at(index)
        .unknown;
    for later in index + 1..count {
        let entry = luminus_checker_state::checker::unknowns(&mut check.checker)
            .at(later)
            .clone();
        let part_type = match entry.role {
            Purpose::Part => check.checker.rules.converting().entry_type(entry.unknown),
            Purpose::Place { of } => Some(of),
            Purpose::Late
            | Purpose::Hole
            | Purpose::Binder { .. }
            | Purpose::Token { .. }
            | Purpose::Made
            | Purpose::Left
            | Purpose::Kind
            | Purpose::Failed(_)
            | Purpose::LoopValue { .. } => None,
        };
        let Some(part_type) = part_type else {
            continue;
        };
        if left_open(check, later)
            && check.checker.rules.converting().waits_on(part_type)? == Some(type_)
        {
            return Ok(Some(later));
        }
    }
    Ok(None)
}

/// `finish`, where held wakes are taken up.
// tidy(as_it_stands): the words of an error where a statement ends: a type expected that is an
// unknown at its head gives none
fn finished(check: &mut Walking<'_>, first: usize) -> Stopping<()> {
    settle_statement(check, Since::WHOLE)?;
    // The literals are decided first: a number that still waits on its
    // type is of the numbers the checker reasons with, where nothing
    // runs.
    for kept in 0..luminus_checker_state::unknowns::steps(&mut check.checker) {
        if let Some(chosen) = crate::walk::steps::decided(check, kept as u32) {
            take_up_chosen(check, chosen)?;
            drain(check)?;
        }
    }
    // What a comparison asked at last wakes is taken up, and may make
    // more, as the branches of a `match` that waited on what it solved:
    // those are asked in turn, until a round makes none.
    let mut from = 0;
    loop {
        let count = luminus_checker_state::unknowns::steps(&mut check.checker);
        if from == count {
            break;
        }
        ask_at_last(&mut check.tokens(), (from..count).collect(), true)?;
        drain(check)?;
        from = count;
    }
    // A type that an unknown fixed since may have one value.
    stages_and_woken(check, Over::made(first), |check, over| {
        stages(&mut check.tokens(), over, Ending::Definition)
    })?;
    let count = luminus_checker_state::checker::unknowns(&mut check.checker).made();
    // A definition that holds a part that failed failed with it: its
    // error was said, and it keeps its declared type. What it leaves
    // open may rest on that part, and is not said (`a_part_failed`).
    let failed = (first..count).any(|index| {
        let unknowns = luminus_checker_state::checker::unknowns(&mut check.checker);
        matches!(unknowns.at(index).role, Purpose::Failed(_))
    });
    if failed {
        return Err(luminus_checker_state::checker::Stop::Reported);
    }
    // A step woken that nothing took up lost its work: a fault of the
    // compiler, said where the step stands.
    let left = luminus_checker_state::unknowns::woken_left(&mut check.checker, first);
    if !left.is_empty() {
        for place in left {
            check.checker.said.say(Diagnostic::new(
                Code::CompilerFault,
                place,
                Message::new(
                    "this step woke and nothing took it up, so its work was lost: a fault of the compiler",
                ),
            ));
        }
        return Err(luminus_checker_state::checker::Stop::Reported);
    }
    let Some(index) = (first..count).find(|&index| left_open(check, index)) else {
        return Ok(());
    };
    // The type of a block, a loop or a `match` with nothing expected of
    // it is open because the part it ends in gives none: the fault is
    // that part's, said by what it is (syntax.md, Constructors: "`.Some`
    // with no type around it is LUS2025"). A `_` written is a hole, said
    // as one (syntax.md, Holes).
    let index = if made_for_its_ends(check, index) {
        of_the_type(check, index, count)?.unwrap_or(index)
    } else {
        index
    };
    // What is left open where an error was said in the statement may
    // rest on it.
    if luminus_checker_state::unknowns::a_part_failed(
        &mut check.checker,
        luminus_checker_state::unknowns::Asked::WherePathsMeet,
    ) {
        return Err(luminus_checker_state::checker::Stop::Reported);
    }
    let entry = luminus_checker_state::checker::unknowns(&mut check.checker)
        .at(index)
        .clone();
    // A value of the program a `_` or a binder left out asks for is
    // refused by the rules whatever fills it; that nothing does rests
    // on it.
    if matches!(entry.role, Purpose::Hole | Purpose::Binder { .. })
        && let Some(fault) = check
            .checker
            .rules
            .counting()
            .found_refused(entry.unknown)?
    {
        luminus_checker_report::usage::said(&mut check.checker, Ok(vec![fault]), entry.place);
        return Err(luminus_checker_state::checker::Stop::Reported);
    }
    let (at, unknown) = (entry.place, entry.unknown);
    // The value of a place is the part's, of the type the part has.
    let part = match entry.role {
        Purpose::Part => check.checker.rules.converting().entry_type(unknown),
        Purpose::Place { of } => Some(of),
        Purpose::Late
        | Purpose::Hole
        | Purpose::Binder { .. }
        | Purpose::Token { .. }
        | Purpose::Made
        | Purpose::Left
        | Purpose::Kind
        | Purpose::Failed(_)
        | Purpose::LoopValue { .. } => None,
    };
    // The part is read in its own statement, which an unknown of an
    // earlier statement of the definition is not.
    let written = check.checker.here.written(at);
    if let (Some(part_type), At::Node(node)) = (part, written.at) {
        // The walk of a part waited to the end on the type it reads.
        let statement = written.statement;
        let (code, message) = match statement.type_source(node) {
            // A constructor whose type expected waited to the end: where a
            // type is expected and is no `type` known, the fault is that of a
            // constructor the type has not (LUS2024), as where the type is
            // written in place; with no type expected, nothing gives it one.
            TypeSource::Constructor {
                node: constructed,
                name,
            } => {
                let expected = Some(part_type);
                // A type expected that is an unknown at its head gives none.
                let typed = match expected {
                    Some(expected) => {
                        let weak = check.checker.rules.converting().weak_head(expected)?;
                        weak.as_it_stands().unknown().is_none().then_some(expected)
                    }
                    None => None,
                };
                let Some(expected) = typed else {
                    return Err(check.checker.error(
                        Code::ConstructorWithoutType,
                        at,
                        Message::new(
                            "nothing gives this constructor its type: write the type before the dot",
                        ),
                    ));
                };
                let name = name.map(|name| statement.text(name));
                let type_text = luminus_checker_report::printer::printed_in(
                    &mut check.checker,
                    expected,
                    unknown,
                );
                return Err(
                    luminus_checker_tokens::call::called::unknown_constructor_of(
                        check.tokens().checker,
                        Place::new(at.statement(), At::Node(constructed)),
                        name,
                        &[],
                        type_text,
                    ),
                );
            }
            TypeSource::Lambda => (
                Code::CannotInfer,
                "nothing gives the type of this function: write the types of its binders",
            ),
            TypeSource::Named
            | TypeSource::Own
            | TypeSource::Hole
            | TypeSource::Literal { .. }
            | TypeSource::Tuple
            | TypeSource::List
            | TypeSource::Array
            | TypeSource::EndsIn
            | TypeSource::Arithmetic(_) => (
                Code::CannotInfer,
                "nothing gives the type this reads: write it",
            ),
        };
        return Err(check.checker.error_found_by(
            code,
            "syntax.md#application",
            at,
            Message::new(message),
        ));
    }
    let message = open_message(&entry.role);
    Err(check
        .checker
        .error_found_by(Code::CannotInfer, open_section(&entry.role), at, message))
}

/// Ends a definition: the comparisons that still wait are asked at last,
/// and an unknown made since `first` that has no solution cannot be
/// inferred.
pub(crate) fn finish(check: &mut Walking<'_>, first: usize) -> Stopping<()> {
    // A declared type finishes before its body is walked: the body is
    // not at its end once this is done.
    let finishing = luminus_checker_state::checker::Finishing(true);
    luminus_structures::setting::with(check, finishing, |check| {
        at_an_end(check, |check| finished(check, first))
    })
}
