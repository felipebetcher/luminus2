//! The search for tokens (`language/tokens.md`, The search for tokens):
//! the first of the language's ways of finding what the source leaves
//! out (`language/syntax.md`, What is left out), and the same search for
//! a fact in scope, the fifth (`language/tokens.md`, Facts).
//!
//! - **A request** is a hole the source leaves out, a binder a call leaves
//!   out or a `_`, asked for at a type held `tracked`. The question that
//!   asks for it at a type posts an action that reads that class
//!   (`TokenAsked`), beside the items of the later stages, and that action
//!   posts the item of a request: an action of the first stage, taken
//!   before those, once nothing else in its attempt can move, so what is
//!   still open in the request is what the request leaves open. A hole of
//!   any other type opens no trial, and the class of a type of no head
//!   (below) is not asked. A hole asked for at a type held `ghost` whose
//!   head is an `external` former is a fact's: the same action posts the
//!   item of the fifth stage (`FromFacts`).
//! - **Its head** is what its type reads at its weak head: a `type` or a
//!   constructor applied, or a variable or a member that does not open,
//!   applied; its arguments are those of that application. An argument
//!   is open where what the source leaves out stands at its head, or a
//!   hole stands inside it, wholly or in part, as `.Initialized(v)` with
//!   `v` left out, whether or not it is told: the search reads no
//!   absence, which two runs of it at one barrier would read in an order.
//!   Any other hole at its head, a node the program writes or a type the
//!   elaborator made, is decided by its own rule and read through once
//!   told (`open_argument`). Any other argument is fixed.
//! - **The candidates** are what is met in scope where the hole stands
//!   (`hypothesis.rs`, `met_in_scope`): each variable and its fields at any
//!   depth, of a record or a tuple, whose type is held `tracked`, of a
//!   variable not marked `ghost`; a value of another class is not looked
//!   into but where it is `linear`. Of a fact, those held `ghost`, a proof
//!   not looked into.
//! - **Spent** is a token on a path a statement of a sequence before the
//!   request used or moved, of those bound after its variable: each such
//!   statement's value is counted by the checker (`spent`), whose hole the
//!   names of the scope keep (`Local::Value`). A fact is copied, and none
//!   is spent.
//! - **A candidate answers** where its type has the request's head and
//!   each argument the request fixes converts with its own. Where exactly
//!   one answers, each argument the request leaves open is required the
//!   same as the token's, in order, and the hole is told the token: an
//!   open argument told otherwise refuses the trial. Two candidates told
//!   apart only by a told argument both answer, and are counted apart. Two
//!   facts that answer and convert are one answer. The
//!   search never guesses and never goes back (Jacobs et al., NFM 2011,
//!   `consume_chunk_core`; Pulte et al., POPL 2023, 2.5).
//! - **The count** of the hole (`holes.rs`) is the count of the token it
//!   was told, at the node it was left out at: the checker refuses a
//!   token used twice there.
//!
//! - **None answers.** A fact no fact in scope answers is left to the
//!   ways after this one (a hypothesis, a default), and what is still
//!   open is LUS2002. A token no candidate answers is built where its
//!   type is a tuple type, or leaves one constructor by its indices that
//!   the module may write (`built`): each binder is left out, so each
//!   `tracked` field is a request of its own. A constructor its module
//!   does not export is LUS4018 there, and so is a request nothing in
//!   scope might answer: no candidate of its head differs from it only by
//!   a fixed argument, which decided equality might prove the same, none
//!   is a value of a `type` or a cell's token, which opening or a cut
//!   might reach, the request is no cell's, which a move might answer, and
//!   no binding by a pattern or path on a call before it in its definition
//!   brought tokens into scope with no name (`left_with_no_name`), which
//!   the candidates do not hold yet. Those are counted apart.
//!
//! Two facts that answer and do not convert are LUS4020. Two tokens that
//! answer are counted apart: in one call the language takes the requests
//! one candidate answers first, and decides addresses, cuts, mends and
//! opening, none of which is written; nor is the proof by decided
//! equality of a fixed argument, nor what an earlier part of the request's
//! own statement spent.
//!
//! Time: for a request, the reading of what is met in scope, and for each
//! candidate of its head one conversion of each argument it fixes and the
//! count of each statement bound since its variable, each asked once; for
//! one none answers, the unification of each constructor of its type with
//! its indices, and the writing of one tuple or one application.

use luminus_checker::{
    Comparison, Head, Hold, Node, Reader, SolutionNode, Standing, TupleExpected,
    Value as CheckerValue, Wrong, constructor_left, held_at, tuple_expected, value_at,
};
use luminus_rules::{
    Acting, Action, Array, Choice, ContentOrder, Datum, Hole, Refusal, Stage, ask, indices, post,
    region, require, tell, waits,
};
use luminus_structures::Handle;

use crate::Elaborating;
use crate::features::At;
use crate::features::entries::{Callee, Leaving, Naming, One, arguments, constructor_applied};
use crate::features::proofs::decided::mention;
use crate::features::proofs::hypothesis::Met;
use crate::holes::{Left, Reading, Stands, entry, place_of};

/// A hole the source leaves out, a binder or a `_`, and the type it is
/// asked for at, as the question that asks for it reads it: the call's
/// entries and the binders it leaves out are there as written, where its
/// type hole reads each argument as a part of its own.
#[derive(Clone, Debug, luminus_rules::Identity, ContentOrder)]
pub struct Request {
    pub(crate) hole: Hole,
    pub(crate) type_: CheckerValue,
}

impl Elaborating<'_> {
    /// That `hole` is asked for at `type_`, a request where that type is
    /// held `tracked`.
    pub(crate) fn token_asked(&self, hole: Hole, type_: CheckerValue) -> TokenAsked {
        TokenAsked(self.requests.intern(Request { hole, type_ }))
    }
}

/// What a request asks of the search: its hole's description, the
/// question it reads the type at, how deep the hole's scope is, and the
/// type; none where the hole is no binder or `_` left out.
#[waits]
fn request_type<'w, 'b>(
    world: &'w Elaborating<'b>,
    request: Handle<Request>,
) -> Result<
    Option<(
        crate::holes::HoleDescription,
        luminus_checker::Asked,
        u32,
        CheckerValue,
    )>,
    Refusal,
> {
    let Request { hole: cell, type_ } = *world.requests.get(request);
    let hole = entry(cell, world).await;
    let (
        Stands::LeftOut {
            left: Left::Binder { .. } | Left::Hole,
            ..
        },
        Some(type_hole),
    ) = (hole.stands, hole.type_)
    else {
        return Ok(None);
    };
    let checker = &world.world;
    let depth = checker.scope_depth(hole.scope);
    let type_term = mention(world, type_hole, depth)
        .map_err(|()| checker.member_fault(checker.scope_member(hole.scope), Wrong::Malformed))?;
    let asked = checker.asked_at(hole.scope, type_term);
    Ok(Some((hole, asked, depth, type_)))
}

/// The feature of the search for tokens and for facts.
pub struct Tokens;
impl luminus_rules::Feature for Tokens {}

/// `feature` with the rules of the search for tokens and for facts.
pub(crate) fn listed<'w, 'b: 'w, R: luminus_rules::Rules<'w, Elaborating<'b>>>(
    feature: luminus_rules::Within<'w, Elaborating<'b>, Tokens, R>,
) -> luminus_rules::Within<
    'w,
    Elaborating<'b>,
    Tokens,
    impl luminus_rules::Rules<'w, Elaborating<'b>>,
> {
    feature
        .perform(token_asked)
        .choose(from_tokens)
        .choose(from_facts)
}

/// The stage of the search for tokens: the first of the language's ways
/// of finding what the source leaves out.
pub(crate) const TOKENS: Stage = Stage(2);

/// The stage of a fact in scope: the fifth, after tokens, a type's one
/// value, decided holes and the table of instances.
pub(crate) const FACTS: Stage = Stage(5);

/// That a hole the source leaves out, asked for at a type, is a request
/// where that type is held `tracked`, or a fact's: an action that
/// propagates, which posts the search (`FromTokens`, `FromFacts`) for
/// those alone.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct TokenAsked(pub(crate) Handle<Request>);

impl Action for TokenAsked {
    type Owner = Tokens;
}

/// The search posted for the hole of `action` where it is a request, or
/// where its type is a fact: of an `external` former, held `ghost`.
#[waits]
pub(crate) fn token_asked<'w, 'b>(
    action: TokenAsked,
    _: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let Some((hole, asked, _, goal)) = request_type(world, action.0).await? else {
        return Ok(());
    };
    // A type the search reads no head of, as a function type or a sort, is
    // no request: its class is not asked.
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let reader = Reader::of(checker, under).in_run(region().await);
    let headed = headed(reader, goal, world)
        .await
        .map_err(|wrong| checker.member_fault(member, wrong))?;
    let Some((head, _)) = headed else {
        return Ok(());
    };
    match held_at(asked, (goal, Standing::Runs), checker).await? {
        Hold::Tracked => post(FromTokens(action.0)).await,
        Hold::Ghost => {
            let Headed::Former(global) = head else {
                return Ok(());
            };
            let declared = reader
                .declaration(global)
                .await
                .map_err(|wrong| checker.member_fault(member, wrong))?;
            if let Some((luminus_terms::Declaration::External { .. }, _)) = declared {
                post(FromFacts(action.0)).await;
            }
        }
        Hold::Free | Hold::Linear => {}
    }
    Ok(())
}

/// That a hole the source leaves out, asked for at a type held `tracked`,
/// takes the token in scope that answers it: an action of the first stage,
/// posted by `TokenAsked`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct FromTokens(pub(crate) Handle<Request>);

impl Action for FromTokens {
    type Owner = Tokens;
}

impl<'b> Choice<Elaborating<'b>> for FromTokens {
    const STAGE: Stage = TOKENS;
    fn hole(self, world: &Elaborating<'b>) -> Option<Hole> {
        Some(world.requests.get(self.0).hole)
    }
}

/// That a hole the source leaves out, asked for at a fact's type, takes
/// the fact in scope that answers it: an action of the fifth stage, posted
/// by `TokenAsked`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct FromFacts(pub(crate) Handle<Request>);

impl Action for FromFacts {
    type Owner = Tokens;
}

impl<'b> Choice<Elaborating<'b>> for FromFacts {
    const STAGE: Stage = FACTS;
    fn hole(self, world: &Elaborating<'b>) -> Option<Hole> {
        Some(world.requests.get(self.0).hole)
    }
}

/// What a search looks for: a token, used once, or a fact, copied.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Sought {
    Token,
    Fact,
}

/// What a request or a candidate reads at its head: what it is applied
/// to there, and the arguments of that application.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Headed {
    Former(luminus_checker::Global),
    Variable(u32),
}

/// The hole of `action` told the one token in scope that answers it.
#[waits]
pub(crate) fn from_tokens<'w, 'b>(
    action: FromTokens,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    searched((action.0, Sought::Token), acting, world).await
}

/// The hole of `action` told the fact in scope that answers it.
#[waits]
pub(crate) fn from_facts<'w, 'b>(
    action: FromFacts,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    searched((action.0, Sought::Fact), acting, world).await
}

/// The hole of `request` told what in scope answers it, as `sought` says:
/// one token, not spent; or a fact, any two that answer converting.
#[waits]
fn searched<'w, 'b>(
    (request, sought): (Handle<Request>, Sought),
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let cell = world.requests.get(request).hole;
    let Some((hole, asked, depth, goal)) = request_type(world, request).await? else {
        return Ok(());
    };
    let Stands::LeftOut {
        statement,
        node,
        locals,
        ..
    } = hole.stands
    else {
        return Ok(());
    };
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let reader = Reader::of(checker, under).in_run(region().await);
    let Some((head, arguments)) = headed(reader, goal, world).await.map_err(fault)? else {
        return Err(fault(Wrong::Malformed));
    };
    let mut open: Array<bool> = Array::new();
    for index in indices(0..arguments.len()) {
        let at_hole = open_argument(reader, arguments.read(world)[index], world)
            .await
            .map_err(fault)?;
        open = open.with(at_hole, world);
    }
    let walk = match sought {
        Sought::Token => Met::Tokens,
        Sought::Fact => Met::Facts,
    };
    let met = crate::features::proofs::hypothesis::met_in_scope(world, (hole, walk)).await?;
    let mut answers: Array<usize> = Array::new();
    // Whether a candidate that does not answer by conversion might yet,
    // by what the search does not write: its fixed arguments proved the
    // same by decided equality, or it opened, cut or moved.
    let mut near = false;
    for at in indices(0..met.len()) {
        let candidate = met.read(world)[at].1;
        let Some((its_head, its_arguments)) =
            headed(reader, candidate, world).await.map_err(fault)?
        else {
            continue;
        };
        if its_head != head || its_arguments.len() != arguments.len() {
            if sought == Sought::Token
                && opened(reader, its_head).await.map_err(fault)?
                && !spent(world, (hole, locals), met.read(world)[at]).await?
            {
                near = true;
            }
            continue;
        }
        let mut fixed_same = true;
        for index in indices(0..arguments.len()) {
            if open.read(world)[index] {
                continue;
            }
            let (asked_for, its_own) = (
                arguments.read(world)[index],
                its_arguments.read(world)[index],
            );
            let same = reader
                .compare(depth, its_own, asked_for, Comparison::Same)
                .await
                .map_err(fault)?;
            if !same {
                fixed_same = false;
                break;
            }
        }
        let spent = match sought {
            Sought::Token => spent(world, (hole, locals), met.read(world)[at]).await?,
            // Finding a fact uses nothing: a fact is copied.
            Sought::Fact => false,
        };
        if fixed_same && !spent {
            answers = answers.with(at, world);
        }
        near |= !fixed_same && !spent;
    }
    // Facts that answer and convert are one answer.
    if sought == Sought::Fact && answers.len() > 1 {
        let first = met.read(world)[answers.read(world)[0]].1;
        let mut one = true;
        for index in indices(1..answers.len()) {
            let other = met.read(world)[answers.read(world)[index]].1;
            if !reader
                .compare(depth, other, first, Comparison::Same)
                .await
                .map_err(fault)?
            {
                one = false;
                break;
            }
        }
        if one {
            answers = Array::of([answers.read(world)[0]], world);
        }
    }
    let &[answer] = answers.read(world) else {
        // Two facts that answer and do not convert are LUS4020. Two tokens
        // are counted apart: the language takes in one call the requests
        // one candidate answers first, which is not written.
        if !answers.is_empty() && sought == Sought::Fact {
            let place = place_of(statement, node);
            return Err(checker.node_fault(member, place, Wrong::SeveralAnswer));
        }
        // A fact no fact in scope answers is left to the ways after this
        // one: a hypothesis in scope, a default, and what is still open
        // is LUS2002 (`language/syntax.md`, What is left out).
        if sought == Sought::Fact {
            return Ok(());
        }
        if !answers.is_empty() {
            return Err(counted_apart(
                world,
                (statement, node, member),
                SEVERAL_ANSWER,
            ));
        }
        // None answers: the request is built where its type allows, and is
        // otherwise LUS4018, where nothing in scope might answer it by what
        // the search does not write yet.
        let place = place_of(statement, node);
        let building = built((cell, hole, goal), acting, world).await?;
        let near = near
            || moved(reader, head).await.map_err(fault)?
            || left_with_no_name(world.syntax.statements[statement as usize], node);
        return match building {
            Building::Built => Ok(()),
            Building::Not if near => Err(counted_apart(
                world,
                (statement, node, member),
                NONE_ANSWERS,
            )),
            Building::Private | Building::Not => {
                Err(checker.node_fault(member, place, Wrong::NoToken))
            }
        };
    };
    let term = met.read(world)[answer].0;
    // The arguments the request leaves open are unified with the token's,
    // argument by argument, in order, so that one whose type names an
    // earlier one is unified after it.
    let its_arguments = match headed(reader, met.read(world)[answer].1, world)
        .await
        .map_err(fault)?
    {
        Some((_, its_arguments)) => its_arguments,
        None => return Err(fault(Wrong::Malformed)),
    };
    for index in indices(0..arguments.len()) {
        if !open.read(world)[index] {
            continue;
        }
        let (asked_for, its_own) = (
            arguments.read(world)[index],
            its_arguments.read(world)[index],
        );
        let same = (asked.context(), its_own, asked_for, Comparison::Same);
        require(checker.converts(asked, same), ()).await;
    }
    // A token is a value of its own, a variable or a field of one: told as
    // a term at the depth of the hole's scope, it is read with no
    // definition a binding gives its variable, which would leave its class
    // with no head (`luminus_checker`, `variable_shape`).
    tell(
        acting,
        cell,
        checker.solved(SolutionNode::Rebuilt(term, depth)),
    )
    .await;
    Ok(())
}

/// Whether `candidate`, met in scope where `hole` stands with the names
/// `locals`, was spent before: on the path a statement of a sequence uses
/// or moves, of those bound after its variable and in scope at the hole,
/// each counted by the checker where it stands (`used_paths`). A use of a
/// value is a use of each of its fields, and a use of a field spends the
/// value whole. A statement that binds by a pattern is not counted.
/// O(those statements), each count asked once by the engine.
#[waits]
fn spent<'w, 'b>(
    world: &'w Elaborating<'b>,
    (hole, locals): (crate::holes::HoleDescription, crate::holes::Locals),
    (term, _, level): (luminus_terms::Term, CheckerValue, u32),
) -> Result<bool, Refusal> {
    let checker = &world.world;
    let fields = Array::of(path_of(world, term).into_iter(), world);
    for after in indices(level as usize + 1..world.locals(locals).len()) {
        let crate::holes::Local::Value {
            value: Some(value), ..
        } = world.locals(locals)[after]
        else {
            continue;
        };
        let bound = entry(value, world).await;
        let depth = checker.scope_depth(bound.scope);
        let mention = mention(world, value, depth).map_err(|()| {
            checker.member_fault(checker.scope_member(hole.scope), Wrong::Malformed)
        })?;
        let typing: luminus_checker::TypingQuestion =
            checker.infer(checker.asked_at(bound.scope, mention)).into();
        let typed = luminus_checker::typed(typing).await?;
        let uses = ask(checker.count(typing, typed, Standing::Runs)).await?;
        let path = fields.read(world);
        let used = checker.used_paths(uses).into_iter().any(|(used, taken)| {
            used == level
                && taken
                    .iter()
                    .zip(path.iter())
                    .all(|(one, other)| one == other)
        });
        if used {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The fields `term`, a variable or a field of one at any depth, takes of
/// its variable, outermost first.
fn path_of(world: &Elaborating<'_>, term: luminus_terms::Term) -> Vec<u32> {
    let written = world.world.growing();
    let mut fields = Vec::new();
    let mut at = term;
    while let luminus_terms::Form::Projection { value, field } = written.form(at) {
        fields.push(field);
        at = value;
    }
    fields.reverse();
    fields
}

/// A request no candidate answers by conversion, where the language may
/// still answer it: a token built, opened, moved, proved the same by the
/// arithmetic, or a field of a result read by a path.
const NONE_ANSWERS: &str = "a token no candidate answers";

/// A request several candidates answer, where another request of its call
/// that one answers, an address, or a cut or a mend at it, may tell them
/// apart.
const SEVERAL_ANSWER: &str = "a token several candidates answer";

/// The refusal of a request the search does not answer yet, counted apart
/// at the node it was left out at.
fn counted_apart(
    world: &Elaborating<'_>,
    (statement, node, member): (u32, luminus_syntax::Node, luminus_terms::Member),
    form: &'static str,
) -> Refusal {
    world
        .world
        .node_fault(member, place_of(statement, node), Wrong::Unwritten(form))
}

/// Whether a token whose type has the head `its_head` may be opened, cut
/// or moved for a request of another head: a value of a `type`, whose
/// indices may leave it one constructor, or a cell's token, whose
/// content may hold the token asked (`language/tokens.md`, Opening).
#[waits]
fn opened<'w, 'b>(reader: Reader<'w, 'b>, its_head: Headed) -> Result<bool, Wrong> {
    let Headed::Former(global) = its_head else {
        return Ok(false);
    };
    if moved(reader, its_head).await? {
        return Ok(true);
    }
    Ok(matches!(
        reader.declaration(global).await?,
        Some((luminus_terms::Declaration::Former { .. }, _))
    ))
}

/// Whether the statement `statement`, before its node `before`, writes
/// what brings tokens into scope with no name that the candidates do not
/// hold yet (`language/syntax.md`, Patterns and A call that is no term):
/// a binding by a pattern, whose `tracked` fields left out come into
/// scope, or a path on a call, `give().made`, whose result's other
/// `tracked` fields do. O(the nodes before `before`).
fn left_with_no_name(
    statement: luminus_syntax::Statement<'_>,
    before: luminus_syntax::Node,
) -> bool {
    use luminus_syntax::NodeKind;
    (0..before.index()).any(|index| {
        let node = luminus_syntax::Node::from_index(index);
        match statement.kind(node) {
            NodeKind::Binding => true,
            NodeKind::Operand => {
                let mut called = false;
                statement.children(node).any(|postfix| {
                    match statement.kind(postfix) {
                        NodeKind::Call => called = true,
                        NodeKind::Field => return called,
                        _ => {}
                    }
                    false
                })
            }
            _ => false,
        }
    })
}

/// Whether a request of the head `head` may be answered by a move of the
/// tokens of a cell, which the search does not write: a `Frozen` thawed,
/// a cut, a mend or the bytes of a cell (`language/tokens.md`, The moves).
#[waits]
fn moved<'w, 'b>(reader: Reader<'w, 'b>, head: Headed) -> Result<bool, Wrong> {
    let Headed::Former(global) = head else {
        return Ok(false);
    };
    Ok(matches!(
        reader.known(global),
        Some(luminus_terms::Known::Former {
            memory: Some(_),
            ..
        })
    ))
}

/// What came of building a request no token answers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Building {
    /// Its value is written, each `tracked` field a request of its own.
    Built,
    /// Its type leaves one constructor, which its module does not export:
    /// such a request is LUS4018 outside its module.
    Private,
    /// Its type is no tuple type and leaves no one constructor.
    Not,
}

/// The request `cell`, `hole` what it is, of the type `goal`, which no
/// token in scope answers, built where its type is a tuple type or leaves
/// one constructor by its indices that the module may write
/// (`language/tokens.md`, Building): each binder is left out and found as
/// a call's is, so each `tracked` field is a request and each erased one
/// is found as an implicit binder. The hole is required to be what is
/// built. Time: the constructors' unification with the type's indices,
/// and the writing and the check of one tuple or one application.
#[waits]
fn built<'w, 'b>(
    (cell, hole, goal): (Hole, crate::holes::HoleDescription, CheckerValue),
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<Building, Refusal> {
    let (
        Stands::LeftOut {
            statement,
            node,
            locals,
            ..
        },
        Some(type_hole),
    ) = (hole.stands, hole.type_)
    else {
        return Ok(Building::Not);
    };
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let at = At {
        hole: cell,
        statement: world.syntax.statements[statement as usize],
        index: statement,
        node,
        reading: Reading::Value,
        locals,
        scope: hole.scope,
        type_: Some(type_hole),
    };
    let asked = checker.asked_at(hole.scope, at.mention(world, type_hole)?);
    let term = match tuple_expected(asked, goal, checker).await? {
        TupleExpected::Tuple(binders) => {
            let filling = (crate::holes::Binders::of(binders), Array::new(), None, 0);
            let naming = (Naming::Callee(Callee::Erased), One::ByPlace, Leaving::Found);
            let fields = arguments((at, acting), filling, naming, world).await?;
            checker.growing().tuple(fields.read(world))
        }
        TupleExpected::Row => return Ok(Building::Not),
        TupleExpected::Neither => {
            let reader = Reader::of(checker, under).in_run(region().await);
            let Some((Headed::Former(former), _)) =
                headed(reader, goal, world).await.map_err(fault)?
            else {
                return Ok(Building::Not);
            };
            let declared = reader.declaration(former).await.map_err(fault)?;
            let Some((luminus_terms::Declaration::Former { .. }, _)) = declared else {
                return Ok(Building::Not);
            };
            let Some(number) = constructor_left(asked, goal, checker).await? else {
                return Ok(Building::Not);
            };
            let constructor =
                checker.source(former.source).constructors(former.member)[number as usize];
            let Some((name, writes)) = constructor_written(former, constructor, world) else {
                return Err(fault(Wrong::Malformed));
            };
            if !writes {
                return Ok(Building::Private);
            }
            constructor_applied((at, acting), (name, Array::new()), goal, world).await?
        }
    };
    let checked = checker.asked_at(hole.scope, term).expecting(Some(goal));
    ask(checker.check(checked)).await?;
    let mention = at.mention(world, cell)?;
    let value = value_at(checker.asked_at(hole.scope, mention), mention, checker).await?;
    let made = value_at(checker.asked_at(hole.scope, term), term, checker).await?;
    let same = (asked.context(), value, made, Comparison::Same);
    require(checker.converts(asked, same), ()).await;
    Ok(Building::Built)
}

/// The name of the constructor `constructor` of `former`, none inside
/// where it has none, and whether the module in work may write it: a
/// constructor of its own file, or one its module exports.
fn constructor_written<'b>(
    former: luminus_checker::Global,
    constructor: luminus_terms::Member,
    world: &Elaborating<'b>,
) -> Option<(Option<&'b str>, bool)> {
    match world.world.imported_block(former.source) {
        None => world
            .syntax
            .frame
            .constructor_name(former.member, constructor)
            .map(|name| (name, true)),
        Some(block) => {
            let crate::Syntax { names, program, .. } = world.syntax;
            let written = names
                .constructors_of(program, block, former.member)
                .iter()
                .find(|written| written.member == constructor)?;
            Some((
                written.name.as_deref(),
                names.may_write(program, block, written),
            ))
        }
    }
}

/// Whether `argument`, of a request, is open: what the source leaves out,
/// a binder of the call or a `_`, stands at its head, or a hole stands
/// inside it, wholly or in part, as `.Initialized(v)` with `v` left out.
/// Any other hole at its head, as the type the elaborator made for a
/// value under a branch, is decided by its own rule: it is read through
/// once told, and what it holds is read the same way. The search reads
/// no absence, which two runs of it at one barrier would read in an
/// order: a hole the source leaves out is open whether or not it is
/// told. O(the holes read through).
#[waits]
fn open_argument<'w, 'b>(
    reader: Reader<'w, 'b>,
    argument: CheckerValue,
    world: &'w Elaborating<'b>,
) -> Result<bool, Wrong> {
    let mut argument = argument;
    while let Some(cell) = reader.store().hole_as_it_stands(argument) {
        if left_out(entry(cell, world).await.stands, world) {
            return Ok(true);
        }
        match reader.hole_read_once(argument).await? {
            Some(read) => argument = read,
            None => return Err(Wrong::Malformed),
        }
    }
    Ok(reader.store().mentions_hole(argument))
}

/// Whether a hole that stands as `stands` stands for what the source
/// leaves out, or for its type, or was pruned from such a hole.
fn left_out(stands: Stands, world: &Elaborating<'_>) -> bool {
    let mut stands = stands;
    loop {
        match stands {
            Stands::LeftOut { .. } => return true,
            Stands::PrunedFrom(of) | Stands::TypeOf(of) => stands = *world.stands.get(of),
            _ => return false,
        }
    }
}

/// What `value` reads at its weak head, where it is applied to a `type`, a
/// constructor, a member that does not open or a variable: that, and the
/// arguments it is applied to. None for any other value.
#[waits]
fn headed<'w, 'b>(
    reader: Reader<'w, 'b>,
    value: CheckerValue,
    world: &'w Elaborating<'b>,
) -> Result<Option<(Headed, Array<CheckerValue>)>, Wrong> {
    let read = reader.weak_head(value).await?;
    let store = reader.store();
    Ok(match store.node(read) {
        Node::Rigid {
            global, arguments, ..
        } => Some((
            Headed::Former(global),
            Array::of(store.list(arguments).iter().copied(), world),
        )),
        Node::Waits { head, spine } => {
            let headed = match head {
                Head::Global(global, _) => Headed::Former(global),
                Head::Variable(level) => Headed::Variable(level),
                _ => return Ok(None),
            };
            let mut arguments = Vec::new();
            for elimination in store.eliminations(spine) {
                let luminus_checker::Elimination::Apply(applied) = elimination else {
                    return Ok(None);
                };
                arguments.extend_from_slice(store.list(applied));
            }
            Some((headed, Array::of(arguments, world)))
        }
        _ => None,
    })
}
