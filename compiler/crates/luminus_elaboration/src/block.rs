//! A block (`scratchpad/kernel-on-machine/design.md`, What a definition
//! asks): the elaborator's block question, `ElaborateBlock`, whose rule is
//! the block's try.
//!
//! - Each member is an action the try posts (`ElaborateMember`), its
//!   signature then its body, all at once: a reader waits on the fact it
//!   reads, so no order of the members is kept, and a signature may
//!   unfold the body of a member before it. The signature's attempt makes
//!   the hole of the member's type and asks `Declare` of it; the body's
//!   makes the hole of its body, of that type, and asks `Define`. Each
//!   hole stands for the member's statement. A hole is made inside the
//!   attempt that decides it: an attempt that tells a hole made outside it
//!   waits for the store around to bind it, and never settles.
//! - Members read each other through facts of the block
//!   (`luminus_checker`, `member_facts.rs`): once a member's signature
//!   attempt has ended, its task tells `Signature(member)` its declared
//!   type, every hole read through, or that it failed; once its body
//!   attempt has ended, `Body(member)` its definition, or its declared
//!   type alone where the body failed; then `Verdict(member)`, that it
//!   stands or its refusal, which the try reads. A term with its holes
//!   read through is written again into the store that grows
//!   (`GrowingTerms::written_through`), once each hole it reaches is
//!   bound, by the attempt that made the holes before it ends: a hole is
//!   decided in the attempt that makes it, so one nothing decides is a
//!   group the engine refuses as stuck there, and no hole is read after
//!   its attempt.
//! - A member whose attempt fails is run again with its steps taken in
//!   the order of the source (`attempt_in(Order::Source, ..)`): the
//!   verdict is the same in every order, and that run is refused with the
//!   fault it meets first, the member's (`language/errors.md`, What a run
//!   reports; `faults.rs`). A member that fails keeps its declared type,
//!   and nothing reads its body.
//! - Then what the block asks of the members that stood (`BlockEnds`), in
//!   an action of its own (`EndBlock`), so a conflict there is a refusal
//!   too; and its levels, read whole by the try. A fault of the ends that
//!   names a member is the one error of its statement, and the ends are
//!   asked again over the members of the other statements; one that names
//!   none, or a refusal of the levels, is each member's that stood.
//!
//! The answer says, for each member, that it stands or its refusal.
//!
//! Time: two holes and two attempts for each member, and twice the steps
//! of a member that fails; a term read through once for each fact.

use luminus_checker::{
    BlockEnds, ElaborateBlock, Elaborated, MemberFact, MemberPart, Solution, Solved, Source, Wrong,
    levels_settled, value_at,
};
use luminus_rules::{
    Acting, Action, Array, Cell, Fact, FactRef, Join, Order, Refusal, Value, ValueId, ask, attempt,
    attempt_in, final_value, indices, owned, post, require, waits,
};
use luminus_structures::{Dictionary, Handle};
use luminus_terms::{Declaration, Member, SourcePlace, Term};

use luminus_syntax::{Expression, Node, Statement, StatementForm};

use crate::Elaborating;
use crate::frame::{Laid, Laying};
use crate::holes::{Reading, Stands, TypeOfHole, made};

/// The question of the block in work, its try taking its steps in `order`.
pub fn block_question(order: Order) -> ElaborateBlock {
    ElaborateBlock(order)
}

#[waits]
pub(crate) fn elaborate_block<'w, 'b>(
    question: ElaborateBlock,
    world: &'w Elaborating<'b>,
) -> Result<Elaborated, Refusal> {
    let checker = &world.world;
    let count = world.syntax.frame.members.len();
    for index in indices(0..count) {
        post(ElaborateMember {
            block: question,
            member: Member::of_index(index),
        })
        .await;
    }
    let mut said = Array::new();
    let mut stood = Array::new();
    for index in indices(0..count) {
        let member = Member::of_index(index);
        let verdict: Handle<Option<Refusal>> = final_value(owned(question, Verdict(member))).await;
        let refused = *world.verdicts.get(verdict);
        if refused.is_none() {
            stood = stood.with(member, checker);
        }
        said = said.with(refused, checker);
    }
    // What the block asks of the members that stood, in an action of its
    // own (`EndBlock`). A fault there that names a member is the one error
    // of its statement, and the ends are asked again over the members of
    // the other statements; one that names none is each member's.
    let statement_of = |member: Member| world.syntax.frame.members[member.index()].statement;
    let mut round = 0;
    loop {
        let ends = checker.block_ends(stood.read(checker));
        post(EndBlock(world.ends.intern((question, ends, round)))).await;
        let ended: Handle<Option<Refusal>> = final_value(owned(question, Ended(round))).await;
        let Some(refusal) = *world.verdicts.get(ended) else {
            break;
        };
        let named = checker
            .fault_of(refusal)
            .and_then(|fault| fault.member)
            .filter(|member| stood.read(checker).contains(member));
        let refused = |other: &Member| match named {
            Some(member) => statement_of(*other) == statement_of(member),
            None => true,
        };
        said = refused_where(said, &stood, &refused, refusal, world);
        let left: Vec<Member> = stood
            .read(checker)
            .iter()
            .copied()
            .filter(|other| !refused(other))
            .collect();
        stood = Array::of(left, checker);
        round += 1;
    }
    // The levels of the block, read whole: where they do not settle, the
    // refusal is each member's that stood.
    let levels = match levels_settled(checker).await {
        Ok(levels) => Some(levels),
        Err(refusal) => {
            said = refused_where(said, &stood, &|_| true, refusal, world);
            None
        }
    };
    Ok(checker.elaborated(checker.elaborations_said(said.read(checker)), levels))
}

/// `said`, with `refusal` for each member of `stood` that `refused` holds.
fn refused_where(
    said: Array<Option<Refusal>>,
    stood: &Array<Member>,
    refused: &dyn Fn(&Member) -> bool,
    refusal: Refusal,
    world: &Elaborating<'_>,
) -> Array<Option<Refusal>> {
    let checker = &world.world;
    let now: Vec<Option<Refusal>> = said
        .read(checker)
        .iter()
        .enumerate()
        .map(|(index, said)| {
            let member = Member::of_index(index);
            match stood.read(checker).contains(&member) && refused(&member) {
                true => Some(refusal),
                false => *said,
            }
        })
        .collect();
    Array::of(now, checker)
}

/// What the block asks of the members that stood at its end (`BlockEnds`),
/// in a round of its try, interned in the world: an action, so the ends
/// are asked in an attempt of their own, run again in the order of the
/// source where it fails, and a conflict there is a refusal, as a member's
/// is (`faults.rs`). It tells `Ended` of its round.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct EndBlock(Handle<(ElaborateBlock, BlockEnds, u32)>);

impl Value for EndBlock {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> EndBlock {
        EndBlock(Handle::of(id))
    }
}

impl Action for EndBlock {}

#[waits]
pub(crate) fn end_block<'w, 'b>(
    action: EndBlock,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let (block, ends, round) = *world.ends.get(action.0);
    let refused = match attempt(acting, ends_stand(ends, world)).await {
        Ok(()) => None,
        Err(_) => attempt_in(acting, Order::Source, ends_stand(ends, world))
            .await
            .err(),
    };
    luminus_rules::tells::<Ended>()
        .tell(block, Ended(round), world.verdicts.intern(refused))
        .await;
    Ok(())
}

/// That the ends `ends` stand.
#[waits]
fn ends_stand<'w, 'b>(ends: BlockEnds, _: &'w Elaborating<'b>) -> Result<(), Refusal> {
    ask(ends).await
}

/// What the ends of a round said: none where they stand, or the refusal.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Ended(pub u32);

impl Value for Ended {
    fn id(self) -> ValueId {
        self.0.id()
    }
    fn of(id: ValueId) -> Ended {
        Ended(u32::of(id))
    }
}

impl Fact for Ended {
    type Holds = Handle<Option<Refusal>>;
}

impl<'b> Join<Elaborating<'b>> for Ended {
    /// Told once.
    fn join(
        self,
        old: Handle<Option<Refusal>>,
        new: Handle<Option<Refusal>>,
        _: &Elaborating<'b>,
    ) -> Option<Handle<Option<Refusal>>> {
        (old == new).then_some(old)
    }
    fn is_final(self, _: Handle<Option<Refusal>>, _: &Elaborating<'b>) -> bool {
        true
    }
    fn holds_a_hole(self, _: Handle<Option<Refusal>>, _: &Elaborating<'b>) -> bool {
        false
    }
}

/// Whether a member stands, or its refusal: told by its task once its
/// body's attempt has ended, and read by the try.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Verdict(pub Member);

impl Value for Verdict {
    fn id(self) -> ValueId {
        (self.0.index() as u32).id()
    }
    fn of(id: ValueId) -> Verdict {
        Verdict(Member::of_index(u32::of(id) as usize))
    }
}

impl Fact for Verdict {
    type Holds = Handle<Option<Refusal>>;
}

impl<'b> Join<Elaborating<'b>> for Verdict {
    /// Told once.
    fn join(
        self,
        old: Handle<Option<Refusal>>,
        new: Handle<Option<Refusal>>,
        _: &Elaborating<'b>,
    ) -> Option<Handle<Option<Refusal>>> {
        (old == new).then_some(old)
    }
    fn is_final(self, _: Handle<Option<Refusal>>, _: &Elaborating<'b>) -> bool {
        true
    }
    fn holds_a_hole(self, _: Handle<Option<Refusal>>, _: &Elaborating<'b>) -> bool {
        false
    }
}

/// The work of a member in the try of its block: its signature, then its
/// body where its signature stood, each fact told once its attempt has
/// ended, then its verdict. An action, posted by the block's question:
/// it opens attempts and makes holes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ElaborateMember {
    pub block: ElaborateBlock,
    pub member: Member,
}

impl Value for ElaborateMember {
    fn id(self) -> ValueId {
        (self.block, self.member.index() as u32).id()
    }
    fn of(id: ValueId) -> ElaborateMember {
        let (block, member) = <(ElaborateBlock, u32)>::of(id);
        ElaborateMember {
            block,
            member: Member::of_index(member as usize),
        }
    }
}

impl Action for ElaborateMember {}

#[waits]
pub(crate) fn elaborate_member<'w, 'b>(
    action: ElaborateMember,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let ElaborateMember { block, member } = action;
    let checker = &world.world;
    let laid = world.syntax.frame.members[member.index()];
    // Where nothing writes its type, the signature's attempt reads its
    // body too, and its type is that body's type.
    let signature = stands((member, acting), Run::Signature, world).await?;
    let told = match signature {
        Ok(read) => Some((declared(laid.kind, read.term()), Source::Written)),
        Err(_) => None,
    };
    checker
        .tell_member(MemberFact::Signature(member), told)
        .await;
    let (told, refused) = match (signature, laid.kind) {
        // Its body was read with its type, which it gave.
        (
            Ok(MemberRead::Inferred {
                type_: signature,
                body: written,
            }),
            Laying::Definition,
        ) => {
            let run = Run::Defined { signature, written };
            match stands((member, acting), run, world).await? {
                Ok(_) => (
                    Some(Declaration::Definition {
                        type_: signature,
                        body: written,
                    }),
                    None,
                ),
                Err(refused) => (
                    Some(Declaration::Declared { type_: signature }),
                    Some(refused),
                ),
            }
        }
        (Ok(MemberRead::Signature { hole, type_: term }), Laying::Definition) => {
            let run = Run::Body {
                type_: hole,
                signature: term,
            };
            match stands((member, acting), run, world).await? {
                Ok(read) => (
                    Some(Declaration::Definition {
                        type_: term,
                        body: read.term(),
                    }),
                    None,
                ),
                Err(refused) => (Some(Declaration::Declared { type_: term }), Some(refused)),
            }
        }
        (Ok(read), kind) => (Some(declared(kind, read.term())), None),
        (Err(refused), _) => (None, Some(refused)),
    };
    let told = told.map(|declaration| (declaration, Source::Written));
    checker.tell_member(MemberFact::Body(member), told).await;
    luminus_rules::tells::<Verdict>()
        .tell(block, Verdict(member), world.verdicts.intern(refused))
        .await;
    Ok(())
}

/// `term`, a term of the store that grows under no binder, written again
/// there with every hole it reaches read through: each hole's final
/// solution, and the holes that mentions, each once. It runs in the
/// attempt that made the holes, so it waits for each to be decided there,
/// and a hole nothing decides is a group the engine refuses as stuck.
///
/// Time: O(the nodes that mention a hole, and the solutions read) to find
/// the holes; then the walk (`GrowingTerms::written_through`).
#[waits]
fn read_through<'w, 'b>(
    member: Member,
    term: Term,
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let checker = &world.world;
    let written = checker.growing();
    let mut told: Dictionary<Cell, Solved> = Dictionary::new();
    let mut pending = Array::of(written.unknowns(term), checker);
    let mut next = 0;
    while next < pending.len() {
        let cell = pending.read(checker)[next];
        next += 1;
        if told.get(&cell, checker).is_some() {
            continue;
        }
        let solved: Solved = final_value(FactRef::Made(cell)).await;
        told = told.insert(cell, solved, checker);
        if let Solution::Scoped(inner, _) = checker.solution(solved) {
            pending = pending.extended(written.unknowns(inner), checker);
        }
    }
    let solution = |cell| {
        told.get(&cell, checker)
            .map(|solved| checker.solution(solved))
    };
    written
        .written_through(
            0,
            term,
            &mut |cell| match solution(cell) {
                Some(Solution::Scoped(term, _)) => Some(term),
                _ => None,
            },
            &mut |cell| match solution(cell) {
                Some(Solution::Kind(kind)) => Some(kind),
                _ => None,
            },
        )
        .map_err(|_| checker.member_fault(member, Wrong::Malformed))
}

/// Whether the run `run` of `member` stands, asked in an attempt of its
/// own that makes the member's hole: what it read (`run_of`), or its
/// refusal as a run in the order of the source meets it.
#[waits]
fn stands<'w, 'b>(
    (member, acting): (Member, Acting),
    run: Run,
    world: &'w Elaborating<'b>,
) -> Result<Result<MemberRead, Refusal>, Refusal> {
    let read = match attempt(acting, run_of((member, acting), run, world)).await {
        Ok(read) => Ok(read),
        Err(_) => attempt_in(acting, Order::Source, run_of((member, acting), run, world)).await,
    };
    Ok(read.map(|read| *world.members_read.get(read)))
}

/// What a member's attempt read, every hole it made read through before
/// it ends (`run_of`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum MemberRead {
    /// A type written: the hole of its node, and its term.
    Signature { hole: Cell, type_: Term },
    /// A type found from the body: the type, and the body.
    Inferred { type_: Term, body: Term },
    /// A body.
    Body(Term),
}

impl MemberRead {
    /// The term of the member's node: its type, or its body.
    fn term(self) -> Term {
        match self {
            MemberRead::Signature { type_, .. } | MemberRead::Inferred { type_, .. } => type_,
            MemberRead::Body(body) => body,
        }
    }
}

/// What an attempt of a member runs.
#[derive(Clone, Copy, Debug)]
enum Run {
    /// Its signature; where nothing writes its type, its body read with
    /// its type found from it.
    Signature,
    /// Its body, of the type hole `type_`, against its signature as told.
    Body { type_: Cell, signature: Term },
    /// Its definition, of the body its signature's attempt read,
    /// `written`, against its signature as told.
    Defined { signature: Term, written: Term },
}

/// The declaration of a member of the kind `kind` the frame gives, of
/// the type `type_`, with no body.
fn declared(kind: Laying, type_: Term) -> Declaration {
    match kind {
        Laying::Definition => Declaration::Declared { type_ },
        Laying::Former { parameters, .. } => Declaration::Former {
            type_,
            parameters,
            tag: None,
        },
        Laying::Constructor { former, number, .. } => Declaration::Constructor {
            type_,
            former,
            number,
        },
    }
}

/// The node a member's type hole stands for, and how it is read: its
/// written type; the signature of a function written with its body, under
/// its mark or none; the `type` or the constructor that declares it. None
/// where nothing writes the type.
fn type_node(laid: Laid, statement: Statement<'_>) -> Option<(Node, Reading)> {
    match laid.kind {
        Laying::Former { node, .. } | Laying::Constructor { node, .. } => {
            Some((node, Reading::Signature))
        }
        Laying::Definition => match statement.statement(statement.root()) {
            StatementForm::Definition {
                declared_type: Some(type_),
                ..
            } => Some((type_, Reading::Value)),
            StatementForm::Definition { value, .. } if with_body(statement, value) => {
                Some((value, Reading::Signature))
            }
            _ => None,
        },
    }
}

/// Whether `node` is a function written with its body, under a mark or
/// none.
fn with_body(statement: Statement<'_>, node: Node) -> bool {
    let function = match statement.expression(node) {
        Expression::Marked {
            mark: Some(_),
            operand,
            ..
        } => operand,
        _ => node,
    };
    matches!(
        statement.expression(function),
        Expression::Function { body: Some(_), .. }
    )
}

/// The node of a definition's value.
fn value_node(statement: Statement<'_>) -> Option<Node> {
    match statement.statement(statement.root()) {
        StatementForm::Definition { value, .. } => Some(value),
        _ => None,
    }
}

/// The steps of `run`: the member's hole made, standing for its node, and
/// the checker's question asked of the declaration it writes. Where
/// nothing writes its type, its signature is its body inferred, its type
/// hole required to be what is found, then declared
/// (`scratchpad/kernel-on-machine/design.md`, What a definition asks).
/// A body is defined against its signature as told, and a body read with
/// its signature as read through: terms with no hole, as every other
/// reader reads them. A hole is decided in the attempt that makes it: the
/// attempt reads its terms through before it ends, so a hole nothing
/// decides is a group the engine refuses as stuck there, and no hole is
/// read after its attempt.
#[waits]
fn run_of<'w, 'b>(
    (member, acting): (Member, Acting),
    run: Run,
    world: &'w Elaborating<'b>,
) -> Result<Handle<MemberRead>, Refusal> {
    let checker = &world.world;
    let laid = world.syntax.frame.members[member.index()];
    let statement = world.syntax.statements[laid.statement as usize];
    let malformed = checker.member_fault(member, Wrong::Malformed);
    let scope = |part| checker.member_scope(member, part).ok_or(malformed);
    let locals = world.no_locals();
    let standing_for = |(node, reading)| Stands::Node {
        statement: laid.statement,
        node,
        reading,
        locals,
    };
    let written = checker.growing();
    let mention = |hole| {
        written
            .unknown(0, hole, &[])
            .expect("a hole of no variable")
    };
    match (run, type_node(laid, statement)) {
        (Run::Signature, Some(node)) => {
            let typed = (scope(MemberPart::Type)?, TypeOfHole::None);
            let hole = made(acting, standing_for(node), typed, world).await?;
            let declaring = (declared(laid.kind, mention(hole)), Source::Written);
            ask(checker.declare_question(member, declaring)).await?;
            let type_ = read_through(member, mention(hole), world).await?;
            Ok(world
                .members_read
                .intern(MemberRead::Signature { hole, type_ }))
        }
        (Run::Signature, None) => {
            let value = match statement.statement(statement.root()) {
                StatementForm::Definition { value, .. } => value,
                StatementForm::External { .. } => {
                    return Err(checker.member_fault(member, Wrong::Unwritten("an external")));
                }
                StatementForm::Declaration { .. } => {
                    let wrong = Wrong::Unwritten("a forward declaration");
                    return Err(checker.member_fault(member, wrong));
                }
                StatementForm::Binding { .. } => {
                    let wrong = Wrong::Unwritten("names from a module");
                    return Err(checker.member_fault(member, wrong));
                }
                _ => return Err(malformed),
            };
            let place = SourcePlace {
                statement: laid.statement,
                node: statement.root().word(),
            };
            let scope = scope(MemberPart::Found)?;
            let typed = (scope, TypeOfHole::Sorted(place));
            let body = made(
                acting,
                standing_for((value, Reading::Inferred)),
                typed,
                world,
            )
            .await?;
            let type_ = type_of(member, body, world).await?;
            let asked = checker.asked_at(scope, mention(body));
            let found = ask(checker.infer(asked)).await?;
            let held = value_at(asked, mention(type_), checker).await?;
            require(
                checker.same_at(asked, (held, checker.type_found(found))),
                &[],
                (),
            )
            .await;
            let declaration = Declaration::Declared {
                type_: mention(type_),
            };
            ask(checker.declare_question(member, (declaration, Source::Written))).await?;
            let type_ = read_through(member, mention(type_), world).await?;
            let body = read_through(member, mention(body), world).await?;
            Ok(world
                .members_read
                .intern(MemberRead::Inferred { type_, body }))
        }
        (Run::Defined { signature, written }, _) => {
            let definition = Declaration::Definition {
                type_: signature,
                body: written,
            };
            ask(checker.define_question(member, (definition, Source::Written))).await?;
            Ok(world.members_read.intern(MemberRead::Body(written)))
        }
        (Run::Body { type_, signature }, _) => {
            let value = value_node(statement).ok_or(malformed)?;
            let node = (value, Reading::Value);
            let typed = (scope(MemberPart::Body)?, TypeOfHole::Given(type_));
            let hole = made(acting, standing_for(node), typed, world).await?;
            let declaration = Declaration::Definition {
                type_: signature,
                body: mention(hole),
            };
            ask(checker.define_question(member, (declaration, Source::Written))).await?;
            let body = read_through(member, mention(hole), world).await?;
            Ok(world.members_read.intern(MemberRead::Body(body)))
        }
    }
}

/// The type hole of `hole`, a hole `member`'s attempt made with one.
#[waits]
fn type_of<'w, 'b>(
    member: Member,
    hole: Cell,
    world: &'w Elaborating<'b>,
) -> Result<Cell, Refusal> {
    crate::holes::entry(hole, world)
        .await
        .and_then(|entry| entry.type_)
        .ok_or_else(|| world.world.member_fault(member, Wrong::Malformed))
}
