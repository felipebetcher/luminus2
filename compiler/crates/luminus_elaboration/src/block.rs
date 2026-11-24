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
//! - Then which members are actions, found from what every member's
//!   attempts told, read whole, and stated (`actions_found`).
//! - Then what the block asks of the members that stood (`BlockEnds`), in
//!   an action of its own (`EndBlock`), so a conflict there is a refusal
//!   too, with the questions asked again of a member whose attempt read
//!   as none a member found an action; and its levels, read whole by the
//!   try. A fault of the ends that
//!   names a member is the one error of its statement, and the ends are
//!   asked again over the members of the other statements; one that names
//!   none, or a refusal of the levels, is each member's that stood.
//!
//! The answer says, for each member, that it stands or its refusal.
//!
//! Time: two holes and two attempts for each member, and twice the steps
//! of a member that fails; a term read through once for each fact.

use luminus_checker::{
    ActionTold, BlockEnds, ElaborateBlock, Elaborated, FoundKind, KindAt, MemberFact, MemberPart,
    Solution, Solved, Source, Wrong, levels_settled, value_at,
};
use luminus_rules::{
    Acting, Action, Array, Cell, Fact, Join, Order, Refusal, Value, ValueId, ask, attempt,
    attempt_in, final_value, indices, lead, owned, post, require, settled_value, waits,
};
use luminus_structures::{Dictionary, Handle};
use luminus_terms::{Class, Declaration, Member, Polarities, SourcePlace, Term};

use luminus_syntax::{BinderForm, Expression, Node, Statement, StatementForm};

use crate::Elaborating;
use crate::attributes;
use crate::frame::{Laid, Laying};
use crate::holes::{Reading, Stands, TypeOfHole, made};
use crate::marks::{Marking, marking};

/// The question of the block in work, its try taking its steps in `order`.
pub fn block_question(order: Order) -> ElaborateBlock {
    ElaborateBlock(order)
}

#[waits]
pub(crate) fn elaborate_block<'w, 'b>(
    question: ElaborateBlock,
    acting: Acting,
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
    // Which members are actions, found once every member's attempts have
    // ended, and stated for what reads them after.
    let (actions, again) = actions_found((count, acting), world).await;
    checker.state_actions(actions.read(checker)).await;
    // What the block asks of the members that stood, in an action of its
    // own (`EndBlock`). A fault there that names a member is the one error
    // of its statement, and the ends are asked again over the members of
    // the other statements; one that names none is each member's.
    let statement_of = |member: Member| world.syntax.frame.members[member.index()].statement;
    let mut round = 0;
    loop {
        let ends = {
            let asked_again: Vec<Member> = again
                .read(checker)
                .iter()
                .copied()
                .filter(|member| stood.read(checker).contains(member))
                .collect();
            checker.block_ends(stood.read(checker), &asked_again)
        };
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
    kinds_found(question, stood, world).await;
    // The levels of the block, read whole: where they do not settle, the
    // refusal is each member's that stood.
    let levels = match levels_settled(acting, checker).await {
        Ok(levels) => Some(levels),
        Err(refusal) => {
            said = refused_where(said, &stood, &|_| true, refusal, world);
            None
        }
    };
    Ok(checker.elaborated(
        checker.elaborations_said(said.read(checker)),
        levels,
        actions.read(checker),
    ))
}

/// Which of the block's `count` members are actions, at what rank, and
/// which members' questions are asked again where they are stated.
///
/// A member's attempt reads each member of the block as no action, since
/// what is one depends on the bodies of the whole cycle, and tells what it
/// found (`luminus_checker`, `actions.rs`): a reason of its own, each
/// member it mentions where it runs, and each member it read as none. The
/// try reads that whole once every attempt has ended. The actions are the
/// members a reason of their own reaches backwards along the mentions,
/// the least set the rules allow, and one breadth-first walk from the
/// members with a reason of their own finds them all, each at the rank
/// the checker checks: one more than the rank of the member it was
/// reached from (Dowling and Gallier, "Linear-time algorithms for testing
/// the satisfiability of propositional Horn formulae", 1984). A member
/// that read as none a member found an action read it otherwise than the
/// block states, so its questions are asked again at the end, where the
/// actions are stated.
///
/// Time: O(members + what was told).
#[waits]
fn actions_found<'w, 'b>(
    (count, acting): (usize, Acting),
    world: &'w Elaborating<'b>,
) -> (Array<luminus_terms::Acts>, Array<Member>) {
    let checker = &world.world;
    let told = checker.actions_told_items(luminus_checker::actions_told(acting, checker).await);
    let mut rank: Vec<u32> = vec![0; count];
    let mut users: Vec<Vec<usize>> = vec![Vec::new(); count];
    let mut reached: Vec<usize> = Vec::new();
    for told in &told {
        match *told {
            ActionTold::Own { member } => {
                if rank[member.index()] == 0 {
                    rank[member.index()] = 1;
                    reached.push(member.index());
                }
            }
            ActionTold::Mentions { member, of } => users[of.index()].push(member.index()),
            ActionTold::ReadAsNone { .. } => {}
        }
    }
    let mut next = 0;
    while let Some(&member) = reached.get(next) {
        next += 1;
        for &user in &users[member] {
            if rank[user] == 0 {
                rank[user] = rank[member] + 1;
                reached.push(user);
            }
        }
    }
    let actions = rank
        .iter()
        .map(|&rank| match std::num::NonZeroU32::new(rank) {
            Some(rank) => luminus_terms::Acts::Yes { rank },
            None => luminus_terms::Acts::No,
        });
    let mut again: Vec<Member> = told
        .iter()
        .filter_map(|told| match *told {
            ActionTold::ReadAsNone { member, of } if rank[of.index()] > 0 => Some(member),
            _ => None,
        })
        .collect();
    again.dedup();
    (Array::of(actions, checker), Array::of(again, checker))
}

/// Each kind nobody wrote in a member that stood, a site of the block
/// (`KindAt`), asked once the members are told, and told as `KindFound`,
/// which freezing writes. It runs before the levels are read whole, which
/// the classes it reads may tell.
#[waits]
fn kinds_found<'w, 'b>(
    question: ElaborateBlock,
    stood: Array<Member>,
    world: &'w Elaborating<'b>,
) -> () {
    let checker = &world.world;
    let written = checker.growing();
    let members = stood;
    for index in indices(0..members.len()) {
        let member = members.read(checker)[index];
        let told: luminus_checker::Told =
            final_value(owned(question, MemberFact::Body(member))).await;
        let Some(declaration) = checker.told_declaration(told.id()) else {
            continue;
        };
        let body = match declaration {
            luminus_terms::Declaration::Definition { body, .. } => Some(body),
            _ => None,
        };
        let sites = Array::of(
            std::iter::once(declaration.type_())
                .chain(body)
                .flat_map(|term| written.unknowns(term))
                .filter(|cell| !cell.is_hole()),
            checker,
        );
        for at in indices(0..sites.len()) {
            let site = sites.read(checker)[at];
            if let (Ok(found), Some((_, _, place))) =
                (ask(KindAt(site)).await, checker.kind_sites.get(&site))
            {
                luminus_rules::tells::<KindFound>()
                    .tell(question, KindFound::at(place), found)
                    .await;
            }
        }
    }
}

/// The kind found at a site of the block (`KindAt`), by the place of the
/// function type it is the kind of, told once.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct KindFound {
    pub statement: u32,
    pub node: u32,
}

impl KindFound {
    pub(crate) fn at(place: luminus_terms::SourcePlace) -> KindFound {
        KindFound {
            statement: place.statement,
            node: place.node,
        }
    }
}

impl Value for KindFound {
    fn id(self) -> ValueId {
        (self.statement, self.node).id()
    }
    fn of(id: ValueId) -> KindFound {
        let (statement, node) = <(u32, u32)>::of(id);
        KindFound { statement, node }
    }
}

impl Fact for KindFound {
    type Holds = FoundKind;
}

impl<'b> Join<Elaborating<'b>> for KindFound {
    /// Told once.
    fn join(self, old: FoundKind, new: FoundKind, _: &Elaborating<'b>) -> Option<FoundKind> {
        (old == new).then_some(old)
    }
    fn is_final(self, _: FoundKind, _: &Elaborating<'b>) -> bool {
        true
    }
    fn holds_a_hole(self, _: FoundKind, _: &Elaborating<'b>) -> bool {
        false
    }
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
pub struct EndBlock(pub(crate) Handle<(ElaborateBlock, BlockEnds, u32)>);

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
        Ok(read) => Some((read.declared(), Source::Written)),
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
        (
            Ok(MemberRead::Signature {
                hole, type_: term, ..
            }),
            Laying::Definition,
        ) => {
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
        (Ok(read), _) => (Some(read.declared()), None),
        (Err(refused), _) => (None, Some(refused)),
    };
    let told = told.map(|declaration| (declaration, Source::Written));
    checker.tell_member(MemberFact::Body(member), told).await;
    luminus_rules::tells::<Verdict>()
        .tell(block, Verdict(member), world.verdicts.intern(refused))
        .await;
    Ok(())
}

/// `term`, a term of the store that grows under `depth` binders, written
/// again there as a member's attempt freezes it: each hole it reaches at
/// the solution it is settled at (`settled_value`), the least by what it
/// holds of those its equations take as one, so the same in every order,
/// once nothing in the attempt that made it can move; and the holes that
/// mentions, each once. A hole settled at no value is undecided: its lead
/// never comes, and the engine refuses the attempt as stuck there, at the
/// hole.
///
/// Time: O(the nodes that mention a hole, and the solutions read) to find
/// the holes; then the walk (`GrowingTerms::written_through`).
#[waits]
fn settled_through<'w, 'b>(
    (member, acting): (Member, Acting),
    (depth, term): (u32, Term),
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
        // A kind's site is no hole: it stays, read where the block is
        // whole (`kinds_found`).
        let Some(hole) = cell.hole() else {
            continue;
        };
        if told.get(&cell, checker).is_some() {
            continue;
        }
        // A hole its maker decides is written as its rule bound it, the
        // same in every order, where its class may hold values other rules
        // told; one bound to another hole, as that hole.
        let mut at = hole;
        let solved = loop {
            let decided = crate::holes::entry(at.cell(), world)
                .await
                .stands
                .decided_by_its_rule();
            let solved = match decided {
                true => luminus_rules::bound::<Solved>(at).await,
                false => match settled_value::<Solved>(acting, at).await {
                    Some(solved) => solved,
                    None => {
                        lead::<luminus_checker::Lead>(at).await;
                        return Err(checker.member_fault(member, Wrong::Malformed));
                    }
                },
            };
            match checker.solution(solved) {
                Solution::Hole(next) if decided && next.hole().is_some() => {
                    at = next.hole().expect("a hole");
                }
                _ => break solved,
            }
        };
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
            depth,
            term,
            &mut |cell| match solution(cell) {
                Some(Solution::Scoped(term, _)) => Some(term),
                _ => None,
            },
            &mut |cell| match solution(cell) {
                Some(Solution::Kind(kind)) => Some(luminus_terms::Kinded::Is(kind)),
                _ if !cell.is_hole() => Some(luminus_terms::Kinded::Waits(cell)),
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
    /// A type written: the hole of its node, its term, and what the
    /// statement declares besides.
    Signature {
        hole: Cell,
        type_: Term,
        declaring: Declaring,
    },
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

    /// What a signature's attempt read declares, with no body.
    fn declared(self) -> Declaration {
        match self {
            MemberRead::Signature {
                type_, declaring, ..
            } => declaring.of(type_),
            MemberRead::Inferred { type_, .. } | MemberRead::Body(type_) => {
                Declaration::Declared { type_ }
            }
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

/// What a member's statement declares besides its type, read from the
/// syntax in its signature's attempt, where what does not fit is its
/// fault: the kind the frame lays, with what the attributes give
/// (`attributes.rs`) and, of an `external`, the mark before its type and
/// where `...` stands.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Declaring {
    Definition,
    Former {
        parameters: u32,
        tag: Option<u8>,
    },
    Constructor {
        former: Member,
        number: u32,
    },
    External {
        mark: Option<Class>,
        variadic: Option<u32>,
        polarities: Polarities,
        depth: Option<u8>,
    },
}

impl Declaring {
    /// The declaration of the type `type_`, with no body.
    fn of(self, type_: Term) -> Declaration {
        match self {
            Declaring::Definition => Declaration::Declared { type_ },
            Declaring::Former { parameters, tag } => Declaration::Former {
                type_,
                parameters,
                tag,
            },
            Declaring::Constructor { former, number } => Declaration::Constructor {
                type_,
                former,
                number,
            },
            Declaring::External {
                mark,
                variadic,
                polarities,
                depth,
            } => Declaration::External {
                type_,
                mark,
                variadic,
                polarities,
                depth,
            },
        }
    }
}

/// What the statement of `member`, laid as `laid`, declares besides its
/// type (`Declaring`), or the fault of what does not fit, at its node or
/// its token. A `type`'s attributes are read by its former, and a
/// constructor has none.
fn declaring(
    member: Member,
    (laid, statement): (Laid, Statement<'_>),
    world: &Elaborating<'_>,
) -> Result<Declaring, Refusal> {
    let checker = &world.world;
    let fault = |misread| match misread {
        attributes::Misread::Node(node, wrong) => {
            let place = crate::holes::place_of(laid.statement, node);
            checker.node_fault(member, place, wrong)
        }
        attributes::Misread::Token(token, wrong) => {
            let place = luminus_checker::TokenPlace {
                statement: laid.statement,
                token: token.word(),
            };
            checker.token_fault(member, place, wrong)
        }
    };
    let read = |written, target| attributes::read(statement, written, target).map_err(fault);
    match (laid.kind, statement.statement(statement.root())) {
        (Laying::Constructor { former, number, .. }, _) => {
            Ok(Declaring::Constructor { former, number })
        }
        (Laying::Former { parameters, .. }, StatementForm::Definition { attributes, .. }) => {
            let target = attributes::Target::Definition {
                function: false,
                type_: true,
            };
            let tag = read(attributes, target)?.tag;
            Ok(Declaring::Former { parameters, tag })
        }
        (
            Laying::External,
            StatementForm::External {
                attributes,
                declared_type,
                ..
            },
        ) => {
            let (mark, constant, type_) = external_type(statement, declared_type);
            // A declared value is no key: `constant` stands at the head of
            // the type of a binder or of a result.
            if constant {
                return Err(fault(attributes::Misread::Node(
                    declared_type,
                    Wrong::MarkDoesNotFit,
                )));
            }
            let read = read(attributes, attributes::Target::External { type_ })?;
            Ok(Declaring::External {
                mark,
                variadic: variadic(statement, type_),
                polarities: read.polarities,
                depth: read.depth,
            })
        }
        (
            Laying::Definition,
            StatementForm::Definition {
                attributes, value, ..
            },
        ) => {
            let function = match marking(statement, value) {
                Marking::Kind(_, operand) => operand,
                _ => value,
            };
            let function = matches!(
                statement.expression(function),
                Expression::Function { body: Some(_), .. } | Expression::Lambda { .. }
            );
            let target = attributes::Target::Definition {
                function,
                type_: false,
            };
            read(attributes, target)?;
            Ok(Declaring::Definition)
        }
        // A forward declaration with no definition.
        (Laying::Definition, StatementForm::Declaration { .. }) => Ok(Declaring::Definition),
        _ => Err(checker.member_fault(member, Wrong::Malformed)),
    }
}

/// LUS1007 at the name of a statement of `member` that gives a name a
/// statement before it gives: of the file, or of the block. A constructor
/// gives the file no name.
fn given_once(member: Member, laid: Laid, world: &Elaborating<'_>) -> Result<(), Refusal> {
    if let Laying::Constructor { .. } = laid.kind {
        return Ok(());
    }
    let syntax = world.syntax;
    for at in std::iter::once(laid.statement).chain(laid.declared) {
        let statement = syntax.statements[at as usize];
        let Some(name) = crate::frame::name_token(statement) else {
            continue;
        };
        let before = syntax
            .names
            .named_before(statement.token_text(name), at)
            .is_some();
        if before || syntax.frame.gives_again(at) {
            let place = luminus_checker::TokenPlace {
                statement: at,
                token: name.word(),
            };
            return Err(world.world.token_fault(member, place, Wrong::DefinedTwice));
        }
    }
    Ok(())
}

/// What the declared type of an `external`, written at `node`, says of
/// the name that holds the value (`language/syntax.md`, Declared values):
/// its class, whether it is a key, and the type under the mark.
fn external_type(statement: Statement<'_>, node: Node) -> (Option<Class>, bool, Node) {
    marking(statement, node).of_binder(node)
}

/// How many binders of the function type written at `node` stand before
/// its `...`, where it writes one (`language/compilation.md`, Declared
/// functions): `...` is no binder, and the declaration states where it
/// stands.
fn variadic(statement: Statement<'_>, node: Node) -> Option<u32> {
    let Expression::Function { mut binders, .. } = statement.expression(node) else {
        return None;
    };
    let before =
        binders.position(|binder| matches!(statement.binder(binder), BinderForm::Variadic))?;
    u32::try_from(before).ok()
}

/// The statement and the node a member's type hole stands for, and how
/// it is read: its written type, or its forward declaration's; the
/// signature of a function written with its body, under its mark or none;
/// the `type` or the constructor that declares it. None where nothing
/// writes the type.
fn type_node(laid: Laid, statements: &[Statement<'_>]) -> Option<(u32, Node, Reading)> {
    let statement = statements[laid.statement as usize];
    let at = |(node, reading)| (laid.statement, node, reading);
    match laid.kind {
        Laying::Former { node, .. } | Laying::Constructor { node, .. } => {
            Some(at((node, Reading::Signature)))
        }
        Laying::External => match statement.statement(statement.root()) {
            StatementForm::External { declared_type, .. } => Some(at((
                external_type(statement, declared_type).2,
                Reading::Value,
            ))),
            _ => None,
        },
        Laying::Definition => {
            if let Some(declaration) = laid.declared {
                return declared_type(statements[declaration as usize])
                    .map(|type_| (declaration, type_, Reading::Value));
            }
            match statement.statement(statement.root()) {
                StatementForm::Definition {
                    declared_type: Some(type_),
                    ..
                }
                | StatementForm::Declaration {
                    declared_type: type_,
                    ..
                } => Some(at((type_, Reading::Value))),
                StatementForm::Definition { value, .. } if with_body(statement, value) => {
                    Some(at((value, Reading::Signature)))
                }
                _ => None,
            }
        }
    }
}

/// The statement and the node of the type a member declared ahead writes
/// again, which must convert with the type its hole stands for
/// (`language/syntax.md`, Definitions): of a definition, the type its
/// definition writes; of a `type`, the type its declaration writes, as
/// the type is that of its parameters.
fn written_again(laid: Laid, statements: &[Statement<'_>]) -> Option<(u32, Node)> {
    let declaration = laid.declared?;
    match laid.kind {
        Laying::Former { .. } => {
            declared_type(statements[declaration as usize]).map(|type_| (declaration, type_))
        }
        Laying::Definition => match statements[laid.statement as usize]
            .statement(statements[laid.statement as usize].root())
        {
            StatementForm::Definition {
                declared_type: Some(type_),
                ..
            } => Some((laid.statement, type_)),
            _ => None,
        },
        Laying::Constructor { .. } | Laying::External => None,
    }
}

/// The type a forward declaration writes.
fn declared_type(statement: Statement<'_>) -> Option<Node> {
    match statement.statement(statement.root()) {
        StatementForm::Declaration { declared_type, .. } => Some(declared_type),
        _ => None,
    }
}

/// Whether `node` is a function written with its body, under the mark
/// of its kind or none.
fn with_body(statement: Statement<'_>, node: Node) -> bool {
    let function = match marking(statement, node) {
        Marking::Kind(_, function) => function,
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
    let standing_for = move |(at, node, reading)| Stands::Node {
        statement: at,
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
    let declaring = match run {
        Run::Signature => {
            let declaring = declaring(member, (laid, statement), world)?;
            given_once(member, laid, world)?;
            declaring
        }
        Run::Body { .. } | Run::Defined { .. } => Declaring::Definition,
    };
    match (run, type_node(laid, world.syntax.statements)) {
        (Run::Signature, Some(node)) => {
            let typed = (scope(MemberPart::Type)?, TypeOfHole::None);
            let again = written_again(laid, world.syntax.statements);
            let hole = made(acting, standing_for(node), typed, world).await?;
            let declared = (declaring.of(mention(hole)), Source::Written);
            // Asked of the term the hole stands for, so a refusal of it
            // stands at its node; of a member declared ahead, at the
            // value of its definition, which is what declares it
            // (`tests/usage/class_errors.lus`, `kept_ahead`).
            let place = match (laid.declared, value_node(statement)) {
                (Some(_), Some(value)) => crate::holes::place_of(laid.statement, value),
                _ => crate::holes::place_of(node.0, node.1),
            };
            ask(checker.declare_question(member, declared))
                .await
                .map_err(|refused| checker.placed_at_node(refused, place))?;
            let type_ = settled_through((member, acting), (0, mention(hole)), world).await?;
            // What a member declared ahead writes of its type again
            // converts with it, a fault of its node.
            if let Some((at, node)) = again {
                let hole = made(
                    acting,
                    standing_for((at, node, Reading::Value)),
                    typed,
                    world,
                )
                .await?;
                let place = crate::holes::place_of(at, node);
                let placed = move |refused| checker.placed_at_node(refused, place);
                let asked = checker.asked_at(typed.0, mention(hole));
                ask(checker.infer(asked)).await.map_err(placed)?;
                let written = settled_through((member, acting), (0, mention(hole)), world).await?;
                let asked = checker.asked_at(typed.0, written);
                let held = value_at(asked, written, checker).await?;
                let declared = value_at(asked, type_, checker).await?;
                // The attempt requires the one conversion of two terms with
                // no hole: it fails where they do not convert.
                let mismatch = Wrong::Mismatch {
                    found: Some(held),
                    expected: declared,
                };
                attempt(acting, same_as(asked, (held, declared), world))
                    .await
                    .map_err(|_| checker.node_fault(member, place, mismatch))?;
            }
            Ok(world.members_read.intern(MemberRead::Signature {
                hole,
                type_,
                declaring,
            }))
        }
        (Run::Signature, None) => {
            let StatementForm::Definition { value, .. } = statement.statement(statement.root())
            else {
                return Err(malformed);
            };
            let place = SourcePlace {
                statement: laid.statement,
                node: statement.root().word(),
            };
            let scope = scope(MemberPart::Found)?;
            let typed = (scope, TypeOfHole::Sorted(place));
            let body = made(
                acting,
                standing_for((laid.statement, value, Reading::Inferred)),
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
            let type_ = settled_through((member, acting), (0, mention(type_)), world).await?;
            let body = settled_through((member, acting), (0, mention(body)), world).await?;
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
            // A forward declaration with no definition in its file, said
            // at its name.
            let value = match statement.statement(statement.root()) {
                StatementForm::Definition { value, .. } => value,
                StatementForm::Declaration { name, .. } => {
                    let place = luminus_checker::TokenPlace {
                        statement: laid.statement,
                        token: name.word(),
                    };
                    let wrong = Wrong::DeclarationWithoutDefinition;
                    return Err(checker.token_fault(member, place, wrong));
                }
                _ => return Err(malformed),
            };
            let node = (laid.statement, value, Reading::Value);
            let typed = (scope(MemberPart::Body)?, TypeOfHole::Given(type_));
            let hole = made(acting, standing_for(node), typed, world).await?;
            let declaration = Declaration::Definition {
                type_: signature,
                body: mention(hole),
            };
            ask(checker.define_question(member, (declaration, Source::Written))).await?;
            let body = settled_through((member, acting), (0, mention(hole)), world).await?;
            Ok(world.members_read.intern(MemberRead::Body(body)))
        }
    }
}

/// That `held` and `declared` are the same where `asked` is asked.
#[waits]
fn same_as<'w, 'b>(
    asked: luminus_checker::Asked,
    (held, declared): (luminus_checker::Value, luminus_checker::Value),
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    require(world.world.same_at(asked, (held, declared)), &[], ()).await;
    Ok(())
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
        .type_
        .ok_or_else(|| world.world.member_fault(member, Wrong::Malformed))
}
