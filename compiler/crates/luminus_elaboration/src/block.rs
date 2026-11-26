//! A block (`scratchpad/kernel-on-machine/design.md`, What a definition
//! asks): the elaborator's block question, `ElaborateBlock`, whose rule is
//! the block's try.
//!
//! - Each member is an action the try posts (`ElaborateMember`), its
//!   signature then its body, all at once and each in the block's own
//!   work, not in an attempt: a reader waits on the fact it reads, so no
//!   order of the members is kept, and a signature may unfold the body of
//!   a member before it. The signature makes the hole of the member's type
//!   and asks `Declare` of it; the body makes the hole of its body, of
//!   that type, and asks `Define`. Each hole stands for the member's
//!   statement.
//! - Members read each other through facts of the block
//!   (`luminus_checker`, `member_facts.rs`): once a member's signature is
//!   read, its work tells `Signature(member)` its declared type, every
//!   hole read through; once its body is, `Body(member)` its definition. A
//!   term with its holes read through is written again into the store that
//!   grows (`GrowingTerms::written_through`) once the block's work is
//!   stable, each hole at the value it settles at: one nothing decides
//!   leaves the work stuck there, which the engine refuses at the hole.
//! - A member that goes wrong refuses its action, a conflict of the
//!   block's work. The block is then refused, and the engine explains it
//!   past every such conflict, so each member that goes wrong on its own
//!   leaves a root, and the world says each (`Runs::fault`, `faults.rs`).
//!   A member whose work reads what another got wrong waits on it for
//!   ever and reports nothing of its own: the other's error stands for
//!   both. A cycle is one block (`language/theory.md`, Blocks), so its
//!   members are never set apart to report alone
//!   (`scratchpad/kernel-on-machine/engine.md`, section 10, What reports
//!   on its own).
//! - Then which members are actions, found from what every member's work
//!   told, read whole, and stated (`actions_found`); and the list each
//!   member goes down by, found from the calls every member's work told,
//!   read whole (`termination.rs`), and told for freezing to state
//!   (`ListsFound`). A member of a part that goes down by none is said
//!   apart: the core infers no measure.
//! - Then what the block asks of its members at its end (`BlockEnds`),
//!   asked by the try in rounds: a refusal there that names a member is
//!   the one error of its statement, and the ends are asked again over the
//!   members of the other statements; one that names none is each
//!   member's. A refusal of the ends reads members as written through,
//!   which names no node, and is said where the term it refused was
//!   written (`Placings`). Then how each declared function that stood
//!   crosses to C, where it is a C symbol (`symbols_found`), told for the
//!   names. Then its levels, read whole: a refusal of them is each
//!   member's that has none.
//!
//! The answer says, for each member, that it stands or the refusal its
//! ends or its levels gave; a member whose own work goes wrong refuses the
//! block instead.
//!
//! Time: two holes for each member; each round of the ends asks them over
//! the members left, at most one round for each statement.

use luminus_checker::{
    ActionTold, DeclarationPart, ElaborateBlock, Elaborated, FoundKind, KindAt, MemberFact,
    MemberPart, SolutionNode, Solved, Source, Wrong, instance_slot, levels_settled, value_at,
};
use luminus_rules::{
    Acting, Action, Array, ContentOrder, Datum, Fact, Hole, PlacedNowhere, Refusal, Single, Until,
    ask, attempt, final_value, head, indices, known_by, owned, post, require, settled, waits,
};
use luminus_structures::{Dictionary, Handle};
use luminus_terms::{Class, Declaration, Member, Polarities, SourcePlace, Term};

use luminus_syntax::{BinderForm, Expression, Node, Statement, StatementForm};

use crate::Elaborating;
use crate::attributes;
use crate::frame::{Laid, Laying};
use crate::holes::{Reading, Stands, TypeOfHole, made};
use crate::marks::{Marking, marking};

/// The question of the block in work.
pub fn block_question() -> ElaborateBlock {
    ElaborateBlock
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
            member: Member::of_index(index),
        })
        .await;
    }
    let members = Array::of((0..count).map(Member::of_index), checker);
    let mut said = Array::of(std::iter::repeat_n(None, count), checker);
    // Which members are actions, found once every member's work has told
    // what it found, and stated for what reads them after. A member's work
    // tells its body last, after its questions: the try waits on each, so
    // a barrier a member's work waits at before its body is checked, as
    // its signature's, reads nothing whole.
    for index in indices(0..members.len()) {
        let member = members.read(checker)[index];
        let part = DeclarationPart::Body;
        let Single(_) = final_value(owned(question, MemberFact { member, part })).await;
    }
    let (actions, again) = actions_found((count, acting), world).await;
    checker.state_actions(actions.read(checker)).await;
    // The lists the cycle goes down by, found from the calls every
    // member's work told, and told for freezing to state; a member of a
    // part that goes down by none is refused.
    let told = luminus_checker::calls_told(acting, checker).await;
    let (lists, refused) = lists_found(told, count, world);
    luminus_rules::tells::<ListsFound>()
        .tell(question, ListsFound, Single(lists))
        .await;
    // Where each member holds what may not end, found from the places
    // every member's work told, and told for freezing to state.
    let held = luminus_checker::holds_told(acting, checker).await;
    let (holds, through_own) = holds_found((held, told), world);
    luminus_rules::tells::<HoldsFound>()
        .tell(question, HoldsFound, Single(holds))
        .await;
    // What the block asks of its members at its end. A refusal there that
    // names a member is the one error of its statement, and the ends are
    // asked again over the members of the other statements; one that
    // names none is each member's.
    let statement_of = |member: Member| world.syntax.frame.members[member.index()].statement;
    // A part no list goes down by may go down by a measure the checker
    // infers, which the core does not: it is said apart, not as LUS5005.
    for index in indices(0..refused.len()) {
        let member = refused.read(checker)[index];
        let refusal = checker.member_fault(member, Wrong::Unwritten(INFERRED_MEASURE));
        said = refused_where(said, &members, &|other| *other == member, refusal, world);
    }
    for index in indices(0..through_own.len()) {
        let member = through_own.read(checker)[index];
        let refusal = checker.member_fault(member, Wrong::Unwritten(HELD_THROUGH_OWN));
        said = refused_where(said, &members, &|other| *other == member, refusal, world);
    }
    let mut stood = Array::of(
        members.read(checker).iter().copied().filter(|member| {
            !refused.read(checker).contains(member) && !through_own.read(checker).contains(member)
        }),
        checker,
    );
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
        let Err(refusal) = ask(ends).await else {
            break;
        };
        let refusal = placed_where_written(question, refusal, world).await;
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
    }
    let (found, refused) = symbols_found(stood, world).await;
    for index in indices(0..refused.len()) {
        let (member, refusal) = refused.read(checker)[index];
        let refusal = placed_where_written(question, refusal, world).await;
        said = refused_where(said, &stood, &|other| *other == member, refusal, world);
        let left: Vec<Member> = stood
            .read(checker)
            .iter()
            .copied()
            .filter(|other| *other != member)
            .collect();
        stood = Array::of(left, checker);
    }
    luminus_rules::tells::<SymbolsFound>()
        .tell(question, SymbolsFound, Single(found))
        .await;
    kinds_found(question, members, world).await;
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
/// A member's work reads each member of the block as no action, since
/// what is one depends on the bodies of the whole cycle, and tells what it
/// found (`luminus_checker`, `actions.rs`): a reason of its own, each
/// member it mentions where it runs, and each member it read as none. The
/// try reads that whole once nothing in the block's work can move. The actions are the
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

/// What a recursion that goes down by no list is said as: the language
/// tries a measure next (`language/values.md`, How it ends).
pub(crate) const INFERRED_MEASURE: &str = "a recursion that goes down by an inferred measure";

/// The lists the block's `count` members go down by, found from the
/// calls `told` (`termination.rs`), each member's by its index; and the
/// members of a part that goes down by none.
fn lists_found(
    told: luminus_checker::CallsToldSet,
    count: usize,
    world: &Elaborating<'_>,
) -> (FoundLists, Array<Member>) {
    let checker = &world.world;
    let calls = checker.calls_told_items(told);
    let found = crate::termination::member_lists(count, &calls);
    let refused = Array::of(
        found
            .iter()
            .enumerate()
            .filter(|(_, list)| list.is_none())
            .map(|(index, _)| Member::of_index(index)),
        checker,
    );
    let lists: Lists = found
        .into_iter()
        .map(|list| list.unwrap_or_default().into())
        .collect();
    (FoundLists(world.lists.intern(lists)), refused)
}

/// What a member that calls one of its own cycle that holds what may not
/// end is said as: what that one holds reaches the caller only once the
/// cycle's places are stated, which its attempt does not read.
pub(crate) const HELD_THROUGH_OWN: &str =
    "a call of a member of its own cycle that holds what may not end";

/// Where each member of the block holds what may not end, from the places
/// `held` its work told, each stated once, a place below one that holds
/// everything below it left out; and the members that call one of their
/// own cycle that holds something (`HELD_THROUGH_OWN`), by the calls
/// `called`. O(the places and the calls told, and the sort of them).
fn holds_found(
    (held, called): (luminus_checker::HoldsToldSet, luminus_checker::CallsToldSet),
    world: &Elaborating<'_>,
) -> (FoundHolds, Array<Member>) {
    let checker = &world.world;
    let places = checker.holds_told_items(held);
    let kept: Box<[luminus_checker::HoldTold]> = places
        .iter()
        .filter(|place| {
            !places.iter().any(|other| {
                other.member == place.member
                    && other.through.is_none()
                    && other.at.len() < place.at.len()
                    && place.at.starts_with(&other.at)
            }) && !(place.through.is_some()
                && places.iter().any(|other| {
                    other.member == place.member
                        && other.through.is_none()
                        && place.at.starts_with(&other.at)
                }))
        })
        .cloned()
        .collect();
    let mut through_own: Vec<Member> = checker
        .calls_told_items(called)
        .into_iter()
        .filter(|call| places.iter().any(|place| place.member == call.callee))
        .map(|call| call.caller)
        .collect();
    through_own.sort_unstable();
    through_own.dedup();
    (
        FoundHolds(world.holds.intern(kept)),
        Array::of(through_own, checker),
    )
}

/// Where the block's members hold what may not end, as its try found it
/// (`holds_found`), told once for freezing to state.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, luminus_rules::ContentOrder)]
pub struct HoldsFound;

/// What `HoldsFound` holds: each place, with the member that holds it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct FoundHolds(pub(crate) luminus_structures::Handle<Box<[luminus_checker::HoldTold]>>);

/// Told once.
impl Fact for HoldsFound {
    type Holds = Single<FoundHolds>;
}

/// The lists the block's members go down by, as its try found them
/// (`lists_found`), told once for freezing to state.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, luminus_rules::ContentOrder)]
pub struct ListsFound;

/// What `ListsFound` holds: each member's list, by its index.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct FoundLists(pub(crate) luminus_structures::Handle<Lists>);

/// The list each member of a block goes down by, by its index.
pub(crate) type Lists = Box<[Box<[luminus_terms::Measure]>]>;

/// Told once.
impl Fact for ListsFound {
    type Holds = Single<FoundLists>;
}

/// How each declared function of the block that stood crosses to C
/// (`luminus_checker::Crossed`), asked where the block is whole, and the
/// refusal of each that does not. A declared function of the library is
/// an instruction of the backend's table, no symbol of C, and is not
/// asked (`language/compilation.md`, Declared functions). Time: one
/// question for each member declared so.
#[waits]
fn symbols_found<'w, 'b>(
    stood: Array<Member>,
    world: &'w Elaborating<'b>,
) -> (FoundSymbols, Array<(Member, Refusal)>) {
    let checker = &world.world;
    let mut found = Array::new();
    let mut refused = Array::new();
    if !world.syntax.names.header.library {
        for index in indices(0..stood.len()) {
            let member = stood.read(checker)[index];
            if world.syntax.frame.members[member.index()].kind != Laying::External {
                continue;
            }
            match ask(luminus_checker::Crossed { member }).await {
                Ok(crosses) => found = found.with((member, crosses), checker),
                Err(refusal) => refused = refused.with((member, refusal), checker),
            }
        }
    }
    let found: Symbols = found.read(checker).into();
    (FoundSymbols(world.symbols.intern(found)), refused)
}

/// How the block's declared functions that stood cross to C
/// (`symbols_found`), told once.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, luminus_rules::ContentOrder)]
pub struct SymbolsFound;

/// What `SymbolsFound` holds: each declared function that stood, with
/// how it crosses.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct FoundSymbols(pub(crate) Handle<Symbols>);

/// Each declared function of a block that stood, with how it crosses.
pub(crate) type Symbols = Box<[(Member, luminus_checker::CrossesAs)]>;

/// Told once.
impl Fact for SymbolsFound {
    type Holds = Single<FoundSymbols>;
}

/// Each kind nobody wrote in a member, a site of the block (`KindAt`),
/// asked once the members are told, and told as `KindFound`, which
/// freezing writes. It runs before the levels are read whole, which the
/// classes it reads may tell.
#[waits]
fn kinds_found<'w, 'b>(
    question: ElaborateBlock,
    members: Array<Member>,
    world: &'w Elaborating<'b>,
) -> () {
    let checker = &world.world;
    let written = checker.growing();
    for index in indices(0..members.len()) {
        let member = members.read(checker)[index];
        let Single(told) = final_value(owned(
            question,
            MemberFact {
                member,
                part: DeclarationPart::Body,
            },
        ))
        .await;
        let declaration = checker.told_declaration(told);
        let body = match declaration {
            luminus_terms::Declaration::Definition { body, .. } => Some(body),
            _ => None,
        };
        let sites = Array::of(
            std::iter::once(declaration.type_())
                .chain(body)
                .flat_map(|term| written.unknowns(term))
                .filter_map(Hole::named),
            checker,
        );
        for at in indices(0..sites.len()) {
            let site = sites.read(checker)[at];
            let (made, _) = checker
                .kind_sites
                .get(&site)
                .expect("a kind site is kept where it is made");
            let place = checker.kind_sites_made.get(made).place;
            if let Ok(found) = ask(KindAt(site)).await {
                luminus_rules::tells::<KindFound>()
                    .tell(question, KindFound::at(place), Single(found))
                    .await;
            }
        }
    }
}

/// The kind found at a site of the block (`KindAt`), by the place of the
/// function type it is the kind of, told once.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, luminus_rules::ContentOrder)]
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

/// Told once.
impl Fact for KindFound {
    type Holds = Single<FoundKind>;
}

/// That `member`, written `#[instance]` at the node `attribute` of the
/// statement `statement`, is in the table of instances at the slot of its
/// declared type `type_` (`language/tokens.md`, The table of instances),
/// told as `InstanceFound`, which freezing and the names read. Its type is
/// a trait at a type whose head is a declared former, past the binders of
/// a function type, and it stands in the module of the trait or of the
/// former, else LUS1015 at the attribute; a slot a block before it in the
/// module fills is LUS1007 there.
#[waits]
fn instance_stated<'w, 'b>(
    member: Member,
    (statement, attribute): (u32, Node),
    type_: Term,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    let place = crate::holes::place_of(statement, attribute);
    let scope = checker
        .member_scope(member, MemberPart::Type)
        .ok_or_else(|| checker.member_fault(member, Wrong::Malformed))?;
    let asked = checker.asked_at(scope, type_);
    let value = value_at(asked, type_, checker).await?;
    let does_not_fit = move || checker.node_fault(member, place, Wrong::Attribute);
    let Some((trait_, former)) = instance_slot(asked, value, checker).await? else {
        return Err(does_not_fit());
    };
    let names = world.syntax.names;
    let slot = (
        crate::features::table::slot_key(world, trait_),
        crate::features::table::slot_key(world, former),
    );
    let own = |(address, _): luminus_names::Key| address == 0 || names.holds(address);
    if !own(slot.0) && !own(slot.1) {
        return Err(does_not_fit());
    }
    if names.instances.contains_key(&slot) {
        return Err(checker.node_fault(member, place, Wrong::DefinedTwice));
    }
    let slotted = Slotted(world.instance_slots.intern((trait_, former)));
    luminus_rules::tells::<InstanceFound>()
        .tell(block_question(), InstanceFound { member }, Single(slotted))
        .await;
    Ok(())
}

/// That a member of the block is in the table of instances, at the slot
/// its fact holds (`instance_stated`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, luminus_rules::ContentOrder)]
pub struct InstanceFound {
    pub member: Member,
}

/// The trait and the former of a slot of the table, interned in the
/// world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct Slotted(pub(crate) Handle<(luminus_checker::Global, luminus_checker::Global)>);

/// Told once.
impl Fact for InstanceFound {
    type Holds = Single<Slotted>;
}

/// Where each term a member's type and body were written as stands in
/// the source: for each hole the walk read through (`settled_placed`), the term
/// written in its place, how many holes read through stand around it,
/// and the place its maker made it for, in the order the walk wrote
/// them. A place stays beside the term, as the root `CLAUDE.md` asks: a
/// check that reads the body as written through, with no hole, finds
/// the node of what it refuses here.
pub(crate) type Placings = Box<[(Term, u32, SourcePlace)]>;

/// Where the terms of a member's type, then of its body, stand
/// (`Placings`), told once by its work.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, luminus_rules::ContentOrder)]
pub struct MemberPlaced {
    pub member: Member,
}

/// What `MemberPlaced` holds, interned in the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum)]
pub struct PlacedIn(pub(crate) Handle<Placings>);

/// Told once.
impl Fact for MemberPlaced {
    type Holds = Single<PlacedIn>;
}

/// `refusal`, a refusal of what the block asks at its end, placed at the
/// node of the source its term was written for where it was placed at
/// none: those questions read a member as written through, which names
/// no node. Of the holes written as that term, the outermost, then
/// the first the walk wrote. Time: O(the holes the member's body read
/// through).
#[waits]
fn placed_where_written<'w, 'b>(
    question: ElaborateBlock,
    refusal: Refusal,
    world: &'w Elaborating<'b>,
) -> Refusal {
    let checker = &world.world;
    let Some(fault) = checker.fault_of(refusal) else {
        return refusal;
    };
    let (Some(member), Some(term)) = (fault.member, fault.written_term()) else {
        return refusal;
    };
    if fault.node().is_some() || fault.token().is_some() {
        return refusal;
    }
    let Single(PlacedIn(placed)) = final_value(owned(question, MemberPlaced { member })).await;
    let place = world
        .placings
        .get(placed)
        .iter()
        .filter(|(written, ..)| *written == term)
        .min_by_key(|(_, around, _)| *around)
        .map(|&(.., place)| place);
    match place {
        Some(place) => checker.placed_at_node(refusal, place),
        None => refusal,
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

/// The work of a member in the try of its block: its signature, then its
/// body where it has one, each fact told once its part is read. An action,
/// posted by the block's question: it makes holes. It runs in the block's
/// own work, so a refusal of it is a conflict the block's explanation goes
/// on past, and the member's error is a root of it (`faults.rs`). It is
/// about no node: what goes wrong in it stands at the node of the
/// innermost `Elaborate` it was met under, or where its rule placed it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, PlacedNowhere, ContentOrder)]
pub struct ElaborateMember {
    pub member: Member,
}

impl Action for ElaborateMember {}

#[waits]
pub(crate) fn elaborate_member<'w, 'b>(
    action: ElaborateMember,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let ElaborateMember { member } = action;
    let checker = &world.world;
    let laid = world.syntax.frame.members[member.index()];
    // Where nothing writes its type, the signature reads its body too, and
    // its type is that body's type.
    let signature = read_member((member, acting), Run::Signature, world).await?;
    checker
        .tell_member(
            MemberFact {
                member,
                part: DeclarationPart::Signature,
            },
            (signature.declared(), Source::Written),
        )
        .await;
    if let Some(attribute) = attributes::instance(world.syntax.statements[laid.statement as usize])
    {
        let written = (laid.statement, attribute);
        instance_stated(member, written, signature.declared().type_(), world).await?;
    }
    let mut placed = Array::of(signature.placed(), checker);
    let declaration = match (signature, laid.kind) {
        // Its body was read with its type, which it gave.
        (
            MemberRead::Inferred {
                type_: signature,
                body: written,
                ..
            },
            Laying::Definition,
        ) => {
            let run = Run::Defined { signature, written };
            read_member((member, acting), run, world).await?;
            Declaration::Definition {
                type_: signature,
                body: written,
            }
        }
        (
            MemberRead::Signature {
                hole, type_: term, ..
            },
            Laying::Definition,
        ) => {
            let run = Run::Body {
                type_: hole,
                signature: term,
            };
            let read = read_member((member, acting), run, world).await?;
            placed = placed.extended(read.placed(), checker);
            Declaration::Definition {
                type_: term,
                body: read.term(),
            }
        }
        (read, _) => read.declared(),
    };
    let placed: Placings = placed
        .read(checker)
        .iter()
        .flat_map(|placed| world.placings.get(*placed).iter().copied())
        .collect();
    let placed = world.placings.intern(placed);
    luminus_rules::tells::<MemberPlaced>()
        .tell(
            block_question(),
            MemberPlaced { member },
            Single(PlacedIn(placed)),
        )
        .await;
    checker
        .tell_member(
            MemberFact {
                member,
                part: DeclarationPart::Body,
            },
            (declaration, Source::Written),
        )
        .await;
    Ok(())
}

/// `term`, a term of the store that grows under `depth` binders, written
/// again there as a member's work freezes it: each hole it reaches at the
/// solution it is settled at (`settled`), the least by what it holds
/// of those its equations take as one, so the same in every order, once
/// nothing in the block's work can move; and the holes that mentions, each
/// once. A hole settled at no value is undecided: its head never comes,
/// and the engine refuses the block's work as stuck there, at the hole.
/// Each join point it reaches goes down by the order found from the calls
/// its function told, read whole (`join_orders`).
///
/// Time: O(the nodes that mention a hole, and the solutions read) to find
/// the holes and the join points; the search of each join point's order
/// (`termination.rs`); then the walk (`GrowingTerms::written_through`).
#[waits]
fn settled_through<'w, 'b>(
    (member, acting): (Member, Acting),
    (depth, term): (u32, Term),
    world: &'w Elaborating<'b>,
) -> Result<Term, Refusal> {
    let (written, _) = written_settled((member, acting), (depth, term), false, world).await?;
    Ok(written)
}

/// `settled_through` of a member's body, with where each term it wrote
/// in place of a hole stands in the source (`Placings`). Time: that of
/// `settled_through`, and the description of each hole read through.
#[waits]
fn settled_placed<'w, 'b>(
    (member, acting): (Member, Acting),
    term: Term,
    world: &'w Elaborating<'b>,
) -> Result<(Term, Handle<Placings>), Refusal> {
    let checker = &world.world;
    let (written, read) = written_settled((member, acting), (0, term), true, world).await?;
    let read = Array::of(read, checker);
    let mut placings = Array::new();
    for index in indices(0..read.len()) {
        let (hole, term, around) = read.read(checker)[index];
        let stands = crate::holes::entry(hole, world).await.stands;
        if let (_, Some(place)) = world.made_at(stands) {
            placings = placings.with((term, around, place), checker);
        }
    }
    let placings: Placings = placings.read(checker).into();
    Ok((written, world.placings.intern(placings)))
}

/// `settled_through`, with each hole read through, the term written in
/// its place and how many holes stand around it where `placing`.
#[waits]
fn written_settled<'w, 'b>(
    (member, acting): (Member, Acting),
    (depth, term): (u32, Term),
    placing: bool,
    world: &'w Elaborating<'b>,
) -> Result<(Term, Vec<(Hole, Term, u32)>), Refusal> {
    let checker = &world.world;
    let written = checker.growing();
    let mut told: Dictionary<Hole, Solved> = Dictionary::new();
    let mut pending = Array::of(written.unknowns(term), checker);
    let mut joins = Array::of(written.join_kinds(term), checker);
    let mut next = 0;
    while next < pending.len() {
        let cell = pending.read(checker)[next];
        next += 1;
        // A kind's site is a name, no hole: it stays, read where the block
        // is whole (`kinds_found`).
        if cell.named().is_some() {
            continue;
        }
        let hole = cell;
        if told.get(&cell, checker).is_some() {
            continue;
        }
        // A hole its maker decides is written as its rule bound it, the
        // same in every order, where its class may hold values other rules
        // told; one bound to another hole, as that hole.
        let mut at = hole;
        let solved = loop {
            let solved = match at.decided() {
                Some(decided) => luminus_rules::bound::<Solved>(decided).await,
                None => match known_by(acting, Until::EveryChoice, settled::<Solved>(acting, at))
                    .await
                {
                    Some(solved) => solved,
                    // Undecided: the class holds no value, so its head never
                    // comes, and the block's work is stuck here, at the hole.
                    None => {
                        let _: Solved = head(at).await;
                        return Err(checker.member_fault(member, Wrong::Malformed));
                    }
                },
            };
            match checker.solution(solved) {
                SolutionNode::Hole(next) if at.decided().is_some() => at = next,
                _ => break solved,
            }
        };
        told = told.insert(cell, solved, checker);
        if let Some(inner) = checker.solution_term(solved) {
            pending = pending.extended(written.unknowns(inner), checker);
            joins = joins.extended(written.join_kinds(inner), checker);
        }
    }
    let orders = join_orders((member, acting), joins, world).await?;
    let solution = |cell| {
        told.get(&cell, checker)
            .map(|solved| checker.solution(solved))
    };
    let mut read = Vec::new();
    let through = written
        .written_through(
            depth,
            term,
            &mut |cell| {
                told.get(&cell, checker)
                    .and_then(|solved| checker.solution_term(solved))
            },
            &mut |cell| match solution(cell) {
                Some(SolutionNode::Kind(kind)) => Some(luminus_terms::Kinded::Is(kind)),
                _ if cell.named().is_some() => Some(luminus_terms::Kinded::Waits(cell)),
                _ => None,
            },
            &mut |cell| {
                orders
                    .get(&cell, checker)
                    .map(|order| order.read(checker).to_vec())
            },
            &mut |cell, term, around| {
                if placing {
                    read.push((cell, term, around));
                }
            },
        )
        .map_err(|_| checker.member_fault(member, Wrong::Malformed))?;
    Ok((through, read))
}

/// The order each join point of `joins`, by the hole its function's kind
/// is, goes down by: found from what each call of it inside its function
/// passes (`termination.rs`), read whole once nothing in the block's work
/// can move (`JoinCallsTold`). One no list goes down by may go down by a
/// measure the checker infers, which the core does not: it is said apart,
/// at the join point's node. Time: the search of each.
#[waits]
fn join_orders<'w, 'b>(
    (member, acting): (Member, Acting),
    joins: Array<Hole>,
    world: &'w Elaborating<'b>,
) -> Result<Dictionary<Hole, Array<u32>>, Refusal> {
    let checker = &world.world;
    let mut orders: Dictionary<Hole, Array<u32>> = Dictionary::new();
    for index in indices(0..joins.len()) {
        let function = joins.read(checker)[index];
        if orders.get(&function, checker).is_some() {
            continue;
        }
        let told = luminus_checker::join_calls_told(acting, function, checker).await;
        let found = crate::termination::join_order(&checker.join_calls_items(told));
        let Some(order) = found.map(|order| Array::of(order, checker)) else {
            let place = match crate::holes::entry(function, world).await.stands {
                Stands::Kind {
                    statement, node, ..
                } => Some(crate::holes::place_of(statement, node)),
                _ => None,
            };
            let wrong = Wrong::Unwritten(INFERRED_MEASURE);
            return Err(match place {
                Some(place) => checker.node_fault(member, place, wrong),
                None => checker.member_fault(member, wrong),
            });
        };
        orders = orders.insert(function, order, checker);
    }
    Ok(orders)
}

/// What the run `run` of `member` read (`run_of`), in the block's own
/// work.
#[waits]
fn read_member<'w, 'b>(
    (member, acting): (Member, Acting),
    run: Run,
    world: &'w Elaborating<'b>,
) -> Result<MemberRead, Refusal> {
    let read = run_of((member, acting), run, world).await?;
    Ok(*world.members_read.get(read))
}

/// What a member's work read, every hole it made read through
/// (`run_of`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum MemberRead {
    /// A type written: the hole of its node, its term, what the
    /// statement declares besides, and where its terms stand.
    Signature {
        hole: Hole,
        type_: Term,
        declaring: Declaring,
        placed: Handle<Placings>,
    },
    /// A type found from the body: the type, and the body with where its
    /// terms stand.
    Inferred {
        type_: Term,
        body: Term,
        placed: Handle<Placings>,
    },
    /// A body, with where its terms stand.
    Body {
        body: Term,
        placed: Handle<Placings>,
    },
    /// A body written with its signature, read where the signature was.
    Defined(Term),
}

impl MemberRead {
    /// The term of the member's node: its type, or its body.
    fn term(self) -> Term {
        match self {
            MemberRead::Signature { type_, .. } | MemberRead::Inferred { type_, .. } => type_,
            MemberRead::Body { body, .. } | MemberRead::Defined(body) => body,
        }
    }

    /// Where the terms of the body it read stand, where it read one.
    fn placed(self) -> Option<Handle<Placings>> {
        match self {
            MemberRead::Signature { placed, .. }
            | MemberRead::Inferred { placed, .. }
            | MemberRead::Body { placed, .. } => Some(placed),
            MemberRead::Defined(_) => None,
        }
    }

    /// What a signature's work read declares, with no body.
    fn declared(self) -> Declaration {
        match self {
            MemberRead::Signature {
                type_, declaring, ..
            } => declaring.of(type_),
            MemberRead::Inferred { type_, .. }
            | MemberRead::Body { body: type_, .. }
            | MemberRead::Defined(type_) => Declaration::Declared { type_ },
        }
    }
}

/// What a member's work runs.
#[derive(Clone, Copy, Debug)]
enum Run {
    /// Its signature; where nothing writes its type, its body read with
    /// its type found from it.
    Signature,
    /// Its body, of the type hole `type_`, against its signature as told.
    Body { type_: Hole, signature: Term },
    /// Its definition, of the body its signature's work read,
    /// `written`, against its signature as told.
    Defined { signature: Term, written: Term },
}

/// What a member's statement declares besides its type, read from the
/// syntax in its signature's work, where what does not fit is its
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
    let library = world.syntax.names.header.library;
    let read =
        |written, target| attributes::read(statement, written, (target, library)).map_err(fault);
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
/// reader reads them. Its terms are read through once the block's work
/// can move no more (`settled_through`), so a hole nothing decides leaves
/// the work stuck there, which the engine refuses at the hole.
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
            let (type_, placed) = settled_placed((member, acting), mention(hole), world).await?;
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
                placed,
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
                (),
            )
            .await;
            let declaration = Declaration::Declared {
                type_: mention(type_),
            };
            ask(checker.declare_question(member, (declaration, Source::Written))).await?;
            let type_ = settled_through((member, acting), (0, mention(type_)), world).await?;
            let (body, placed) = settled_placed((member, acting), mention(body), world).await?;
            Ok(world.members_read.intern(MemberRead::Inferred {
                type_,
                body,
                placed,
            }))
        }
        (Run::Defined { signature, written }, _) => {
            let definition = Declaration::Definition {
                type_: signature,
                body: written,
            };
            ask(checker.define_question(member, (definition, Source::Written))).await?;
            Ok(world.members_read.intern(MemberRead::Defined(written)))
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
            let (body, placed) = settled_placed((member, acting), mention(hole), world).await?;
            Ok(world.members_read.intern(MemberRead::Body { body, placed }))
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
    require(world.world.same_at(asked, (held, declared)), ()).await;
    Ok(())
}

/// The type hole of `hole`, a hole `member`'s work made with one.
#[waits]
fn type_of<'w, 'b>(
    member: Member,
    hole: Hole,
    world: &'w Elaborating<'b>,
) -> Result<Hole, Refusal> {
    crate::holes::entry(hole, world)
        .await
        .type_
        .ok_or_else(|| world.world.member_fault(member, Wrong::Malformed))
}
