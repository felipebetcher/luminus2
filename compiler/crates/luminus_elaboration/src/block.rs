//! A block (`scratchpad/kernel-on-machine/design.md`, What a definition
//! asks): the elaborator's block question, `ElaborateBlock`, whose rule is
//! the block's try.
//!
//! - In the order of the text, each member's signature in an attempt of
//!   its own, then, once every signature has ended, each body in another:
//!   a member's fault does not hide the faults of the members after it.
//!   The signature's attempt makes the hole of the member's type and asks
//!   `Declare` of it; the body's makes the hole of its body, of that type,
//!   and asks `Define`. Each hole stands for the member's statement. A
//!   hole is made inside the attempt that decides it: an attempt that
//!   tells a hole made outside it waits for the store around to bind it,
//!   and never settles.
//! - Once every member has run, the declaration of each is written as it
//!   stood (`World::declare`).
//! - A member whose attempt fails is run again with its steps taken in
//!   the order of the source (`attempt_in(Order::Source, ..)`): the
//!   verdict is the same in every order, and the fault that run meets is
//!   the member's (`language/errors.md`, What a run reports). A member
//!   that fails keeps its declared type, and nothing reads its body.
//! - Then what the block asks of the members that stood (`BlockEnds`),
//!   and its levels, read whole.
//!
//! The answer says, for each member, that it stands or its refusal.
//!
//! Time: two holes and two attempts for each member, and twice the steps
//! of a member that fails.

use luminus_checker::{BlockEnds, ElaborateBlock, Elaborated, Source, Wrong, levels_settled};
use luminus_rules::{Array, Cell, Order, Refusal, ask, attempt, attempt_in, indices, rule};
use luminus_terms::{Declaration, Member};

use crate::Elaborating;
use crate::holes::{Stands, TypeOfHole, made};

/// The question of the block in work, its try taking its steps in `order`.
pub fn block_question(order: Order) -> ElaborateBlock {
    ElaborateBlock(order)
}

#[rule]
pub(crate) fn elaborate_block<'w, 'b>(
    _: ElaborateBlock,
    world: &'w Elaborating<'b>,
) -> Result<Elaborated, Refusal> {
    let checker = &world.world;
    let count = world.syntax.members.len();
    // Each member's signature, then each body of a member whose signature
    // stood: the type hole of each, or its refusal; then the body hole.
    let mut declared: Array<Result<Cell, Refusal>> = Array::new();
    for index in indices(0..count) {
        let member = Member::of_index(index);
        declared = declared.with(stands(member, None, world).await?, checker);
    }
    let mut defined: Array<Result<Cell, Refusal>> = Array::new();
    for index in indices(0..count) {
        let member = Member::of_index(index);
        let body = match declared.read(checker)[index] {
            Ok(type_) => stands(member, Some(type_), world).await?,
            Err(refused) => Err(refused),
        };
        defined = defined.with(body, checker);
    }
    // The declaration of each member as it stood: a member whose body
    // failed keeps its declared type, and nothing reads its body.
    let (ends, said) = {
        let written = checker.growing();
        let mention = |hole| {
            written
                .unknown(0, hole, &[])
                .expect("a hole of no variable")
        };
        let mut said = Vec::with_capacity(count);
        let mut stood = Vec::new();
        for index in 0..count {
            let member = Member::of_index(index);
            let declaration = match (declared.read(checker)[index], defined.read(checker)[index]) {
                (Ok(type_), Ok(body)) => {
                    stood.push(member);
                    Some(Declaration::Definition {
                        type_: mention(type_),
                        body: mention(body),
                    })
                }
                (Ok(type_), Err(_)) => Some(Declaration::Declared {
                    type_: mention(type_),
                }),
                (Err(_), _) => None,
            };
            if let Some(declaration) = declaration {
                checker.declare(member, declaration, Source::Written);
            }
            said.push(defined.read(checker)[index].err());
        }
        let ends: BlockEnds = checker.block_ends(&stood);
        (ends, checker.elaborations_said(&said))
    };
    ask(ends).await?;
    let levels = levels_settled(checker).await?;
    Ok(checker.elaborated(said, levels))
}

/// Whether `member`'s signature stands, or its body where its type hole
/// is given, asked in an attempt of its own that makes the member's hole:
/// the hole, or its refusal as a run in the order of the source meets it.
#[rule]
fn stands<'w, 'b>(
    member: Member,
    type_: Option<Cell>,
    world: &'w Elaborating<'b>,
) -> Result<Result<Cell, Refusal>, Refusal> {
    if let Ok(hole) = attempt(run_of(member, type_, world)).await {
        return Ok(Ok(hole));
    }
    Ok(attempt_in(Order::Source, run_of(member, type_, world)).await)
}

/// The steps of a member's signature, or of its body where its type hole
/// is given: its hole made, standing for its statement, and the checker's
/// question asked of the declaration it writes.
#[rule]
fn run_of<'w, 'b>(
    member: Member,
    type_: Option<Cell>,
    world: &'w Elaborating<'b>,
) -> Result<Cell, Refusal> {
    let checker = &world.world;
    let index = member.index();
    let statement = world.syntax.members[index];
    let node = world.syntax.statements[statement as usize].root();
    let stands = Stands::Node { statement, node };
    let Some(scope) = checker.member_scope(member, type_.is_some()) else {
        return Err(checker.member_fault(member, Wrong::Malformed));
    };
    let written = checker.growing();
    match type_ {
        None => {
            let hole = made(stands, (scope, TypeOfHole::None), world).await?;
            let type_ = written
                .unknown(0, hole, &[])
                .expect("a hole of no variable");
            let declaring = (Declaration::Declared { type_ }, Source::Written);
            ask(checker.declare_question(member, declaring)).await?;
            Ok(hole)
        }
        Some(type_) => {
            let hole = made(stands, (scope, TypeOfHole::Given(type_)), world).await?;
            let declaration = Declaration::Definition {
                type_: written
                    .unknown(0, type_, &[])
                    .expect("a hole of no variable"),
                body: written
                    .unknown(0, hole, &[])
                    .expect("a hole of no variable"),
            };
            ask(checker.define_question(member, (declaration, Source::Written))).await?;
            Ok(hole)
        }
    }
}
