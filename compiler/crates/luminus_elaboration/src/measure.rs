//! The measure of the core against the elaborator of today
//! (`scratchpad/kernel-on-machine/design.md`, The measure): the core
//! elaborates the statements of a block with the same names and imported
//! blocks, freezes what it told, and the checker admits that block as it
//! admits any; where both stand, the two frozen terms are compared and the
//! first node where they part is named. The language decides which is
//! right; the measure only finds the place.
//!
//! The core runs in the engine's order and again in each order drawn
//! from a seed: the engine's order changes no verdict by its theorems, so
//! the verdict, the fault and its place, and the terms frozen must be the
//! same in every order. A run is bounded in steps, and one that reaches
//! the bound is said stopped, never taken as an answer. A run that panics
//! is said so for its block and its order, and the other runs go on.
//!
//! Time: for each order, the run of the core, the check of the block it
//! froze, and one walk of each pair of terms compared.

use std::ops::Range;
use std::sync::Arc;

use luminus_checker::{World, Wrong};
use luminus_elaborator::{Export, Gives, Names, Program, Stands};
use luminus_machine::{Ending, Machine};
use luminus_rules::{Order, Refusal, Value as _, asked};
use luminus_syntax::Statement;
use luminus_terms::{
    Block, Declaration, Form, Member, Read, Target, Term, TermBuilder, WrittenSites,
};

use crate::frame::{Frame, Laying, Stated};
use crate::{Elaborating, Syntax, block_question, language};

/// What the core says of a definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreSaid {
    Stands,
    /// Refused, with what was wrong and the bytes of its node where it is
    /// placed at one.
    Refused {
        wrong: String,
        bytes: Option<Range<u32>>,
    },
    /// A form no rule reads yet, by its name.
    Apart(&'static str),
    /// The run reached its bound of steps with work left.
    Bounded,
    /// The core panicked, with what the panic said.
    Panicked(String),
    /// The run ended for a reason of its own.
    Stopped(String),
}

/// The bound of steps of one run of the core over a block. A run that
/// ends takes at most about 100,000 steps on the suite, in an order drawn
/// one step at a time; a run that reaches the bound is said bounded and
/// answers nothing.
pub const STEPS: u64 = 1 << 17;

/// What the measure says of one statement of a block.
#[derive(Clone, Debug)]
pub struct Measured {
    /// The statement, by its index among the statements of the file.
    pub statement: u32,
    /// The seed of the order the core ran in; none for the engine's.
    pub seed: Option<u64>,
    /// The steps the core's run took.
    pub steps: u64,
    pub core: CoreSaid,
    /// Whether the checker admits the block the core froze; none where
    /// the core froze none.
    pub admitted: Option<Result<(), String>>,
    /// Where today's block and the core's both stand: none where the
    /// terms are the same, or the first node where they part.
    pub parts: Option<Option<String>>,
    /// In an order drawn, where it and the engine's order both froze a
    /// block: none where the terms are the same, or the first node where
    /// they part.
    pub against_engine: Option<Option<String>>,
    /// A digest of the terms the core froze for the statement's members,
    /// read as `parted` reads them (the order census); none where it
    /// froze none.
    pub frozen: Option<u64>,
}

/// The measure of the block of the statements `block` among `statements`,
/// against today's frozen block, `today`, where it has one, and the names
/// today's block gives the file: a line for each statement in the
/// engine's order, then one for each in each order drawn from each of
/// `seeds`.
pub fn measure(
    statements: &[Statement<'_>],
    block: &[u32],
    (names, program): (&Names, &Program),
    (today, exports): (Option<&Arc<Block>>, &[Export]),
    seeds: &[u64],
) -> Vec<Measured> {
    // The list each definition goes down by is found by a search the core
    // does not run yet: it is today's.
    let today_frame =
        today.map(|_| Frame::of(statements, block, &|_| Default::default(), (names, program)));
    let order = |statement: u32| -> Stated {
        let (Some(today), Some(frame)) = (today, &today_frame) else {
            return Default::default();
        };
        if frame.members.len() != today.members().count() {
            return Default::default();
        }
        frame
            .members
            .iter()
            .position(|laid| laid.statement == statement && laid.kind == Laying::Definition)
            .and_then(|index| today.termination(Member::of_index(index)))
            .map(|termination| Stated {
                order: termination.order.to_vec(),
                holds: termination.holds.clone(),
                from: Some(Arc::clone(today)),
            })
            .unwrap_or_default()
    };
    // So is the list of each join point that calls itself.
    let joins = |statement: u32| -> Vec<Box<[u32]>> {
        let (Some(today), Some(frame)) = (today, &today_frame) else {
            return Vec::new();
        };
        if frame.members.len() != today.members().count() {
            return Vec::new();
        }
        frame
            .members
            .iter()
            .position(|laid| laid.statement == statement && laid.kind == Laying::Definition)
            .and_then(|index| today.declaration(Member::of_index(index)))
            .map(|declaration| match declaration {
                Declaration::Definition { body, .. } => join_lists(today, body),
                _ => Vec::new(),
            })
            .unwrap_or_default()
    };
    let frame = Frame::of(statements, block, &order, (names, program)).with_joins(block, &joins);
    let syntax = Syntax {
        statements,
        frame: &frame,
        names,
        program,
    };
    let in_order = |seed| {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            conducted(syntax, block, (today, exports), &order, seed)
        }))
        .unwrap_or_else(|panic| {
            let said = panic
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| panic.downcast_ref::<&str>().map(|said| (*said).to_owned()))
                .unwrap_or_default();
            let lines = block
                .iter()
                .map(|&statement| Measured {
                    statement,
                    seed,
                    steps: 0,
                    core: CoreSaid::Panicked(said.clone()),
                    admitted: None,
                    parts: None,
                    against_engine: None,
                    frozen: None,
                })
                .collect();
            (lines, None)
        })
    };
    let named = named_in(names, program);
    let (mut lines, engine) = in_order(None);
    for &seed in seeds {
        let (mut drawn, frozen) = in_order(Some(seed));
        for line in &mut drawn {
            line.against_engine = match (&engine, &frozen) {
                (Some(engine), Some(frozen)) => Some(
                    frame
                        .members
                        .iter()
                        .enumerate()
                        .filter(|(_, laid)| laid.written_by(line.statement))
                        .find_map(|(index, _)| {
                            parted(engine, frozen, Member::of_index(index), &named)
                        }),
                ),
                _ => None,
            };
        }
        lines.append(&mut drawn);
    }
    lines
}

/// One run of the core over the block, in the order drawn from `seed` or
/// the engine's: a line for each statement, and the block it froze.
fn conducted(
    syntax: Syntax<'_>,
    block: &[u32],
    (today, exports): (Option<&Arc<Block>>, &[Export]),
    order: &dyn Fn(u32) -> Stated,
    seed: Option<u64>,
) -> (Vec<Measured>, Option<Block>) {
    let frame = syntax.frame;
    // A block of statements that make no member freezes no block, and its
    // lines are what each binds.
    if frame.members.is_empty() {
        let lines = block
            .iter()
            .map(|&statement| Measured {
                statement,
                seed,
                steps: 0,
                core: CoreSaid::Stands,
                admitted: None,
                parts: None,
                against_engine: None,
                frozen: None,
            })
            .map(|line| bound_line(line, syntax, exports))
            .collect();
        return (lines, None);
    }
    // What the block reads in a role, from its names; its mentions written
    // at the root of its first statement.
    let first = block.first().copied().unwrap_or(0);
    let statings = crate::stated::StatedRoles {
        names: syntax.names,
        program: syntax.program,
        place: luminus_terms::SourcePlace {
            statement: first,
            node: syntax.statements[first as usize].root().word(),
        },
    };
    let world = Elaborating::new(
        World::in_work_stating(&frame.block, Order::Any, &statings),
        syntax,
    );
    let question = block_question(Order::Any);
    let mut machine = Machine::conduct(language(), &world, &[asked(question)]);
    if let Some(seed) = seed {
        machine.draw_order(seed);
    }
    let phase = match seed {
        None => "core, the engine's order",
        Some(_) => "core, an order drawn",
    };
    let ending = luminus_structures::census::in_phase(phase, || {
        luminus_checker::census_store(world.world(), || machine.run(STEPS))
    });
    let line = |statement, core| Measured {
        statement,
        seed,
        steps: machine.steps_taken(),
        core,
        admitted: None,
        parts: None,
        against_engine: None,
        frozen: None,
    };
    let stopped = |core: CoreSaid| {
        let lines = block
            .iter()
            .map(|&statement| line(statement, core.clone()))
            .collect();
        (lines, None)
    };
    match ending {
        Ending::Faulted => return stopped(CoreSaid::Stopped(format!("{:?}", machine.fault()))),
        Ending::Stopped => return stopped(CoreSaid::Bounded),
        Ending::Done => {}
    }
    let elaborated = match machine.verdict(asked(question)) {
        Some(Ok(answer)) => luminus_checker::Elaborated::of(answer),
        Some(Err(refusal)) => {
            return stopped(CoreSaid::Stopped(said_of(refusal, &world).describe()));
        }
        None => return stopped(CoreSaid::Stopped("no verdict".to_owned())),
    };
    let said = world.world().members_said(elaborated).to_vec();
    let named = named_in(syntax.names, syntax.program);
    let kinds = kinds_found(&machine);
    let frozen = luminus_structures::census::in_phase(phase, || {
        luminus_structures::census::in_rule("the measure's freeze", || {
            luminus_checker::census_store(world.world(), || {
                freeze(
                    &world,
                    (frame, &bodies(&machine, &world), &kinds, elaborated),
                    order,
                )
            })
        })
    });
    let admitted = frozen.as_ref().map(|frozen| {
        luminus_structures::census::in_phase("admit", || {
            match luminus_checker::admit_described(frozen) {
                (luminus_checker::Verdict::Admitted, _) => Ok(()),
                (_, described) => Err(described),
            }
        })
    });
    let lines = block
        .iter()
        .map(|&statement| {
            let members: Vec<Member> = frame
                .members
                .iter()
                .enumerate()
                .filter(|(_, laid)| laid.written_by(statement))
                .map(|(index, _)| Member::of_index(index))
                .collect();
            // A member written by a forward declaration and a definition
            // is refused on the line of the statement its fault is placed
            // in, as today says it there, and of its definition where it
            // is placed at none.
            let placed_elsewhere = |member: Member, refused: Refusal| {
                let fault = world.world().fault_of(refused);
                let laid = frame.members[member.index()];
                let placed = fault.and_then(|fault| {
                    (fault.node().map(|place| place.statement))
                        .or_else(|| fault.token().map(|place| place.statement))
                });
                laid.declared.is_some() && placed.unwrap_or(laid.statement) != statement
            };
            let core = members
                .iter()
                .find_map(|member| {
                    said[member.index()]
                        .filter(|&refused| !placed_elsewhere(*member, refused))
                        .map(|refused| said_of(refused, &world))
                })
                .unwrap_or(CoreSaid::Stands);
            let parts = match (&core, today, &frozen) {
                (CoreSaid::Stands, Some(today), Some(frozen))
                    if today.members().count() == frame.members.len() =>
                {
                    Some(
                        members
                            .iter()
                            .find_map(|member| parted(today, frozen, *member, &named)),
                    )
                }
                (CoreSaid::Stands, Some(_), Some(_)) => Some(Some("the members".to_owned())),
                _ => None,
            };
            let digest = frozen.as_ref().map(|frozen| {
                members
                    .iter()
                    .fold(0xcbf2_9ce4_8422_2325u64, |digest, member| {
                        terms_digest(frozen, *member, &named, digest)
                    })
            });
            let measured = Measured {
                admitted: admitted.clone(),
                parts,
                frozen: digest,
                ..line(statement, core)
            };
            bound_line(measured, syntax, exports)
        })
        .collect();
    (lines, frozen)
}

/// The line of a statement that makes no member: its fault, or that it
/// stands, and whether it binds the names today's block gives
/// (`exports`). Any other line as it is.
fn bound_line(line: Measured, syntax: Syntax<'_>, exports: &[Export]) -> Measured {
    let Some(bound) = syntax.frame.bound(line.statement) else {
        return line;
    };
    let statement = syntax.statements[line.statement as usize];
    let (core, parts) = match bound.fault {
        Some(misnamed) => (
            CoreSaid::Refused {
                wrong: wrong_name(misnamed.wrong),
                bytes: Some(match misnamed.at {
                    crate::Spot::Token(token) => statement.token_bytes(token),
                    crate::Spot::Node(node) => statement.node_bytes(node),
                }),
            },
            None,
        ),
        None => {
            let today: Vec<&Export> = exports
                .iter()
                .filter(|export| export.statement == line.statement)
                .collect();
            let same = today.len() == bound.exports.len()
                && today
                    .iter()
                    .zip(&bound.exports)
                    .all(|(today, core)| same_export(today, core));
            let parts = match same {
                true => None,
                false => Some("the names it binds".to_owned()),
            };
            (CoreSaid::Stands, Some(parts))
        }
    };
    Measured {
        core,
        parts,
        ..line
    }
}

/// Whether two names a statement gives are the same: one name, as
/// `public`, standing for the same member, module or failure.
fn same_export(left: &Export, right: &Export) -> bool {
    let same_stands = match (&left.gives, &right.gives) {
        (Gives::Alias(left), Gives::Alias(right)) => match (left, right) {
            (Stands::Member(a, m), Stands::Member(b, n)) => Arc::ptr_eq(a, b) && m == n,
            (Stands::Module(a), Stands::Module(b)) => Arc::ptr_eq(a, b),
            (Stands::Failed(a), Stands::Failed(b)) => a == b,
            _ => false,
        },
        _ => false,
    };
    left.name == right.name && left.public == right.public && same_stands
}

impl CoreSaid {
    fn describe(&self) -> String {
        format!("{self:?}")
    }
}

/// What each member's body fact holds once the run has ended: its
/// declaration, where the try told one.
pub(crate) fn bodies<'w, R: luminus_rules::Rules<'w, Elaborating<'w>>>(
    machine: &Machine<'w, Elaborating<'w>, R>,
    world: &'w Elaborating<'w>,
) -> Vec<Option<Declaration>> {
    let checker = world.world();
    let mut bodies = vec![None; world.syntax().frame.members.len()];
    for (fact, value) in machine.root_facts() {
        let luminus_machine::Fact::Owned { kind, form, .. } = fact else {
            continue;
        };
        if kind != std::any::TypeId::of::<luminus_checker::MemberFact>() {
            continue;
        }
        if let luminus_checker::MemberFact::Body(member) = luminus_checker::MemberFact::of(form) {
            bodies[member.index()] = checker.told_declaration(value);
        }
    }
    bodies
}

/// The kinds the block's end found at its sites (`block::KindFound`), by the
/// place of each function type.
type KindsFound = luminus_structures::Map<(u32, u32), luminus_terms::Kind>;

/// The kinds the block's end found, read from the facts in Root.
fn kinds_found<'w, R: luminus_rules::Rules<'w, Elaborating<'w>>>(
    machine: &Machine<'w, Elaborating<'w>, R>,
) -> KindsFound {
    machine
        .root_facts()
        .into_iter()
        .filter_map(|(fact, value)| match fact {
            luminus_machine::Fact::Owned { kind, form, .. }
                if kind == std::any::TypeId::of::<crate::block::KindFound>() =>
            {
                let found = crate::block::KindFound::of(form);
                let kind = <luminus_checker::FoundKind as luminus_rules::Value>::of(value).0;
                Some(((found.statement, found.node), kind))
            }
            _ => None,
        })
        .collect()
}

/// What a refusal of a member says: its fault, which the member's attempt
/// in the order of the source is refused with, read off its work
/// (`faults.rs`), at the node or token it was placed at; a field that is
/// not positive, at the field. A refusal with no fault is the engine's.
fn said_of(refusal: Refusal, world: &Elaborating<'_>) -> CoreSaid {
    let Some(fault) = world.world().fault_of(refusal) else {
        return CoreSaid::Stopped(format!("{refusal:?}"));
    };
    if let Wrong::Unwritten(form) = fault.wrong {
        return CoreSaid::Apart(form);
    }
    let at_field = || match (fault.wrong, fault.member) {
        (Wrong::NotPositive { field }, Some(member)) => field_node(world, member, field),
        _ => None,
    };
    let at_token = || {
        let place = fault.token()?;
        let statement = world.syntax().statements[place.statement as usize];
        Some(statement.token_bytes(luminus_syntax::Token::from_word(place.token)?))
    };
    let bytes = at_token().or_else(|| {
        fault.node().or_else(at_field).and_then(|place| {
            let statement = world.syntax().statements[place.statement as usize];
            Some(statement.node_bytes(luminus_syntax::Node::from_word(place.node)?))
        })
    });
    CoreSaid::Refused {
        wrong: wrong_name(fault.wrong),
        bytes,
    }
}

/// The node of the field at `field` among the fields of the constructor
/// `member`, or of its result where none is given.
fn field_node(
    world: &Elaborating<'_>,
    member: Member,
    field: Option<u32>,
) -> Option<luminus_terms::SourcePlace> {
    let laid = world.syntax().frame.members.get(member.index())?;
    let Laying::Constructor { node, .. } = laid.kind else {
        return None;
    };
    let statement = world.syntax().statements[laid.statement as usize];
    let declared = statement.constructor(node);
    let at = match field {
        Some(field) => declared.fields.into_iter().flatten().nth(field as usize)?,
        None => declared.result.unwrap_or(node),
    };
    Some(crate::holes::place_of(laid.statement, at))
}

/// The name of what was wrong, with no value it holds.
fn wrong_name(wrong: Wrong) -> String {
    let written = format!("{wrong:?}");
    let end = written
        .find(|c: char| !c.is_alphanumeric())
        .unwrap_or(written.len());
    match wrong {
        Wrong::RestsOn(member) => format!("RestsOn({})", member.index()),
        _ => written[..end].to_owned(),
    }
}

/// The block the core froze: each member's declaration as its fact holds
/// it, `bodies`, written into a builder laid as the frame is, with the
/// table of its levels the block's end settled and the actions its try
/// stated; none where a member has none, or the levels did not settle.
fn freeze(
    world: &Elaborating<'_>,
    (frame, bodies, kinds, elaborated): (
        &Frame,
        &[Option<Declaration>],
        &KindsFound,
        luminus_checker::Elaborated,
    ),
    order: &dyn Fn(u32) -> Stated,
) -> Option<Block> {
    let growing = world.world().growing();
    let mut builder = TermBuilder::new();
    for _ in &frame.members {
        builder.reserve();
    }
    let declarations: Vec<Declaration> = bodies.iter().copied().collect::<Option<_>>()?;
    // The sites of the store, numbered as freezing first meets each.
    let mut sites = WrittenSites::default();
    // A kind nobody wrote, a site of the block, is written as the block's
    // end found it (`KindFound`).
    let kind_of = |site: luminus_rules::Cell| {
        let (_, _, place) = world.world.kind_sites.get(&site)?;
        kinds
            .get(&(place.statement, place.node))
            .map(|kind| luminus_terms::Kinded::Is(*kind))
    };
    let write = |into: (&mut TermBuilder, &mut WrittenSites), term: Term| {
        growing
            .write_into(into, term, &mut |_| None, &mut |site| kind_of(site))
            .ok()
    };
    for (index, declaration) in declarations.iter().enumerate() {
        let member = Member::of_index(index);
        match *declaration {
            Declaration::Former {
                type_,
                parameters,
                tag,
            } => {
                let type_ = write((&mut builder, &mut sites), type_)?;
                builder.former(member, type_, parameters, tag);
            }
            Declaration::Constructor { type_, former, .. } => {
                let type_ = write((&mut builder, &mut sites), type_)?;
                builder.constructor(member, former, type_);
            }
            Declaration::External {
                type_,
                mark,
                variadic,
                polarities,
                depth,
            } => {
                let type_ = write((&mut builder, &mut sites), type_)?;
                builder.external_held(member, type_, mark, variadic, polarities, depth);
            }
            _ => {}
        }
    }
    // Each member the block read in a role its names said, as the block
    // in work read it.
    for mention in world.world().stated_mentions() {
        let mention = write((&mut builder, &mut sites), mention)?;
        builder.state_rule(mention);
    }
    let definitions: Vec<(Member, Term, Term, u32)> = declarations
        .iter()
        .enumerate()
        .filter_map(|(index, declaration)| match *declaration {
            Declaration::Definition { type_, body } => Some((
                Member::of_index(index),
                type_,
                body,
                frame.members[index].statement,
            )),
            _ => None,
        })
        .collect();
    let stated: Vec<Stated> = definitions.iter().map(|d| order(d.3)).collect();
    let holds: Vec<Box<[luminus_terms::Holds]>> = stated
        .iter()
        .map(|stated| stated.holds_in(&mut builder))
        .collect();
    let ending = |at: usize| (definitions[at].0, &stated[at].order[..], holds[at].clone());
    match definitions.len() {
        0 => {}
        1 => {
            let (member, type_, body, _) = definitions[0];
            let (type_, body) = (
                write((&mut builder, &mut sites), type_)?,
                write((&mut builder, &mut sites), body)?,
            );
            builder.define(member, type_, body);
            builder.close_cycle(&[ending(0)]);
        }
        _ => {
            for &(member, type_, _, _) in &definitions {
                let type_ = write((&mut builder, &mut sites), type_)?;
                builder.declare_ahead(member, type_);
            }
            for &(member, type_, body, _) in &definitions {
                let (type_, body) = (
                    write((&mut builder, &mut sites), type_)?,
                    write((&mut builder, &mut sites), body)?,
                );
                builder.define(member, type_, body);
            }
            let cycle: Vec<_> = (0..definitions.len()).map(ending).collect();
            builder.close_cycle(&cycle);
        }
    }
    // Which members are actions, as the block's try stated them.
    let actions = world.world().elaborated_actions(elaborated);
    for (index, &acts) in actions.iter().enumerate() {
        if acts.is_action() {
            builder.set_acts(Member::of_index(index), acts);
        }
    }
    let (mut block, frozen) = builder.freeze_with_sites().ok()?;
    // The ranks of the levels the block's end settled, the choice the
    // block is handed in with, each site of the store as freezing wrote
    // it, through the builder's; the rest of the table its check derives.
    let written = |site: luminus_terms::Site| frozen.get(sites.site(site)?.index()).copied()?;
    let levels = world.world().elaborated_levels(elaborated)?;
    levels.ranks().state_written(&mut block, &written);
    Some(block)
}

/// The first node where the declarations of `member` in two blocks laid
/// alike part, where they do: today's block and the core's, or the core's
/// in two orders.
fn parted(left: &Block, right: &Block, member: Member, named: Named<'_>) -> Option<String> {
    let (Some(left_declared), Some(right_declared)) =
        (left.declaration(member), right.declaration(member))
    else {
        return Some(format!(
            "member {}: a declaration on one side",
            member.index()
        ));
    };
    let pairs: Vec<(&str, Term, Term)> = match (left_declared, right_declared) {
        (
            Declaration::Definition { type_: a, body: b },
            Declaration::Definition { type_: c, body: d },
        ) => vec![("type", a, c), ("body", b, d)],
        (Declaration::Former { type_: a, .. }, Declaration::Former { type_: c, .. })
        | (Declaration::Constructor { type_: a, .. }, Declaration::Constructor { type_: c, .. }) => {
            vec![("type", a, c)]
        }
        (
            Declaration::External {
                type_: a,
                mark,
                variadic,
                polarities,
                depth,
            },
            Declaration::External {
                type_: c,
                mark: other_mark,
                variadic: other_variadic,
                polarities: other_polarities,
                depth: other_depth,
            },
        ) => {
            if (mark, variadic, polarities, depth)
                != (other_mark, other_variadic, other_polarities, other_depth)
            {
                return Some(format!(
                    "member {}: what the declaration states",
                    member.index()
                ));
            }
            vec![("type", a, c)]
        }
        _ => {
            return Some(format!(
                "member {}: the kind of its declaration",
                member.index()
            ));
        }
    };
    pairs.into_iter().find_map(|(what, a, b)| {
        compared(
            (left, right),
            (a, b),
            &format!("member {}: {what}", member.index()),
            named,
        )
    })
}

/// A digest of the declaration of `member` in `block`, folded into
/// `digest`: each node's head as `head` writes it, an imported member as
/// `named` writes it, in the order of a walk from the root (FNV-1a). What
/// two runs in two processes froze is compared by it.
fn terms_digest(block: &Block, member: Member, named: Named<'_>, digest: u64) -> u64 {
    let mut digest = digest;
    let mut absorb = |text: &str| {
        for byte in text.bytes().chain([0]) {
            digest = (digest ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3);
        }
    };
    let Some(declared) = block.declaration(member) else {
        absorb("no declaration");
        return digest;
    };
    let roots: Vec<Term> = match declared {
        Declaration::Definition { type_, body } => {
            absorb("definition");
            vec![type_, body]
        }
        Declaration::Former { type_, .. } => {
            absorb("former");
            vec![type_]
        }
        Declaration::Constructor { type_, .. } => {
            absorb("constructor");
            vec![type_]
        }
        Declaration::External {
            type_,
            mark,
            variadic,
            polarities,
            depth,
        } => {
            absorb(&format!(
                "external {mark:?} {variadic:?} {polarities:?} {depth:?}"
            ));
            vec![type_]
        }
        #[allow(unreachable_patterns)]
        _ => {
            absorb("another declaration");
            Vec::new()
        }
    };
    let mut pending: Vec<Term> = roots.into_iter().rev().collect();
    while let Some(term) = pending.pop() {
        let (written, parts) = head(block, term, named);
        absorb(&written);
        pending.extend(parts.into_iter().rev());
    }
    digest
}

/// What names a member of an imported block in what the measure writes:
/// as the file writes it, or by its module, so two runs write it alike.
type Named<'a> = &'a dyn Fn(&Arc<Block>, Member) -> String;

/// An imported member named as the file of `names` writes it, or by its
/// module and its own name there, or its module and its index: never by
/// an address, which changes from run to run.
fn named_in<'a>(
    names: &'a Names,
    program: &'a Program,
) -> impl Fn(&Arc<Block>, Member) -> String + 'a {
    move |block, member| {
        program
            .member_written(names, block, member)
            .unwrap_or_else(|| {
                let module = program
                    .home(Arc::as_ptr(block) as usize)
                    .map_or("this file", |module| module.name());
                format!("{module}/{}", member.index())
            })
    }
}

/// An imported member by the address of its block, which tells every
/// two blocks apart: what heads are compared by.
fn by_address(block: &Arc<Block>, member: Member) -> String {
    format!("{:p}/{}", Arc::as_ptr(block), member.index())
}

/// The first node where `left` of the first block and `right` of the
/// second part, named by the path to it and the two heads there, where
/// they do; an imported member is told apart by its block's address and
/// written as `named` writes it. Sites and names are no part of the
/// comparison. A loop over a stack of the pairs still to compare, each
/// with its path, so a deep term nests nothing.
fn compared(
    (first, second): (&Block, &Block),
    (left, right): (Term, Term),
    path: &str,
    named: Named<'_>,
) -> Option<String> {
    let mut pending = vec![(left, right, path.to_owned())];
    while let Some((left, right, path)) = pending.pop() {
        let (left_head, left_parts) = head(first, left, &by_address);
        let (right_head, right_parts) = head(second, right, &by_address);
        if left_head != right_head || left_parts.len() != right_parts.len() {
            let (left_head, _) = head(first, left, named);
            let (right_head, _) = head(second, right, named);
            return Some(format!("{path}: {left_head} against {right_head}"));
        }
        // The first part is compared first: pushed last.
        for (index, (left, right)) in left_parts.into_iter().zip(right_parts).enumerate().rev() {
            pending.push((left, right, format!("{path}.{left_head}[{index}]")));
        }
    }
    None
}

/// What a node is, with no part, and its parts in order; an imported
/// member as `named` writes it.
fn head(block: &Block, term: Term, named: Named<'_>) -> (String, Vec<Term>) {
    let target = |target: Target| match target {
        Target::Own(member) => format!("own {}", member.index()),
        Target::Imported(import) => {
            let (imported, member) = block.imported(import);
            named(imported, member)
        }
    };
    match block.form(term) {
        Form::Variable(index) => (format!("Variable({index})"), Vec::new()),
        Form::Mention(at, _) => (format!("Mention({})", target(at)), Vec::new()),
        Form::Sort(class, _) => (format!("Sort({class:?})"), Vec::new()),
        Form::FunctionType {
            kind,
            binders,
            result,
        } => {
            let mut parts: Vec<Term> = (0..binders.len())
                .map(|index| binders.get(index).type_)
                .collect();
            parts.push(result);
            (format!("FunctionType({kind:?}, {})", binders.len()), parts)
        }
        Form::Function {
            kind,
            binders,
            body,
        } => {
            let mut parts: Vec<Term> = (0..binders.len())
                .map(|index| binders.get(index).type_)
                .collect();
            parts.push(body);
            (format!("Function({kind:?}, {})", binders.len()), parts)
        }
        Form::Application {
            function,
            arguments,
        } => {
            let mut parts = vec![function];
            parts.extend((0..arguments.len()).map(|index| arguments.get(index)));
            (format!("Application({})", arguments.len()), parts)
        }
        Form::Match {
            scrutinee,
            motive,
            branches,
            default,
            ..
        } => {
            let mut parts = vec![scrutinee, block.branch_form(motive).body];
            let numbers: Vec<u32> = branches.iter().map(|(number, _)| number).collect();
            parts.extend(
                branches
                    .iter()
                    .map(|(_, branch)| block.branch_form(branch).body),
            );
            parts.extend(default.map(|branch| block.branch_form(branch).body));
            (
                format!("Match({numbers:?}, default {})", default.is_some()),
                parts,
            )
        }
        Form::TupleType { binders } => (
            format!("TupleType({})", binders.len()),
            (0..binders.len())
                .map(|index| binders.get(index).type_)
                .collect(),
        ),
        Form::Tuple { fields } => (
            format!("Tuple({})", fields.len()),
            (0..fields.len()).map(|index| fields.get(index)).collect(),
        ),
        Form::Projection { value, field } => (format!("Projection({field})"), vec![value]),
        Form::Number {
            type_,
            negative,
            magnitude,
        } => (format!("Number({negative}, {magnitude:?})"), vec![type_]),
        other => {
            let written = format!("{other:?}");
            let end = written
                .find(|c: char| !c.is_alphanumeric())
                .unwrap_or(written.len());
            (written[..end].to_owned(), Vec::new())
        }
    }
}

/// The list each join point of `body`, a term of `block`, that calls
/// itself goes down by, in the order a walk of the term from its root
/// meets them, which is the order of the source: a join point that does
/// not call itself, or is `unbounded`, has none. O(the nodes of the term).
fn join_lists(block: &Block, body: Term) -> Vec<Box<[u32]>> {
    use luminus_terms::{Ends, Form, SequenceStatement};
    /// What the walk has left: a term, or a join point's list, taken where
    /// its statement stands, before what its function holds.
    enum Work {
        Term(Term),
        List(Box<[u32]>),
    }
    let mut lists = Vec::new();
    let mut work = vec![Work::Term(body)];
    while let Some(next) = work.pop() {
        let term = match next {
            Work::List(list) => {
                lists.push(list);
                continue;
            }
            Work::Term(term) => term,
        };
        let mut parts = Vec::new();
        let branch = |parts: &mut Vec<Work>, branch| {
            for (term, _) in block.branch_form(branch).parts() {
                parts.push(Work::Term(term));
            }
        };
        match block.form(term) {
            Form::Sequence { statements, result } => {
                for statement in statements.iter() {
                    match statement {
                        SequenceStatement::Bind { type_, value, .. } => {
                            parts.extend([Work::Term(type_), Work::Term(value)]);
                        }
                        SequenceStatement::Open { value, .. } => parts.push(Work::Term(value)),
                        SequenceStatement::Take {
                            value,
                            type_,
                            hypotheses,
                            others,
                            default,
                            ..
                        } => {
                            parts.extend([Work::Term(value), Work::Term(type_)]);
                            parts.extend(hypotheses.iter().map(Work::Term));
                            for (_, other) in others.iter() {
                                branch(&mut parts, other);
                            }
                            if let Some(default) = default {
                                branch(&mut parts, default);
                            }
                        }
                        SequenceStatement::Join {
                            type_, value, ends, ..
                        } => {
                            if let Ends::Order(order) = ends
                                && !order.is_empty()
                            {
                                parts.push(Work::List(order.into()));
                            }
                            parts.extend([Work::Term(type_), Work::Term(value)]);
                        }
                    }
                }
                parts.push(Work::Term(result));
            }
            form => form.parts(|branch| block.branch_form(branch), &mut |term, _| {
                parts.push(Work::Term(term));
            }),
        }
        work.extend(parts.into_iter().rev());
    }
    lists
}
