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
use luminus_rules::{Refusal, posed};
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
    let mut world = Elaborating::new(World::in_work_stating(&frame.block, &statings), syntax);
    let question = block_question();
    let mut machine = Machine::conduct(language(), &world, &[posed(question)]);
    if let Some(seed) = seed {
        machine.draw_order(seed);
    }
    let ending = machine.run(STEPS);
    let steps = machine.steps_taken();
    if std::env::var_os("LUMINUS_BARRIER_TRACE").is_some() {
        let (barriers, reads) = machine.barrier_counts();
        eprintln!(
            "barrier-core seed={seed:?} ending={ending:?} steps={steps} barriers={barriers} reads={reads} verdict={}",
            match machine.verdict(block_question()) {
                Some(Ok(_)) => "answered",
                Some(Err(_)) => "refused",
                None => "none",
            }
        );
    }
    let line = |statement, core| Measured {
        statement,
        seed,
        steps,
        core,
        admitted: None,
        parts: None,
        against_engine: None,
    };
    let stopped = |core: CoreSaid| {
        let lines = block
            .iter()
            .map(|&statement| line(statement, core.clone()))
            .collect();
        (lines, None)
    };
    match ending {
        Ending::Faulted => {
            let fault = machine.fault();
            // What the hole frozen stands for, so the measure can group
            // the stops by their cause.
            let cause = match fault {
                Some(luminus_machine::Fault::FedBack(luminus_machine::Frozen::Hole(erased))) => {
                    let described = erased
                        .read::<crate::holes::Described>()
                        .map(|described| described.0)
                        .or_else(|| {
                            erased
                                .read::<crate::holes::DescribedDecided>()
                                .map(|described| described.0)
                        });
                    described.map_or_else(String::new, |handle| {
                        let mut stands = world.described.get(handle).stands;
                        let mut path = String::new();
                        loop {
                            match stands {
                                crate::holes::Stands::PrunedFrom(inner) => {
                                    path.push_str("PrunedFrom ");
                                    stands = *world.stands.get(inner);
                                }
                                crate::holes::Stands::TypeOf(inner) => {
                                    path.push_str("TypeOf ");
                                    stands = *world.stands.get(inner);
                                }
                                _ => break,
                            }
                        }
                        let said = format!("{stands:?}");
                        let head: String = said
                            .split([' ', '{', '('])
                            .next()
                            .unwrap_or_default()
                            .to_owned();
                        let detail = match stands {
                            crate::holes::Stands::Node { reading, .. } => format!(" {:?}", reading)
                                .chars()
                                .take(20)
                                .collect::<String>(),
                            crate::holes::Stands::LeftOut { left, .. } => {
                                format!(" {:?}", left).chars().take(30).collect::<String>()
                            }
                            _ => String::new(),
                        };
                        format!(" cause {path}{head}{detail}")
                    })
                }
                _ => String::new(),
            };
            return stopped(CoreSaid::Stopped(format!("{fault:?}{cause}")));
        }
        Ending::Stopped => return stopped(CoreSaid::Bounded),
        Ending::Done => {}
    }
    // A block that answered says what its ends and its levels refused; a
    // refused one, each member's error among the roots of its explanation.
    let (said, elaborated) = match machine.verdict(question) {
        Some(Ok(elaborated)) => (
            world.world().members_said(elaborated).to_vec(),
            Some(elaborated),
        ),
        Some(Err(refusal)) => {
            let errors = machine.errors(question);
            if errors.is_empty() {
                // Refused by its own rule: no root to say.
                return stopped(CoreSaid::Stopped(said_of(refusal, &world).describe()));
            }
            let said = crate::faults::member_errors(&world, &errors, frame.members.len());
            (said, None)
        }
        None => return stopped(CoreSaid::Stopped("no verdict".to_owned())),
    };
    let named = named_in(syntax.names, syntax.program);
    let kinds = kinds_found(&machine);
    let bodies = bodies(&machine, &world);
    drop(machine);
    let frozen = elaborated
        .and_then(|elaborated| freeze(&mut world, (frame, &bodies, &kinds, elaborated), order));
    let admitted = frozen
        .as_ref()
        .map(|frozen| match luminus_checker::admit_described(frozen) {
            (luminus_checker::Verdict::Admitted, _) => Ok(()),
            (_, described) => Err(described),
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
            let measured = Measured {
                admitted: admitted.clone(),
                parts,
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
    for (fact, value) in machine.facts() {
        let Some(luminus_checker::MemberFact {
            member,
            part: luminus_checker::DeclarationPart::Body,
        }) = fact.form()
        else {
            continue;
        };
        let Some(luminus_rules::Single(told)) = value.read() else {
            continue;
        };
        bodies[member.index()] = Some(checker.told_declaration(told));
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
        .facts()
        .into_iter()
        .filter_map(|(fact, value)| {
            let found = fact.form::<crate::block::KindFound>()?;
            let luminus_rules::Single(luminus_checker::FoundKind(kind)) = value.read()?;
            Some(((found.statement, found.node), kind))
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
    written[..end].to_owned()
}

/// The block the core froze: each member's declaration as its fact holds
/// it, `bodies`, written into a builder laid as the frame is, with the
/// table of its levels the block's end settled and the actions its try
/// stated; none where a member has none, or the levels did not settle.
fn freeze(
    world: &mut Elaborating<'_>,
    (frame, bodies, kinds, elaborated): (
        &Frame,
        &[Option<Declaration>],
        &KindsFound,
        luminus_checker::Elaborated,
    ),
    order: &dyn Fn(u32) -> Stated,
) -> Option<Block> {
    // Each member the block read in a role its names said, as the block
    // in work read it, read once nothing else reads the world.
    let stated = world.world_mut().stated_mentions();
    let world = &*world;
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
    let kind_of = |site: luminus_rules::Hole| {
        let (made, _) = world.world.kind_sites.get(&site.named()?)?;
        let place = world.world.kind_sites_made.get(made).place;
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
    for mention in stated {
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
        let (form, left_head) = head(first, left, &by_address);
        let (_, right_head) = head(second, right, &by_address);
        let (left_parts, right_parts) = (parts(first, left), parts(second, right));
        if left_head != right_head || left_parts.len() != right_parts.len() {
            let (_, left_head) = head(first, left, named);
            let (_, right_head) = head(second, right, named);
            return Some(format!("{path}: {left_head} against {right_head}"));
        }
        // The first part is compared first: pushed last.
        for (index, (left, right)) in left_parts.into_iter().zip(right_parts).enumerate().rev() {
            pending.push((left, right, format!("{path}.{form}[{index}]")));
        }
    }
    None
}

/// The parts of a node in order, as the one table of them gives them
/// (`Form::parts_as`).
fn parts(block: &Block, term: Term) -> Vec<Term> {
    let mut parts = Vec::new();
    block
        .form(term)
        .parts(|branch| block.branch_form(branch), &mut |part, _| {
            parts.push(part);
        });
    parts
}

/// The name of a node's form, and the node written with everything of it
/// that is no part: its scalars, what each binder, branch and statement
/// is, and an imported member as `named` writes it. Sites and names are
/// left out. Every field of every form is named, so a form or a field
/// added to the terms fails to compile here until it is written.
fn head(block: &Block, term: Term, named: Named<'_>) -> (&'static str, String) {
    use luminus_terms::{Binder, Binders, Branch, BranchForm, Default, Ends, SequenceStatement};
    let target = |target: Target| match target {
        Target::Own(member) => format!("own {}", member.index()),
        Target::Imported(import) => {
            let (imported, member) = block.imported(import);
            named(imported, member)
        }
    };
    let binders = |binders: Binders<'_>| -> String {
        let written: Vec<String> = (0..binders.len())
            .map(|index| {
                let Binder {
                    type_: _,
                    name: _,
                    mark,
                    constant,
                    default,
                } = binders.get(index);
                let default = match default {
                    Default::Written => "written",
                    Default::Found => "found",
                    Default::Given(_) => "given",
                };
                format!("{mark:?} constant {constant} default {default}")
            })
            .collect();
        format!("[{}]", written.join(", "))
    };
    let branch = |branch: Branch| -> String {
        let BranchForm {
            names,
            hypotheses,
            body: _,
        } = block.branch_form(branch);
        format!("{} names, {} hypotheses", names.len(), hypotheses.len())
    };
    let statement = |statement: SequenceStatement<'_>| -> String {
        match statement {
            SequenceStatement::Bind {
                type_: _,
                name: _,
                mark,
                constant,
                value: _,
            } => format!("Bind({mark:?}, constant {constant})"),
            SequenceStatement::Open { value: _, names } => format!("Open({} names)", names.len()),
            SequenceStatement::Take {
                value: _,
                type_: _,
                constructor,
                names,
                hypotheses,
                others,
                default,
            } => {
                let others: Vec<String> = others
                    .iter()
                    .map(|(number, other)| format!("{number}: {}", branch(other)))
                    .collect();
                format!(
                    "Take({constructor}, {} names, {} hypotheses, others [{}], default {:?})",
                    names.len(),
                    hypotheses.len(),
                    others.join("; "),
                    default.map(branch)
                )
            }
            SequenceStatement::Join {
                type_: _,
                name: _,
                value: _,
                ends,
            } => {
                let ends = match ends {
                    Ends::Order(order) => format!("order {order:?}"),
                    Ends::Unbounded => "unbounded".to_owned(),
                    Ends::Rest(parameters) => format!("rest of {} parameters", parameters.len()),
                };
                format!("Join({ends})")
            }
        }
    };
    let (form, written) = match block.form(term) {
        Form::Variable(index) => ("Variable", format!("{index}")),
        Form::Mention(at, _) => ("Mention", target(at)),
        Form::Sort(class, _) => ("Sort", format!("{class:?}")),
        Form::FunctionType {
            kind,
            binders: of,
            result: _,
        } => ("FunctionType", format!("{kind:?}, {}", binders(of))),
        Form::Function {
            kind,
            binders: of,
            body: _,
        } => ("Function", format!("{kind:?}, {}", binders(of))),
        Form::Application {
            function: _,
            arguments,
        } => ("Application", format!("{}", arguments.len())),
        Form::Match {
            scrutinee: _,
            motive,
            branches,
            default,
            respects,
        } => {
            let branches: Vec<String> = branches
                .iter()
                .map(|(number, arm)| format!("{number}: {}", branch(arm)))
                .collect();
            (
                "Match",
                format!(
                    "motive {}, [{}], default {:?}, respects {:?}",
                    branch(motive),
                    branches.join("; "),
                    default.map(branch),
                    respects.map(branch)
                ),
            )
        }
        Form::Sequence {
            statements,
            result: _,
        } => {
            let written: Vec<String> = statements.iter().map(statement).collect();
            ("Sequence", written.join("; "))
        }
        Form::TupleType { binders: of } => ("TupleType", binders(of)),
        Form::Tuple { fields } => ("Tuple", format!("{}", fields.len())),
        Form::Projection { value: _, field } => ("Projection", format!("{field}")),
        Form::Field {
            at: _,
            type_: _,
            field,
        } => ("Field", format!("{field}")),
        Form::Cut {
            access: _,
            pieces: _,
        } => ("Cut", String::new()),
        Form::Mend {
            type_: _,
            shell: _,
            pieces,
        } => ("Mend", format!("{}", pieces.len())),
        Form::Cast {
            from: _,
            to: _,
            proof: _,
            value: _,
        } => ("Cast", String::new()),
        Form::Decided {
            goal: _,
            locals,
            certificate,
        } => ("Decided", format!("{locals}, {certificate:?}")),
        Form::Ap {
            family: _,
            left: _,
            right: _,
            proof: _,
        } => ("Ap", String::new()),
        Form::Number {
            type_: _,
            negative,
            magnitude,
        } => ("Number", format!("{negative}, {magnitude:?}")),
        Form::Offset {
            type_: _,
            by,
            rest: _,
        } => ("Offset", format!("{by:?}")),
        Form::List { type_: _, items } => ("List", format!("{}", items.len())),
        Form::Array {
            type_: _,
            cells: _,
            items,
            repeated,
        } => ("Array", format!("{}, repeated {repeated}", items.len())),
        Form::Sized {
            type_: _,
            cells: _,
            length: _,
            statement: _,
        } => ("Sized", String::new()),
        Form::Unknown {
            unknown,
            renaming: _,
        } => match unknown {},
    };
    (form, format!("{form}({written})"))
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
