//! The block the core proposes (`scratchpad/kernel-on-machine/design.md`,
//! The elaborator's core): the core runs the question of the block, and
//! where it answers, freezes what each member's facts told into a block
//! laid as the frame is, the checker admits that block as it admits any,
//! and each lemma of an admitted block that states a rule of computation
//! is asked whether it is one (`luminus_names`, `rules.rs`, LUS2051). A
//! member's error is a fault the run placed on it (`faults.rs`), or that
//! it states no rule.
//!
//! The run is bounded in steps; one that reaches the bound answers
//! nothing. It runs in the engine's order, or in one drawn from a seed.
//!
//! Time: the run of the core, one walk of each term frozen, the check of
//! the block, and one check of each rule it states.

use std::sync::Arc;

use luminus_checker::{Fault, TokenPlace};
use luminus_machine::{Ending, Machine};
use luminus_names::NoRule;
use luminus_rules::{Refusal, posed};
use luminus_terms::{Block, Declaration, Member, Term, TermBuilder, WrittenSites};

use crate::frame::Frame;
use crate::{Elaborating, Syntax, block_question, language};

/// What the core did with a block.
pub struct Proposed {
    /// The steps the run took.
    pub steps: u64,
    pub ended: Ended,
    /// The instances its members are, each by its slot, a former of the
    /// block itself at the address zero, as the run told them however it
    /// ended (`block.rs`, `InstanceFound`).
    pub instances: Vec<(luminus_names::Slot, Member)>,
}

/// How the core's run over a block ended.
pub enum Ended {
    /// The engine faulted, with its fault written out.
    Faulted(String),
    /// The run reached its bound of steps with work left.
    Bounded,
    /// The run refused the block, and its explanation reached the bound
    /// of steps: refused, with no error said.
    Unexplained,
    /// The run ended and the block has no verdict.
    Unanswered,
    /// The block was refused by a rule of its own, with no root of its
    /// explanation to say.
    Unrooted(Erred),
    Answered(Answer),
}

/// What the core says of a block it answered or refused with roots.
pub struct Answer {
    /// Each member's errors, by its index, in the order of the source.
    pub erred: Vec<Vec<Erred>>,
    /// Whether the run refused the block.
    pub refused: bool,
    /// The block frozen, where the run answered and every member's facts
    /// told its declaration.
    pub block: Option<Arc<Block>>,
    /// Whether the checker admits the block frozen, and why not.
    pub admitted: Option<Result<(), String>>,
    /// The rules of computation the lemmas of the block admitted state,
    /// in force in the blocks after it.
    pub rules: Vec<luminus_names::Stood>,
    /// Each declared function that stood and has a C type of its own,
    /// with that type (`block::SymbolsFound`).
    pub symbols: Vec<(Member, luminus_terms::crossing::Prototype)>,
}

/// A member's error.
#[derive(Debug)]
pub enum Erred {
    /// A fault the run met (`faults.rs`).
    Fault(Fault),
    /// A refusal of the engine, which carries no fault, written out.
    Engine(String),
    /// A lemma that states no rule of computation (LUS2051), at the name
    /// of the statement that first writes its member.
    Rule { no_rule: NoRule, at: TokenPlace },
}

/// The core's run over the statements `block` laid in `syntax`, bounded
/// by `steps`, in the order drawn from `seed` or the engine's.
pub fn propose(syntax: Syntax<'_>, block: &[u32], seed: Option<u64>, steps: u64) -> Proposed {
    let frame = syntax.frame;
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
    let mut world = Elaborating::new(
        luminus_checker::World::in_work_stating(&frame.block, &statings),
        syntax,
    );
    let question = block_question();
    let mut machine = Machine::conduct(language(), &world, &[posed(question)]);
    if let Some(seed) = seed {
        machine.draw_order(seed);
    }
    machine.trace_as(|| {
        let names: Vec<&str> = block
            .iter()
            .filter_map(|statement| {
                crate::frame::name_given(syntax.statements[*statement as usize])
            })
            .collect();
        names.join(",")
    });
    let counted = luminus_structures::thread_counts();
    let ending = machine.run(steps);
    let steps = machine.steps_taken();
    measure_run(
        (first, syntax.statements[first as usize]),
        seed,
        (steps, machine.steps_before_explaining(), machine.counts()),
        ending,
        counted,
    );
    let instances = instances_found(&machine, &world);
    let slots: Vec<(luminus_names::Slot, Member)> = instances
        .iter()
        .map(|&(member, (trait_, former))| {
            let key = |global| crate::features::table::slot_key(&world, global);
            ((key(trait_), key(former)), member)
        })
        .collect();
    let ended = |ended| Proposed {
        steps,
        ended,
        instances: slots.clone(),
    };
    match ending {
        Ending::Faulted => return ended(Ended::Faulted(format!("{:?}", machine.fault()))),
        Ending::Stopped => return ended(Ended::Bounded),
        Ending::Unexplained => return ended(Ended::Unexplained),
        Ending::Done => {}
    }
    // A block that answered says what its ends and its levels refused; a
    // refused one, each member's errors among the roots of its explanation.
    let (said, elaborated) = match machine.verdict(question) {
        Some(Ok(elaborated)) => (
            world
                .world()
                .members_said(elaborated)
                .iter()
                .map(|said| said.iter().copied().collect())
                .collect(),
            Some(elaborated),
        ),
        Some(Err(refusal)) => {
            let errors = machine.errors(question);
            if errors.is_empty() {
                return ended(Ended::Unrooted(erred(&world, refusal)));
            }
            let said = crate::faults::member_errors(&world, &errors, frame.members.len());
            (said, None)
        }
        None => return ended(Ended::Unanswered),
    };
    let refused = elaborated.is_none();
    let mut erred: Vec<Vec<Erred>> = said
        .iter()
        .map(|said: &Vec<Refusal>| said.iter().map(|refused| erred(&world, *refused)).collect())
        .collect();
    let kinds = kinds_found(&machine);
    let symbols = symbols_found(&machine, &world);
    let bodies = bodies(&machine, &world);
    let ends = ends_found(&machine, &world);
    drop(machine);
    let frozen = elaborated
        .and_then(|elaborated| {
            let found = (frame, &bodies[..], &kinds, &ends, &instances[..]);
            freeze(&mut world, found, elaborated)
        })
        .map(Arc::new);
    let admitted = frozen
        .as_ref()
        .map(|frozen| match luminus_checker::admit_described(frozen) {
            (luminus_checker::Verdict::Admitted, _) => Ok(()),
            (_, described) => Err(described),
        });
    // A lemma of an admitted block that states a rule is asked whether it
    // is one, under the default limits of a run (`luminus_kernel::Limits`).
    let mut rules = Vec::new();
    if let (Some(frozen), Some(Ok(()))) = (&frozen, &admitted) {
        for (member, stood) in syntax
            .names
            .rules_stated(syntax.program, frozen, Default::default())
        {
            let no_rule = match stood {
                Ok(stood) => {
                    rules.push(stood);
                    continue;
                }
                Err(no_rule) => no_rule,
            };
            let laid = frame.members[member.index()];
            let statement = laid.declared.unwrap_or(laid.statement);
            // A statement that writes a definition has a name; the first
            // token of the statement stands for it otherwise.
            let name = crate::frame::name_token(syntax.statements[statement as usize]);
            erred[member.index()] = vec![Erred::Rule {
                no_rule,
                at: TokenPlace {
                    statement,
                    token: name.map_or(0, luminus_syntax::Token::word),
                },
            }];
        }
    }
    ended(Ended::Answered(Answer {
        erred,
        refused,
        block: frozen,
        admitted,
        rules,
        symbols,
    }))
}

/// Each declared function the block's try found crossing to C with a C
/// type of its own (`block::SymbolsFound`), with that type.
fn symbols_found<'w, R: luminus_rules::Rules<'w, Elaborating<'w>>>(
    machine: &Machine<'w, Elaborating<'w>, R>,
    world: &'w Elaborating<'w>,
) -> Vec<(Member, luminus_terms::crossing::Prototype)> {
    let checker = world.world();
    let mut symbols = Vec::new();
    for (fact, value) in machine.facts() {
        if fact.form::<crate::block::SymbolsFound>().is_none() {
            continue;
        }
        let Some(luminus_rules::Single(crate::block::FoundSymbols(found))) = value.read() else {
            continue;
        };
        for &(member, crosses) in world.symbols.get(found).iter() {
            if let Some(prototype) = checker.prototype(crosses) {
                symbols.push((member, prototype.clone()));
            }
        }
    }
    symbols
}

/// The error a refusal of a member is: its fault, read off its work
/// (`faults.rs`), or the engine's refusal where it carries none.
fn erred(world: &Elaborating<'_>, refusal: Refusal) -> Erred {
    match world.world().fault_of(refusal) {
        Some(fault) => Erred::Fault(fault),
        None => Erred::Engine(format!("{refusal:?}")),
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

/// How the block's definitions end, as its try found it: the list each
/// member goes down by, by its index (`block::ListsFound`), and each
/// place a member holds what may not end (`block::HoldsFound`).
type EndsFound = (crate::block::Lists, Box<[luminus_checker::HoldTold]>);

/// How the block's definitions end, as its try told it; none where it
/// told nothing.
fn ends_found<'w, R: luminus_rules::Rules<'w, Elaborating<'w>>>(
    machine: &Machine<'w, Elaborating<'w>, R>,
    world: &'w Elaborating<'w>,
) -> Option<EndsFound> {
    let (mut lists, mut holds) = (None, None);
    for (fact, value) in machine.facts() {
        if fact.form::<crate::block::ListsFound>().is_some() {
            let luminus_rules::Single(crate::block::FoundLists(found)) = value.read()?;
            lists = Some(world.lists.get(found).clone());
        } else if fact.form::<crate::block::HoldsFound>().is_some() {
            let luminus_rules::Single(crate::block::FoundHolds(found)) = value.read()?;
            holds = Some(world.holds.get(found).clone());
        }
    }
    Some((lists?, holds?))
}

/// An instance of the block: its member, and the trait and the former of
/// its slot.
type Instance = (Member, (luminus_checker::Global, luminus_checker::Global));

/// The instances the members of the block are, as their facts hold them
/// (`block::InstanceFound`), in the order of the members.
fn instances_found<'w, R: luminus_rules::Rules<'w, Elaborating<'w>>>(
    machine: &Machine<'w, Elaborating<'w>, R>,
    world: &'w Elaborating<'w>,
) -> Vec<Instance> {
    let mut found: Vec<Instance> = machine
        .facts()
        .into_iter()
        .filter_map(|(fact, value)| {
            let crate::block::InstanceFound { member } = fact.form()?;
            let luminus_rules::Single(crate::block::Slotted(slot)) = value.read()?;
            Some((member, *world.instance_slots.get(slot)))
        })
        .collect();
    found.sort_by_key(|&(member, _)| member.index());
    found
}

/// The block the core froze: each member's declaration as its fact holds
/// it, `bodies`, written into a builder laid as the frame is, with the
/// table of its levels the block's end settled and the actions its try
/// stated, and how its definitions end as its try found it; none where a
/// member has none, that was not found, or the levels did not settle.
fn freeze(
    world: &mut Elaborating<'_>,
    (frame, bodies, kinds, ends, instances): (
        &Frame,
        &[Option<Declaration>],
        &KindsFound,
        &Option<EndsFound>,
        &[Instance],
    ),
    elaborated: luminus_checker::Elaborated,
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
    let (lists, places) = ends.as_ref()?;
    // Each place a definition holds, the definition it reads through
    // named by an import of the block.
    let holds: Vec<Box<[luminus_terms::Holds]>> = definitions
        .iter()
        .map(|&(member, ..)| {
            places
                .iter()
                .filter(|place| place.member == member)
                .map(|place| {
                    let through = match &place.through {
                        None => None,
                        Some((global, path)) => {
                            let (block, held) = world.world().global_block(*global)?;
                            Some((builder.import(&Arc::clone(block), held), path.clone()))
                        }
                    };
                    Some(luminus_terms::Holds {
                        at: place.at.clone(),
                        through,
                    })
                })
                .collect::<Option<Box<[_]>>>()
        })
        .collect::<Option<_>>()?;
    let ending = |at: usize| {
        let member = definitions[at].0;
        (member, &lists[member.index()][..], holds[at].clone())
    };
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
    // What the rules know of each member that plays a role, with the
    // roles it names beside itself: of the block, or played before it.
    let roles = frame.roles(world.syntax().statements);
    for &(role, member) in &roles {
        let mut companion = |named: luminus_names::Role| {
            if let Some(&(_, own)) = roles.iter().find(|(played, _)| *played == named) {
                return Some(luminus_terms::Target::Own(own));
            }
            let syntax = world.syntax();
            let (block, member) = syntax.names.role_played(syntax.program, named)?;
            Some(builder.import(block, member))
        };
        let known = role.known(&mut companion);
        if known.is_some() {
            builder.state_known(member, known);
        }
    }
    // What the rules know of an instance a rule reads by the former it is
    // at: of a judgment, which the walk of a type asks, and of `View`,
    // which the row of `Equal` asks (`language/tokens.md`, The table of
    // instances).
    let checker = world.world();
    for &(member, (trait_, former)) in instances {
        if roles.iter().any(|&(_, played)| played == member) {
            continue;
        }
        let trait_known = match checker.imported_block(trait_.source) {
            Some(block) => luminus_terms::Read::known(&**block, trait_.member),
            // A role a member of the block plays, which names no other.
            None => roles
                .iter()
                .find(|&&(_, played)| played == trait_.member)
                .and_then(|&(role, _)| role.known(|_| None)),
        };
        let mut target =
            |global: luminus_checker::Global| match checker.imported_block(global.source) {
                Some(block) => builder.import(block, global.member),
                None => luminus_terms::Target::Own(global.member),
            };
        let known = match (
            trait_known.and_then(luminus_terms::Judgment::of),
            trait_known,
        ) {
            (Some(judgment), _) => luminus_terms::Known::Instance {
                judgment,
                former: target(former),
            },
            (None, Some(luminus_terms::Known::View)) => luminus_terms::Known::ViewOf {
                view: target(trait_),
                former: target(former),
            },
            _ => continue,
        };
        builder.state_known(member, Some(known));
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

/// What the core's run over a block cost, written where the variable
/// `LUMINUS_MEASURE` names a file, beside the checker's lines
/// (`luminus_checker`, `measure.rs`): `core`, then by tabs the first
/// statement of the block and the name it writes, the order (`engine` or
/// the seed), the steps, how the run ended, the instructions the thread
/// retired over it, the machine's counts (`luminus_machine::Counts`), and
/// where the run was explained, the steps it took before.
/// What a step costs is read from the steps and the instructions.
fn measure_run(
    (statement, written): (u32, luminus_syntax::Statement<'_>),
    seed: Option<u64>,
    (steps, explained, counts): (u64, Option<u64>, luminus_machine::Counts),
    ending: Ending,
    (before, _): (u64, u64),
) {
    if luminus_structures::measure_file().is_none() {
        return;
    }
    let instructions = luminus_structures::thread_counts().0 - before;
    let order = seed.map_or_else(|| "engine".to_owned(), |seed| seed.to_string());
    let name = match written.statement(written.root()) {
        luminus_syntax::StatementForm::Definition { name, .. }
        | luminus_syntax::StatementForm::Declaration { name, .. }
        | luminus_syntax::StatementForm::External { name, .. } => written.token_text(name),
        _ => "",
    };
    let explained = explained.map_or_else(String::new, |ran| format!("\texplained_after={ran}"));
    let line = format!(
        "core\tstatement={statement}\tname={name}\torder={order}\tsteps={steps}\t\
         ended={ending:?}\tinstructions={instructions}\trules_run={}\trounds={}\t\
         meetings={}\tequation_tasks={}\tpart_holes={}\tbarriers={}\t\
         trials_opened={}\ttrial_depths={}\tdeepest_trial={}\n",
        counts.rules_run,
        counts.rounds,
        counts.meetings,
        counts.equation_tasks,
        counts.part_holes,
        counts.barriers,
        counts.trials_opened,
        counts.trial_depths,
        counts.deepest_trial,
    );
    let line = format!("{}{explained}\n", line.trim_end());
    luminus_structures::measured(&line);
}
