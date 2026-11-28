//! The statements of a block, into the members of a frozen block.
//!
//! Each statement is elaborated in the order of the file: its declared
//! type, then its body against it, or its body and the type found for it
//! written back. A member is reserved when its type is known, so the type
//! of a member mentions only the members before it. A definition that
//! fails gives one error; where it has a type it stays in the block as an
//! assumed member of that type, so that what mentions it is still
//! checked, and where it has none what mentions it is listed as not
//! checked (`language/errors.md`, What a run reports). A block with a
//! statement that failed is not whole, and the kernel is not asked.
//!
//! Whether each definition is an action is stated when the block ends,
//! from the reasons the rules found in each body (`actions.rs`). A member
//! is decided as soon as it has a type where the type alone says: an
//! action, or an erased function. The block is written once: the end of
//! the block decides each binding that waited for the answer
//! (`actions.rs`).
//!
//! `elaborate` gives an `Elaborated`: the frozen block, the names it gives,
//! the place of each member, its diagnostics, what was not checked, and what
//! it read of other blocks.
//!
//! A block that stands is shown to the kernel before it is shared
//! (`Kernel::admit`, with `LeastRanks` to find the ranks of its levels): the
//! kernel's walk keeps what the block states of its levels, and its refusal
//! is LUS7001 at the member refused. The walk keeps no level: it writes a
//! site on each sort and on each mention of a block that has a level, and
//! none on a mention of a block with none. A cycle of levels is LUS2006 at
//! the place the site that closes it was written (`kernel_refused`).
//!
//! The kinds of the function types that read a `type` while it lacks
//! constructors are found when it has its last one, in place, and what
//! branched on one waited for it (`Check::kinds_owed`).
//!
//! A declaration that plays a role a rule of the kernel reads
//! (`#[role(name)]`) is stated so in its block, and a shape the rule does
//! not read is LUS1015 at the attribute (`state_role`); a role with an
//! expected type is checked against the type the role is read at
//! (`roles.rs`, `fits_expected`). Each member whose
//! type has a proposition for its result is stated to give a proof at any
//! arguments (`state_proofs`).
//!
//! The shape of a `type` and of its constructors is not judged here: the
//! kernel's rules of a declaration answer when the block is admitted.
//!
//! Time: the walk of each statement, once, and the freeze of the
//! block. Space: the builder and the region of the check, which the next
//! block uses again.

use std::sync::Arc;

use luminus_diagnostics::{Code, Diagnostic, Message, Value as Named};
use luminus_kernel::{
    Check, Fresh, Kernel, Limits, NotFrozen, Refused, Region, Rule, RuleRefused, Typed, Value,
    Wrong, rule_stands,
};
use luminus_syntax::{BinderForm, Expression, Node, Postfix, Statement, StatementForm, Token};
use luminus_terms::{
    Acts, Block, Declaration, FreezeError, Instruction, Kind, Known, Member, NumberOf, Operation,
    Read, Site, TagWidth,
};

use crate::blocks::BlockSource;
use crate::elaboration::{
    Elab, Elaboration, Elaborator, Own, Stop, Written, blame, node as at_node, token as at_token,
};
use crate::expression::{check_against, infer, not_built, own};
use crate::functions::function;
use crate::marks::{Marking, marking};
use crate::names::{
    At, Constructor, Elaborated, Export, Failure, Found, Gives, Names, NotChecked, Place, Program,
    ReadOf, Reads, Standing, Stands,
};
use crate::resolve::{no_field, stands_for};
use crate::roles::Role;
use crate::signatures::{as_written, binders_to};
use crate::unify::finish;
use luminus_structures::{Map, Set};

/// The end of a statement of the block, with what it gave: what its body
/// runs and holds, its mentions, the bodies it wrote and the cycles they
/// close, and the roles it owes. Whether it stands.
pub(crate) fn statement_ends(
    check: &mut Elaborator<'_>,
    outcome: Elab<()>,
    diagnostics: usize,
    declared: usize,
) -> bool {
    let mut whole = true;
    // What the rows the statement asked rest on is its own.
    crate::roles::rows_told(check);
    check.declaring(false);
    state_budget(check, declared);
    if outcome.is_ok() {
        crate::root_module::defined(check);
    }
    state_proofs(check, declared);
    if outcome.is_ok() {
        whole &= crate::usage::settle(check);
        // What the body runs is known with its replay.
        let reasons = check.take_reasons();
        let not_ending = check.take_not_ending();
        let asked = check.take_asked();
        let cycles = &mut check.elaboration.cycles;
        for (member, place) in not_ending {
            cycles.not_ending.entry(member).or_default().push(place);
        }
        for ask in asked {
            cycles.asked.entry(ask.member).or_default().push(ask);
        }
        let mentions = match check.take_mentions() {
            Ok(mentions) => mentions,
            Err(wrong) => {
                whole = false;
                let root = check.elaboration.statement.root();
                blame(check, wrong.into(), at_node(root));
                Vec::new()
            }
        };
        let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
        let defining = run.of_statement.defining;
        for (of, reason) in reasons {
            if let Some(member) = of.or(defining) {
                run.logs.reasons.push((member, reason));
            }
        }
        // A function written as a member of its own has its body now.
        let mut bodies = Vec::new();
        for (member, function) in run.logs.lifted.take() {
            writer.define(member, &function);
            bodies.push(member);
        }
        bodies.extend(defining.filter(|member| {
            matches!(
                writer.declaration(*member),
                Some(Declaration::Definition { .. })
            )
        }));
        // Each cycle of calls that is whole now is closed.
        crate::termination::bodies_written(check, &bodies, mentions);
        // A cycle that would make copies without end is said, and the
        // kernel is not shown it.
        whole &= !check.elaboration.cycles.copies_without_end;
        // A definition the rules know is checked by its body, which
        // unfolds once its cycle is closed.
        for (role, member) in check.elaboration.logs.known_owed.take() {
            whole &= state_role(check, Some(role), Some(member)).is_ok();
        }
    } else {
        check.elaboration.logs.known_owed.clear();
        check.discard_count();
        check.take_reasons();
        check.take_not_ending();
        check.take_asked();
        // What the mentions said is dropped with the statement.
        let _ = check.take_mentions();
        // What the statement lifted stays as members nothing
        // mentions, of a type that is closed.
        let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
        for (member, _) in run.logs.lifted.take() {
            writer.failed(member);
        }
    }
    if let Err(stop) = outcome {
        whole = false;
        let root = check.elaboration.statement.root();
        blame(check, stop, at_node(root));
        debug_assert!(
            check.elaboration.logs.diagnostics.len() > diagnostics
                || check.elaboration.of_statement.mentions_untyped.is_some(),
            "a statement that fails says why"
        );
    }
    whole
}

/// Elaborates one block of a file, given the statements of the file, the
/// names the blocks before it gave and the modules of the run, which
/// hold every module the file reaches. A block that stands is shown to
/// the kernel before it is shared, and states what the kernel's walk
/// kept of its levels. It answers with the region of its check, for the
/// next block. Where `reads` asks, it keeps what the rules read of other
/// blocks, which a record of the block holds by.
#[must_use]
#[expect(
    clippy::too_many_arguments,
    reason = "what a block is elaborated in, and whether its reads are kept"
)]
pub fn elaborate<'s>(
    statements: &'s [Statement<'s>],
    source: &BlockSource,
    names: &'s Names,
    program: &'s Program,
    region: Region,
    limits: Limits,
    kernel: &'s mut Kernel,
    reads: Reads,
) -> (Elaborated, Region) {
    let first = statements[source.statements[0] as usize];
    let mut check = Elaborator {
        check: Check::new(luminus_kernel::Writer::new().into(), region, limits),
        elaboration: Elaboration::new((statements, first), (names, program), kernel),
    };
    // Each read is noted where a run keeps records, and nowhere else.
    if reads == Reads::Kept {
        check.keep_reads();
    }
    // The levels of the block are what its rules ask of them.
    check.keep_levels(luminus_kernel::LeastRanks::new(limits));
    // The rules of the lemmas of the blocks of the file before this one,
    // and of the modules below that state one.
    check.rules_in_force(names.rules_in_force(program));
    // The members of the file, of the modules of the blocks it reads
    // and of the modules of roles below by the row a rule asks them by.
    check.rows_in_force(names.rows_in_force(program));
    let mut exports = Vec::new();
    let mut whole = true;
    for &index in &source.statements {
        crate::elaboration::start(&mut check, statements[index as usize], index);
        check.forming(None);
        // No reading is open between two top-level statements.
        check.forget_met();
        // Each statement spends within the budgets of the run, and its
        // `budget(n)` raises them from the attribute on.
        let run = check.elaboration.kernel.limits();
        check.within(run);
        let diagnostics = check.elaboration.logs.diagnostics.len();
        let declared = check.elaboration.places.len();
        let outcome = statement(&mut check, &mut exports);
        whole &= statement_ends(&mut check, outcome, diagnostics, declared);
        // A definition alone in its cycle with no list is walked again,
        // its function as one that calls itself (`measure.rs`, `again`).
        whole &= crate::measure::again_owed(&mut check, statements);
    }
    whole &= undefined(&mut check);
    for (former, index, name) in check.elaboration.logs.formers_owed.take() {
        let run = &mut check.elaboration;
        run.statement = statements[index as usize];
        run.statement_index = index;
        whole &= former_stands(&mut check, former, name).is_ok();
    }
    whole &= crate::usage::settle_owed(&mut check);
    let errors = check.elaboration.logs.diagnostics.len();
    crate::termination::block_ends(&mut check);
    whole &= check.elaboration.logs.diagnostics.len() == errors;
    let positive = positivity(&mut check);
    whole &= judged(&mut check, positive);
    // The copies the block demands owe what each is given.
    whole &= crate::copies::settle(&mut check);
    let errors = check.elaboration.logs.diagnostics.len();
    crate::actions::settle(&mut check);
    let acts = check.elaboration.logs.diagnostics.len() == errors;
    whole &= judged(&mut check, acts);

    crate::roles::rows_told(&mut check);
    // A block that said an error does not stand, whichever stage said it:
    // what mentions it rests on that error.
    whole &= !check
        .elaboration
        .logs
        .diagnostics
        .iter()
        .any(|diagnostic| diagnostic.code.severity() == luminus_diagnostics::Severity::Error);
    // One that failed freezes its names, and the terms that held what it
    // left open are not kept, so nothing will give those a value. One that
    // stands holds no open entry, which freezing refuses.
    if !whole {
        check.give_up_open();
    }
    let check_reads = check.take_reads();
    let steps = check.steps_taken();
    let sites_made = check.take_sites();
    let mut levels = check.take_levels();
    // Each `type` that nothing binds, with its constructors, is set apart
    // in a block of its own where it mentions no other member, and is
    // that shape's block of the run (`Kernel::admit_shape`).
    let shapes = std::mem::take(&mut check.elaboration.shapes);
    let Elaborator {
        check: block_check,
        elaboration,
    } = check;
    let (frozen, region) = block_check.freeze(&shapes);
    let (frozen, set_apart) = match frozen {
        Ok((frozen, at)) => (Ok(frozen), at),
        Err(refused) => (Err(refused), Vec::new()),
    };
    let set_apart: Vec<(Arc<Block>, Vec<Member>)> = set_apart
        .into_iter()
        .map(|at| (Arc::clone(&shapes[at].1), shapes[at].0.clone()))
        .collect();
    let mut run = elaboration;
    // A block of no member is none.
    let frozen = (!run.places.is_empty()).then_some(frozen);
    let names_read = run.names_read();
    let roles_read = std::mem::take(&mut run.roles_read);
    let roles = std::mem::take(&mut run.roles_in_work);
    let instances = std::mem::take(&mut run.instances_in_work);
    let instances_failed = std::mem::take(&mut run.instances_failed)
        .into_iter()
        .map(|(name, statement)| (name.to_owned(), statement))
        .collect();
    let mut read: Vec<ReadOf> = check_reads
        .into_iter()
        .map(|(block, member, part)| ReadOf {
            block: Arc::clone(block),
            member,
            part,
        })
        .collect();
    read.extend(run.parts_read.take());
    let asked = crate::outside::Asking::take(&run.asked);
    // A row of a `match` reached on several paths is walked on each, and
    // says there what it says once.
    let mut diagnostics = run.logs.diagnostics.into_vec();
    let mut said = Set::default();
    diagnostics.retain(|diagnostic| said.insert((diagnostic.code, diagnostic.place)));
    let mut rules = Vec::new();
    // The members that stay are numbered anew, and what names them follows.
    let mut members: Vec<Option<Member>> = Vec::new();
    let block = match frozen {
        None => None,
        Some(Ok(apart)) => {
            let (block, sites) = (apart.block, apart.sites);
            members = apart.members;
            run.places = std::mem::take(&mut run.places)
                .into_iter()
                .zip(&members)
                .filter_map(|(place, kept)| kept.map(|_| place))
                .collect();
            for export in &mut exports {
                if let Gives::Own(member) = &mut export.gives {
                    *member = member.and_then(|member| members[member.index()]);
                }
            }
            // A block that stands so far is shown to the kernel
            // before it is shared: the kernel's walk keeps what the
            // block states of its levels, with the ranks found
            // here, and admits it or says why not.
            let (block, admitted) = if whole {
                let shown = if std::env::var("LVCMP").is_ok() {
                    let rows = names.rows_in_force(program);
                    run.kernel.admit_compared(
                        block,
                        levels.take(),
                        &sites,
                        rows,
                        luminus_kernel::LeastRanks::new(limits),
                        &format!("{} {:?}", names.header.name, source.statements.first()),
                    )
                } else {
                    run.kernel.admit_elaborated(block, levels.take(), &sites)
                };
                match shown.admitted {
                    Ok(admitted) => (shown.block, Some(admitted)),
                    Err(refused) => {
                        whole = false;
                        diagnostics.extend(kernel_refused(
                            refused,
                            shown.blamed,
                            &run.places,
                            &sites_made,
                            &sites,
                        ));
                        (shown.block, None)
                    }
                }
            } else {
                let block = Arc::new(block);
                if std::env::var("LVDBG").is_ok() {
                    eprintln!(
                        "LVBLOCK not whole {:?} {} {:?}",
                        Arc::as_ptr(&block),
                        names.header.name,
                        source.statements.first()
                    );
                }
                (block, None)
            };
            if std::env::var("LVDBG").is_ok() {
                eprintln!(
                    "LVBLOCK {:?} {} {:?} admitted {}",
                    Arc::as_ptr(&block),
                    names.header.name,
                    source.statements.first(),
                    admitted.is_some()
                );
            }
            // A lemma that states a rule of computation is asked what
            // keeps conversion a decision, with the rules in force
            // where it is declared.
            if whole {
                // The rules of the lemmas of the block before each, beside
                // those of the file.
                let mut in_block = names.rules.clone();
                for member in block.members() {
                    if !Rule::is_stated(&block, member) {
                        continue;
                    }
                    let own = names.order.len() as u32;
                    // A definition stands above those of the modules
                    // before its own in the order of the modules, then
                    // above those of the blocks before its own.
                    let header = &names.header;
                    let own_module = (header.height, Arc::<str>::from(header.name.as_str()));
                    let precedence = |of: &Arc<Block>, member: Member| {
                        let address = Arc::as_ptr(of) as usize;
                        let (module, place) = if Arc::ptr_eq(of, &block) {
                            (own_module.clone(), own)
                        } else if let Some(place) = names.order.get(&address) {
                            (own_module.clone(), *place)
                        } else {
                            let home = program.home(address);
                            let module = home.map_or((0, Arc::from("")), |module| {
                                let (height, name) = module.order();
                                (height, Arc::from(name))
                            });
                            (
                                module,
                                home.and_then(|module| module.names.order.get(&address))
                                    .copied()
                                    .unwrap_or(0),
                            )
                        };
                        (
                            module,
                            place,
                            of.written(member).map_or(0, |written| written.defined),
                        )
                    };
                    let own = |symbol: luminus_kernel::Symbol| {
                        let at = symbol.block();
                        at == 0 || at == Arc::as_ptr(&block) as usize || names.holds(at)
                    };
                    let stood = rule_stands(
                        &block,
                        member,
                        &in_block,
                        program.rules(),
                        &own,
                        &precedence,
                        limits,
                    );
                    // A rule is stated in the file of the head of its
                    // left side.
                    match stood {
                        Ok(stood) if own(stood.rule.head()) => {
                            in_block = in_block.with(Arc::clone(&stood.rule));
                            if let Some(order) = &stood.order {
                                in_block = in_block.ordered(Arc::clone(order));
                            }
                            rules.push(stood);
                        }
                        Ok(_) => {
                            whole = false;
                            diagnostics.push(Diagnostic::new(
                                Code::LemmaIsNoRuleOfComputation,
                                run.places[member.index()],
                                Message::new(
                                    "its left side is a call of a definition of another \
                                         module: a rule is stated in the file of that \
                                         definition, and a lemma about it states `Equal`",
                                ),
                            ));
                        }
                        Err(refused) => {
                            whole = false;
                            let place = run.places[member.index()];
                            diagnostics.push(no_rule(names, &refused, place));
                        }
                    }
                }
            }
            Some((block, admitted))
        }
        Some(Err(NotFrozen::Open)) => {
            whole = false;
            diagnostics.push(Diagnostic::new(
                Code::CompilerFault,
                run.places[0],
                Message::new("the checker left an unknown open in a block that stands"),
            ));
            None
        }
        Some(Err(NotFrozen::Refused(FreezeError::TooLarge))) => {
            whole = false;
            diagnostics.push(
                Diagnostic::new(
                    Code::BudgetPassed,
                    run.places[0],
                    Message::new(
                        "the block holds more members or imports, or nests under more \
                         binders, than a block holds",
                    ),
                )
                .found_by("errors.md#limits"),
            );
            None
        }
        Some(Err(_)) => {
            whole = false;
            diagnostics.push(Diagnostic::new(
                Code::CompilerFault,
                run.places[0],
                Message::new("the checker left a block it cannot freeze"),
            ));
            None
        }
    };
    let types = match &block {
        Some((block, _)) => types_of(&run.own_types, (block, &members), &set_apart),
        None => Vec::new(),
    };
    // A block that stood is the one the kernel admitted; one that did not
    // holds no admission, though the kernel admitted it before a lemma
    // of it was found to state no rule.
    let for_a_rule = run.refused_for_a_rule;
    let standing = match block {
        Some((_, Some(admitted))) if whole => Standing::Stands(Some(admitted)),
        Some((block, _)) => Standing::Failed {
            block: Some(block),
            for_a_rule,
        },
        None if whole => Standing::Stands(None),
        None => Standing::Failed {
            block: None,
            for_a_rule,
        },
    };
    let elaborated = Elaborated {
        standing,
        exports,
        types,
        shapes: set_apart.into_iter().map(|(block, _)| block).collect(),
        places: run.places,
        diagnostics,
        not_checked: run.logs.not_checked.into_vec(),
        symbols: run
            .logs
            .symbols
            .into_vec()
            .into_iter()
            .map(|symbol| crate::names::ExternalSymbol {
                member: symbol
                    .member
                    .and_then(|member| members.get(member.index()).copied().flatten()),
                ..symbol
            })
            .collect(),
        reads: (reads == Reads::Kept).then_some(read),
        names_read,
        asked,
        steps,
        roles,
        roles_read,
        instances,
        instances_failed,
        rules,
    };
    (elaborated, region)
}

/// The constructors of each `type` of a block, by the block and the
/// member its former is once frozen: the block, or the block a `type`
/// that nothing binds was set apart in. In the order of the formers.
fn types_of(
    own_types: &Map<Member, Vec<Constructor>>,
    (block, members): (&Arc<Block>, &[Option<Member>]),
    set_apart: &[(Arc<Block>, Vec<Member>)],
) -> Vec<(Arc<Block>, Member, Vec<Constructor>)> {
    let place = |member: Member| -> Option<(&Arc<Block>, Member)> {
        if let Some(Some(kept)) = members.get(member.index()) {
            return Some((block, *kept));
        }
        set_apart.iter().find_map(|(apart, group)| {
            let at = group.iter().position(|of| *of == member)?;
            Some((apart, apart.members().nth(at)?))
        })
    };
    let mut formers: Vec<&Member> = own_types.keys().collect();
    formers.sort_unstable_by_key(|former| former.index());
    formers
        .into_iter()
        .filter_map(|former| {
            let (block, at) = place(*former)?;
            let constructors = own_types[former]
                .iter()
                .filter_map(|constructor| {
                    let (_, member) = place(constructor.member)?;
                    Some(Constructor {
                        member,
                        ..constructor.clone()
                    })
                })
                .collect();
            Some((Arc::clone(block), at, constructors))
        })
        .collect()
}

/// What the kernel adds to the shape of a block that a `type` nothing
/// binds was set apart in, to know it by: the name and the `public` of
/// each constructor, which the program reads it by. The label is in no
/// table, so two `type`s that differ only by it are one.
pub(crate) fn shape_key(own_types: &Map<Member, Vec<Constructor>>, former: Member) -> Vec<u8> {
    shape_key_of(own_types.get(&former).map(Vec::as_slice).unwrap_or(&[]))
}

/// What a judgement the kernel makes again on its own walk answered of a
/// block whose statements are written: positivity and the actions. The
/// count of uses notes each fault the term shows (`usage.rs`, `report`),
/// and the copies each copy that stopped (`copies.rs`, `settle`), but not
/// how a declared function crosses to C, which is the run's to judge.
/// Where one refused, the block is noted refused for a rule
/// (`Elaborated::refused_for_a_rule`). O(1).
fn judged(check: &mut Elaborator<'_>, stood: bool) -> bool {
    check.elaboration.refused_for_a_rule |= !stood;
    stood
}

/// What a proposer adds to the key of a shape (`Kernel::admit_shape`):
/// whether each constructor is `public`, and its name. Two `type`s of
/// one shape whose constructors are named or seen otherwise are two
/// blocks.
#[must_use]
pub fn shape_key_of(constructors: &[Constructor]) -> Vec<u8> {
    let mut key = Vec::new();
    for constructor in constructors {
        key.push(u8::from(constructor.public));
        match &constructor.name {
            Some(name) => {
                key.push(1);
                key.extend((name.len() as u32).to_le_bytes());
                key.extend(name.as_bytes());
            }
            None => key.push(0),
        }
    }
    key
}

/// What is said of a lemma that states a rule of computation and is
/// none (LUS2051).
fn no_rule(names: &Names, refused: &RuleRefused, place: Place) -> Diagnostic<Place> {
    let why = match refused {
        RuleRefused::NoPattern => "its left side is no call of a definition on patterns".to_owned(),
        RuleRefused::ConditionNoGoal(binder) => format!(
            "binder {} of the lemma is not named by its left side, so it is a condition, and \
             its type is no goal: no proposition, and for a rule of a goal of no class `ghost`",
            binder + 1
        ),
        RuleRefused::StatusesDisagree => "its right side is below its left side only where a \
                                          member is compared otherwise than another rule of \
                                          its file compares it, so reading the two might not end"
            .to_owned(),
        RuleRefused::MayNotEnd => "its right side is not below its left side in the order of \
                                   the rules, so reading it might not end"
            .to_owned(),
        RuleRefused::Overlaps(block, member) => {
            let other = names.entries.iter().find(|(_, named)| {
                matches!(&named.stands, Stands::Member(of, at) if Arc::ptr_eq(of, block) && at == member)
            });
            let name = other.map_or("itself", |(name, _)| name.as_str());
            format!(
                "a term that its left side and the left side of `{name}` both read is read \
                 two ways that do not convert"
            )
        }
        RuleRefused::OfJudgment => "its goal is a judgment read off a type, which an \
                                    `#[instance]` at a former states"
            .to_owned(),
        RuleRefused::DoesNotJoin => "its left side computes, by the definitions, to a value \
                                     that does not convert with its right side"
            .to_owned(),
        RuleRefused::Bound(budget) => {
            return Diagnostic::new(
                Code::BudgetPassed,
                place,
                crate::elaboration::passed("the check of the rule", *budget),
            )
            .found_by("errors.md#limits");
        }
    };
    Diagnostic::new(
        Code::LemmaIsNoRuleOfComputation,
        place,
        Message::new("{why}").with("why", Named::Text(why)),
    )
}

/// What a refusal of the kernel is reported as: a cycle of levels at
/// the place its site was written (LUS2006), a budget where the check
/// reached its bound, a defect of the compiler at the member refused
/// otherwise, and nothing where the block mentions a block refused
/// before it.
pub(crate) fn kernel_refused(
    refused: Refused,
    blamed: Option<Site>,
    places: &[Place],
    sites_made: &[(Site, luminus_kernel::Spot)],
    sites: &[Option<Site>],
) -> Option<Diagnostic<Place>> {
    let place = *match refused.member {
        Some(member) => places.get(member.index()),
        None => places.first(),
    }?;
    Some(match refused.reason {
        Wrong::NotAdmitted => return None,
        Wrong::Level => {
            // The site of the block, back to the site the walk wrote.
            let written = blamed.and_then(|site| {
                let index = sites.iter().position(|copy| *copy == Some(site))?;
                let (_, spot) = sites_made
                    .iter()
                    .find(|(written, _)| written.index() == index)?;
                Place::of_spot(*spot)
            });
            let place = written.unwrap_or(place);
            Diagnostic::new(Code::UniverseCycle, place, Message::new(""))
                .found_by("theory.md#universes")
        }
        Wrong::Bound(budget) => Diagnostic::new(
            Code::BudgetPassed,
            place,
            crate::elaboration::passed("the kernel", budget),
        )
        .found_by("errors.md#limits"),
        reason => Diagnostic::new(
            Code::KernelRefuses,
            place,
            Message::new("the kernel says: {reason}")
                .with("reason", Named::Text(format!("{reason:?}"))),
        )
        .found_by("README.md#what-is-trusted"),
    })
}

/// Says what a member is by its type, as soon as it has one: an action
/// where the type takes or gives a value used once, and none where the
/// type is of an erased function, which runs nothing. Any other member is
/// decided when the block ends.
pub(crate) fn decide_by_type(check: &mut Elaborator<'_>, member: Member, type_: Value) {
    let decided = match check.acts_by_type(type_) {
        Ok(true) => Some(true),
        Ok(false) => match check.telescope(type_) {
            Ok(telescope) if telescope.kind() == Some(Kind::Erased) => Some(false),
            _ => None,
        },
        Err(_) => None,
    };
    if let Some(decided) = decided {
        let acts = match decided {
            // An action by its type alone has a reason of its own.
            true => Acts::Yes {
                rank: std::num::NonZeroU32::MIN,
            },
            false => Acts::No,
        };
        check.writer_mut().set_acts(member, acts);
    }
}

/// A forward declaration with no definition is an error, and its name is
/// assumed at its type. Answers whether there was none.
fn undefined(check: &mut Elaborator<'_>) -> bool {
    let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
    let mut left: Vec<(Member, u32)> = run
        .own
        .values()
        .filter(|own| !own.defined)
        .filter_map(|own| Some((own.member?, own.statement)))
        .collect();
    left.sort_unstable();
    for &(member, _) in &left {
        writer.keep_declared(member);
        run.logs.diagnostics.push(Diagnostic::new(
            Code::DeclarationWithoutDefinition,
            run.places[member.index()],
            Message::new(""),
        ));
    }
    left.is_empty()
}

/// A new member, at the place its errors are reported.
pub(crate) fn reserve(check: &mut Elaborator<'_>, at: At) -> Member {
    let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
    let place = run.place(at);
    run.places.push(place);
    writer.reserve()
}

/// Refuses a name that the file or the block already defines.
fn new_name<'s>(check: &mut Elaborator<'s>, name: Token) -> Elab<&'s str> {
    let run = &mut check.elaboration;
    let written = run.statement.token_text(name);
    let now = run.statement_index;
    let earlier = run.own.contains_key(written)
        || run
            .names
            .entries
            .get(written)
            .is_some_and(|named| named.statement < now);
    if earlier {
        return Err(run.error_found_by(
            Code::NameDefinedTwice,
            "syntax.md#definitions",
            at_token(name),
            Message::new("`{name}` is defined before")
                .with("name", Named::Text(written.to_owned())),
        ));
    }
    Ok(written)
}

fn statement<'s>(check: &mut Elaborator<'s>, exports: &mut Vec<Export>) -> Elab<()> {
    let first = crate::elaboration::unknowns(check).len();
    let run = &check.elaboration;
    let (statement, index) = (run.statement, run.statement_index);
    let export = |name: &str, public: bool, member: Option<Member>| Export {
        name: name.to_owned(),
        statement: index,
        public,
        gives: Gives::Own(member),
    };
    match statement.statement(statement.root()) {
        StatementForm::Binding { pattern, value, .. } => {
            module_pattern(check, exports, pattern, value)
        }
        StatementForm::Definition {
            name,
            public,
            declared_type: None,
            value,
            ..
        } if !check
            .elaboration
            .own
            .contains_key(statement.token_text(name))
            && let Some(stands) = stands_for(check, value)? =>
        {
            // The name is the module, or the field of a module, that the
            // path ends in.
            let written = new_name(check, name)?;
            exports.push(Export {
                name: written.to_owned(),
                statement: index,
                public,
                gives: Gives::Alias(stands.clone()),
            });
            Ok(())
        }
        StatementForm::Declaration {
            name,
            public,
            declared_type,
        } => {
            let written = new_name(check, name)?;
            let reserved = reserve(check, at_token(name));
            let declared = signature(check, reserved, declared_type, first);
            let member = match &declared {
                Ok((typed, type_)) => {
                    check.writer_mut().declare(reserved, typed);
                    decide_by_type(check, reserved, *type_);
                    Some(reserved)
                }
                Err(_) => {
                    check.writer_mut().failed(reserved);
                    None
                }
            };
            check.elaboration.own.insert(
                written,
                Own {
                    statement: index,
                    member,
                    defined: member.is_none(),
                },
            );
            exports.push(export(written, public, member));
            untyped(check, written, declared.map(|_| ()))
        }
        StatementForm::External {
            attributes,
            name,
            public,
            declared_type,
            symbol,
        } => {
            let attributes =
                crate::attributes::read(check, attributes, crate::attributes::Target::External);
            let written = new_name(check, name)?;
            let Ok(attributes) = attributes else {
                // It failed and left no type: its name is bound to nothing.
                exports.push(export(written, public, None));
                return attributes.map(|_| ());
            };
            // A mark before the type says how the name holds the value.
            let (mark, constant, unmarked) = crate::constructors::marked_type(check, declared_type);
            if constant {
                return Err(check.elaboration.error_found_by(
                    Code::MarkDoesNotFit,
                    "values.md#constants-and-keys",
                    crate::elaboration::node(declared_type),
                    Message::new("a declared value is no key: `constant` stands at the head of the type of a binder or of a result"),
                ));
            }
            let declared = declared(check, unmarked, first, None).and_then(|(typed, type_)| {
                let what = top_level_class(check, type_, true, mark, declared_type)?;
                let stated = crate::attributes::placed(check, &attributes, (&what, Some(type_)))?;
                Ok((typed, type_, stated))
            });
            let member = declared.as_ref().ok().map(|(typed, _, polarities)| {
                let member = reserve(check, at_token(name));
                let variadic = crate::signatures::variadic_place(check, unmarked);
                check
                    .writer_mut()
                    .external(member, typed, mark, variadic, *polarities);
                (member, variadic)
            });
            if let (Some((member, variadic)), Ok((_, type_, _))) = (member, &declared) {
                crate::crossing::declared(
                    check,
                    (member, name, symbol),
                    unmarked,
                    *type_,
                    variadic,
                )?;
            }
            let member = member.map(|(member, _)| member);
            let declared = declared.and_then(|(_, type_, _)| match (&attributes.log, member) {
                (Some((node, logs)), Some(member)) => {
                    crate::log_entries::declared(check, (*node, logs), (member, type_), first)
                }
                _ => Ok(()),
            });
            let declared = declared.and_then(|()| state_role(check, attributes.role, member));
            let declared = state_instance(check, attributes.instance, name, member, declared);
            exports.push(export(written, public, member));
            untyped(check, written, declared)
        }
        StatementForm::Definition {
            attributes,
            name,
            public,
            declared_type,
            value,
        } => {
            let written = statement.token_text(name);
            let ahead = check
                .elaboration
                .own
                .get(written)
                .copied()
                .filter(|own| !own.defined);
            let (class, form) = match marking(statement, value) {
                Marking::Type(class, operand) => (Some(class), operand),
                _ => (None, value),
            };
            let is_type = matches!(statement.expression(form), Expression::Type { .. });
            let target = crate::attributes::Target::definition(statement, value);
            let attributes = match crate::attributes::read(check, attributes, target) {
                Ok(attributes) => attributes,
                Err(stop) if ahead.is_some() => return Err(stop),
                Err(stop) => {
                    // It failed and left no type: its name is bound to
                    // nothing.
                    let written = new_name(check, name)?;
                    check.elaboration.own.insert(
                        written,
                        Own {
                            statement: index,
                            member: None,
                            defined: true,
                        },
                    );
                    exports.push(export(written, public, None));
                    return Err(stop);
                }
            };
            let tag = attributes.tag;
            if let Some(ahead) = ahead {
                // The export is that of the declaration, and the name is
                // `public` where either says so.
                let member = ahead
                    .member
                    .expect("a declaration with a type waits for its body");
                if let Some(export) = exports.iter_mut().find(|export| export.name == written) {
                    export.public |= public;
                }
                check
                    .elaboration
                    .own
                    .get_mut(written)
                    .expect("the declaration is there")
                    .defined = true;
                if !is_type {
                    if let Some(written_type) = declared_type
                        && let Err(stop) = declaration_converts(check, member, written_type, first)
                    {
                        check.writer_mut().keep_declared(member);
                        return Err(stop);
                    }
                    return define_ahead(check, member, value, first).and_then(|declared| {
                        crate::attributes::placed(check, &attributes, (&declared, None)).map(|_| ())
                    });
                }
                if let Some(declared_type) = declared_type {
                    return Err(not_built(
                        check,
                        declared_type,
                        "a declared type on a `type`",
                        "syntax.md#inductive-types",
                    ));
                }
                // A `type` declared ahead is the member its declaration
                // made, so what mentioned it before mentions the type.
                let mut constructors = Vec::new();
                let outcome = type_definition(
                    check,
                    (name, class, form, tag),
                    first,
                    &mut constructors,
                    Some(member),
                );
                if outcome.is_err() {
                    check.writer_mut().keep_declared(member);
                }
                return untyped(check, written, outcome);
            }
            let written = new_name(check, name)?;
            if is_type {
                if let Some(declared_type) = declared_type {
                    return Err(not_built(
                        check,
                        declared_type,
                        "a declared type on a `type`",
                        "syntax.md#inductive-types",
                    ));
                }
                let mut constructors = Vec::new();
                let outcome = type_definition(
                    check,
                    (name, class, form, tag),
                    first,
                    &mut constructors,
                    None,
                );
                let member = check.elaboration.of_statement.self_type;
                let outcome = outcome.and_then(|()| match (&attributes.log, member) {
                    (Some((node, logs)), Some(member)) => {
                        let type_ = crate::log_entries::former_type(check, member)?;
                        crate::log_entries::declared(check, (*node, logs), (member, type_), first)
                    }
                    _ => Ok(()),
                });
                let outcome = outcome.and_then(|()| state_role(check, attributes.role, member));
                check.elaboration.own.insert(
                    written,
                    Own {
                        statement: index,
                        member,
                        defined: true,
                    },
                );
                exports.push(export(written, public, member));
                return untyped(check, written, outcome);
            }
            let mut member = None;
            let outcome = definition(check, name, declared_type, value, first, &mut member)
                .and_then(|declared| {
                    crate::attributes::placed(check, &attributes, (&declared, None)).map(|_| ())
                });
            if let (Ok(()), Some(member), Some(role)) = (&outcome, member, attributes.role) {
                check.elaboration.logs.known_owed.push((role, member));
            }
            if let (Err(_), Some(member)) = (&outcome, member) {
                // It keeps its declared type, and is assumed.
                check.writer_mut().keep_declared(member);
            }
            let outcome = state_instance(check, attributes.instance, name, member, outcome);
            check.elaboration.own.insert(
                written,
                Own {
                    statement: index,
                    member,
                    defined: true,
                },
            );
            exports.push(export(written, public, member));
            untyped(check, written, outcome)
        }
        _ => Err(not_built(
            check,
            statement.root(),
            "this statement at the top of a file",
            "syntax.md#definitions",
        )),
    }
}

/// A pattern on a module at the top level: each entry binds a name of
/// the file to the field of that name, `name = other` binding `other`,
/// and `public` before an entry exports the name the file binds
/// (`language/syntax.md`, Modules and visibility). An entry that names
/// no `public` field binds its name to nothing, so that what mentions it
/// is not checked.
fn module_pattern<'s>(
    check: &mut Elaborator<'s>,
    exports: &mut Vec<Export>,
    pattern: Node,
    value: Node,
) -> Elab<()> {
    let run = &check.elaboration;
    let (statement, index) = (run.statement, run.statement_index);
    let no_module = |check: &mut Elaborator<'s>| {
        check.elaboration.error_found_by(
            Code::StatementNotAllowedHere,
            "syntax.md#modules-and-visibility",
            at_node(value),
            Message::new("bind a module, or take the value apart inside a body"),
        )
    };
    let luminus_syntax::Pattern::Tuple { fields } = statement.pattern(pattern) else {
        return Err(no_module(check));
    };
    let Some(Stands::Module(module)) = stands_for(check, value)? else {
        return Err(no_module(check));
    };
    let mut outcome = Ok(());
    for entry in fields {
        let entry = statement.entry(entry);
        let luminus_syntax::Pattern::Name(bound) = statement.pattern(entry.value) else {
            outcome = Err(check.elaboration.error_found_by(
                Code::StatementNotAllowedHere,
                "syntax.md#modules-and-visibility",
                at_node(entry.value),
                Message::new("an entry of a pattern on a module is `name` or `name = other`"),
            ));
            continue;
        };
        let field = entry.name.unwrap_or(bound);
        let twice = exports
            .iter()
            .any(|export| export.statement == index && export.name == statement.token_text(bound));
        let written = match new_name(check, bound) {
            Ok(_) if twice => {
                outcome = Err(check.elaboration.error_found_by(
                    Code::NameDefinedTwice,
                    "syntax.md#modules-and-visibility",
                    at_token(bound),
                    Message::new("`{name}` is bound twice by this pattern")
                        .with("name", Named::Text(statement.token_text(bound).to_owned())),
                ));
                continue;
            }
            Ok(written) => written,
            Err(stop) => {
                outcome = Err(stop);
                continue;
            }
        };
        let run = &mut check.elaboration;
        let stands = match run.field(module, statement.token_text(field)) {
            (Found::Public, Some(stands)) => stands.clone(),
            (found, _) => {
                outcome = Err(no_field(run, module, field, found));
                Stands::Failed(Failure {
                    module: Arc::from(run.names.header.name.as_str()),
                    statement: index,
                })
            }
        };
        exports.push(Export {
            name: written.to_owned(),
            statement: index,
            public: entry.public,
            gives: Gives::Alias(stands),
        });
    }
    outcome
}

/// States, of each member a statement declared, whether it gives a proof
/// at any arguments: the result of its type is known to be a proposition.
/// `declared` is how many members the block had before the statement.
/// States the `budget(n)` of the statement on what it declared from
/// `declared` on and on the member it defined, which the kernel reads.
fn state_budget(check: &mut Elaborator<'_>, declared: usize) {
    let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
    let Some(budget) = run.of_statement.budget else {
        return;
    };
    let members: Vec<Member> = writer
        .members()
        .skip(declared)
        .take(run.places.len() - declared)
        .collect();
    for member in members.into_iter().chain(run.of_statement.defining) {
        writer.state_budget(member, budget);
    }
}

fn state_proofs(check: &mut Elaborator<'_>, declared: usize) {
    for index in declared..check.elaboration.places.len() {
        let member = check
            .writer()
            .members()
            .nth(index)
            .expect("each place is of a member");
        let Some(declaration) = check.writer().declaration(member) else {
            continue;
        };
        let Ok(type_) = check.evaluate(declaration.type_(), luminus_kernel::Environment::EMPTY)
        else {
            continue;
        };
        if matches!(check.class_of(type_), Ok(class) if class.proposition) {
            check.writer_mut().state_gives_proof(member, true);
        }
    }
}

/// How the backend's table lays out a declared former of the library,
/// and what it is to the rules of a record in a cell
/// (`language/compilation.md`, Layout; `language/memory.md`).
fn laid_out_former(name: Role) -> Known {
    use luminus_terms::Table;
    let table = match name {
        Role::Byte => Some(Table::Byte),
        Role::Pointer | Role::Thread => Some(Table::Address),
        Role::Array => Some(Table::Array),
        Role::Unaligned => Some(Table::Unaligned),
        Role::Float => Some(Table::Float),
        _ => None,
    };
    let memory = match name {
        Role::Pointer => Some(luminus_terms::Memory::Pointer),
        Role::Access => Some(luminus_terms::Memory::Access),
        Role::Shell => Some(luminus_terms::Memory::Shell),
        _ => None,
    };
    Known::Former {
        table,
        memory,
        cells: None,
    }
}

/// The member `fraction` of the fraction type a name of it is of.
fn fraction_of(name: Role) -> Role {
    match name {
        Role::RationalBottomIsPositive
        | Role::RationalFractionKeepsRatio
        | Role::RationalsOfEqualCrossProductsAreEqual
        | Role::RationalSum
        | Role::RationalProduct
        | Role::RationalNegation
        | Role::RationalDifference
        | Role::RationalDivided
        | Role::RationalInverse
        | Role::RationalLess
        | Role::RationalLessOrEqual => Role::RationalFraction,
        _ => Role::PartFraction,
    }
}

/// Puts a declaration written `#[instance]` in the table of instances at
/// its slot (`language/tokens.md`, The table of instances), whether its
/// definition stood or failed: a failed one keeps its declared type, and
/// is assumed there, so no other instance takes its place. The slot is
/// read off the result of its type, past the binders of a function type:
/// a trait at a type whose head is a declared former, LUS1015 otherwise.
/// The declaration stands in the module of the trait or of the former,
/// LUS1015 otherwise, and a second one at a slot is LUS1007. One whose
/// type failed has no slot and is kept by its name: a hole that finds no
/// instance rests on it (`operators.rs`, `Elaboration::instance`).
///
/// Time: the binders of the type, and three lookups.
fn state_instance(
    check: &mut Elaborator<'_>,
    attribute: Option<Node>,
    name: luminus_syntax::Token,
    member: Option<Member>,
    outcome: Elab<()>,
) -> Elab<()> {
    let Some(node) = attribute else {
        return outcome;
    };
    let Some(member) = member else {
        let run = &mut check.elaboration;
        let written = run.statement.token_text(name);
        let statement = run.statement_index;
        run.instances_failed.push((written, statement));
        return outcome;
    };
    let does_not_fit = |check: &mut Elaborator<'_>, text: &'static str| {
        check.elaboration.error_found_by(
            Code::AttributeDoesNotFit,
            "tokens.md#traits-and-instances",
            at_node(node),
            Message::new(text),
        )
    };
    let declared = check.declared_type_of(luminus_terms::Target::Own(member))?;
    // Read past the binders of each function type to the judgment or the
    // trait it gives.
    let read = check.goal_head(
        declared,
        &mut |check, function| {
            let mut telescope = check.telescope(function)?;
            for _ in 0..telescope.count() {
                check.bind(&mut telescope)?;
            }
            Ok::<_, crate::elaboration::Stop>(Some(check.result(&telescope)?))
        },
        &mut |check, head| Ok(check.judgment_at(head)?),
    )?;
    let type_ = match read {
        luminus_kernel::GoalHead::Stopped(_, at_judgment) => at_judgment,
        luminus_kernel::GoalHead::Result(result) => result,
        luminus_kernel::GoalHead::Waits(_) => declared,
    };
    let slot = match crate::operators::slot_of(check, type_) {
        Ok(Some(slot)) => slot,
        Ok(None) | Err(luminus_kernel::Refusal::Stuck(_)) => {
            return Err(does_not_fit(
                check,
                "`instance` stands before a definition or an `external` whose type is a trait at a type whose head is a declared former",
            ));
        }
        Err(luminus_kernel::Refusal::Wrong(wrong) | luminus_kernel::Refusal::Differs(wrong, _)) => {
            return Err(wrong.into());
        }
    };
    let names = check.elaboration.names;
    let own = |address: usize| address == 0 || names.holds(address);
    if !own(slot.0.0) && !own(slot.1.0) {
        return Err(does_not_fit(
            check,
            "an instance is declared in the module of its trait or in the module of its former",
        ));
    }
    let run = &check.elaboration;
    if run.instances_in_work.iter().any(|(at, _)| *at == slot)
        || names.instances.contains_key(&slot)
    {
        return Err(check.elaboration.error_found_by(
            Code::NameDefinedTwice,
            "tokens.md#traits-and-instances",
            at_node(node),
            Message::new("this module declares the instance of this trait at this former twice"),
        ));
    }
    // An instance the kernel reads is stated so, and the kernel checks
    // it: of a judgment (`Known::Instance`), which the walk of a type asks
    // by the former (`Check::instance_at`), and of `View`
    // (`Known::ViewOf`), which the row of `Equal` asks by the former.
    let ((trait_block, trait_member), (former_block, former_member)) = slot;
    let trait_ = trait_known(check, trait_block, trait_member);
    let judgment = trait_.and_then(luminus_terms::Judgment::instanced_by);
    if (judgment.is_some() || trait_ == Some(Known::View)) && check.writer().known(member).is_none()
    {
        let mut target = |address: usize, member: Member| -> Elab<luminus_terms::Target> {
            Ok(match address {
                0 => luminus_terms::Target::Own(member),
                address => {
                    let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
                    let Some(block) = run.block_at(address) else {
                        return Err(luminus_kernel::Wrong::Malformed.into());
                    };
                    writer.import(block, member)
                }
            })
        };
        let former = target(former_block, former_member)?;
        let known = match judgment {
            Some(judgment) => Known::Instance { judgment, former },
            None => Known::ViewOf {
                view: target(trait_block, trait_member)?,
                former,
            },
        };
        check.writer_mut().state_known(member, Some(known));
        if check.stated_known(member).is_err() {
            check.writer_mut().state_known(member, None);
            return Err(does_not_fit(
                check,
                "this instance does not have the shape the kernel reads it by",
            ));
        }
    }
    check.elaboration.instances_in_work.push((slot, member));
    outcome
}

/// The name the rules know a member to be, of the block in work where
/// its address is zero.
fn trait_known(
    check: &mut Elaborator<'_>,
    address: usize,
    member: Member,
) -> Option<luminus_terms::Known> {
    use luminus_terms::Read as _;
    match address {
        0 => check.writer().known(member),
        address => {
            let block = std::sync::Arc::clone(check.elaboration.block_at(address)?);
            check.elaboration.parts_read.borrow_mut().push(ReadOf {
                block: std::sync::Arc::clone(&block),
                member,
                part: luminus_kernel::Part::Kind,
            });
            block.known(member)
        }
    }
}

/// States what the rules know of a member that plays a role
/// (`#[role(name)]`, `language/library.md`, Roles), where its role is one
/// a rule of the kernel reads (`luminus_kernel`, `known.rs`), and checks
/// the shape: a shape the rule does not read is LUS1015 at the attribute,
/// and a role it names beside itself that the run does not have is
/// LUS1004 there. A role with an expected type is checked against it as
/// well (`roles.rs`, `fits_expected`).
fn state_role(
    check: &mut Elaborator<'_>,
    role: Option<(Role, Node)>,
    member: Option<Member>,
) -> Elab<()> {
    let (Some((name, node)), Some(member)) = (role, member) else {
        return Ok(());
    };
    // A role the member names beside itself, where the run has it.
    let mut missing = None;
    let mut companion = |name: Role| {
        let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
        let found = run.role(name);
        if found.is_none() {
            missing.get_or_insert(name);
        }
        let (block, member) = found?;
        Some(writer.import(block, member))
    };
    // An operation of the system `of`.
    let operation = |operation, of: Option<luminus_terms::Target>| {
        of.map(|of| Known::Operation { operation, of })
    };
    let known = match name {
        Role::Unit => Some(Known::Unit),
        Role::Empty => Some(Known::Empty),
        Role::Equivalent => Some(Known::Equivalent),
        Role::Objective => Some(Known::Judged(luminus_terms::Judgment::Objective)),
        Role::Splits => Some(Known::Judged(luminus_terms::Judgment::Splits)),
        Role::Fractional => Some(Known::Fractional),
        Role::Divisible => Some(Known::Divisible),
        Role::Shelled => Some(Known::Shelled),
        Role::Capturable => Some(Known::Judged(luminus_terms::Judgment::Capturable)),
        Role::NoSize => Some(Known::Judged(luminus_terms::Judgment::NoSize)),
        Role::Plain => Some(Known::Judged(luminus_terms::Judgment::Plain)),
        Role::NoMask => Some(Known::Judged(luminus_terms::Judgment::NoMask)),
        Role::OneValue => Some(Known::Judged(luminus_terms::Judgment::OneValue)),
        Role::View => Some(Known::View),
        Role::Depth => companion(Role::Natural).map(|natural| Known::Depth { natural }),
        Role::Nodes => companion(Role::Natural).map(|natural| Known::Nodes { natural }),
        Role::Array => {
            companion(Role::List)
                .zip(companion(Role::Content))
                .map(|(list, content)| Known::Former {
                    table: Some(luminus_terms::Table::Array),
                    memory: None,
                    cells: Some([list, content]),
                })
        }
        Role::Thread
        | Role::Shell
        | Role::Access
        | Role::Pointer
        | Role::Byte
        | Role::Unaligned
        | Role::Float => Some(laid_out_former(name)),
        Role::Vector => companion(Role::LaneCount).map(|count| Known::Former {
            table: Some(luminus_terms::Table::Vector { count }),
            memory: None,
            cells: None,
        }),
        Role::Lane => Some(Known::Lane),
        Role::Splat | Role::Insert => Some(Known::VectorLiteral),
        Role::LayoutOf => Some(Known::Layout),
        Role::Rep => companion(Role::LayoutOf).map(|layout| Known::Rep { layout }),
        Role::RepCells | Role::FixedIntegerBytes | Role::AddressRep => {
            let word = match name {
                Role::RepCells => luminus_terms::RepWord::Cells,
                Role::FixedIntegerBytes => luminus_terms::RepWord::Integer,
                _ => luminus_terms::RepWord::Address,
            };
            companion(Role::Rep).map(|rep| Known::RepWord { word, rep })
        }
        Role::Allocate => Some(Known::Allocates),
        Role::Opened => Some(Known::Opened),
        Role::Fence
        | Role::Load
        | Role::Store
        | Role::CompareExchange
        | Role::ReadModifyWrite
        | Role::RiseLoad
        | Role::RiseStore => Some(Known::Instruction(Instruction::Atomic)),
        Role::SequentialLoad
        | Role::SequentialStore
        | Role::SequentialCompareExchange
        | Role::SequentialReadModifyWrite => {
            Some(Known::Instruction(Instruction::Sequential { at: 0 }))
        }
        Role::FixedIntegerSum
        | Role::FixedIntegerDifference
        | Role::FixedIntegerProduct
        | Role::FixedIntegerQuotient
        | Role::FixedIntegerRemainder
        | Role::DecideFixedIntegerLess
        | Role::DecideFixedIntegerLessOrEqual
        | Role::DecideFixedIntegerEqual
        | Role::DecideFixedIntegerNotEqual
        | Role::FloatSum
        | Role::FloatDifference
        | Role::FloatProduct
        | Role::FloatQuotient
        | Role::AddressOf
        | Role::DecideAddressEqual
        | Role::DecideAddressNotEqual => Some(Known::Instruction(Instruction::Value)),
        Role::TextAddress | Role::ConstantAddress => Some(Known::StaticAddress),
        Role::AtOffset => Some(Known::AtOffset),
        Role::Retype => Some(Known::Retype),
        Role::Outer => Some(Known::Outer),
        Role::Pack | Role::Unpack => companion(Role::Unaligned).map(|unaligned| Known::Packing {
            packs: name == Role::Pack,
            unaligned,
        }),
        Role::BitsOf => companion(Role::Natural).map(|of| Known::NumberOf {
            number: NumberOf::Bits,
            of,
        }),
        Role::FromBits => companion(Role::BitsOf).map(|bits_of| Known::FromBits { bits_of }),
        Role::Natural => Some(Known::Natural),
        Role::List => Some(Known::List),
        Role::Content => Some(Known::Content),
        Role::ArrayLength => Some(Known::ArrayLength),
        Role::Replicate => Some(Known::Replicate),
        Role::Frame => Some(Known::Frame),
        Role::EndCell => Some(Known::EndCell),
        Role::Held | Role::HeldBounded => Some(Known::Held),
        Role::Sign => Some(Known::Sign),
        Role::Width => Some(Known::Width),
        Role::Part => Some(Known::Part),
        Role::Rational => Some(Known::Rational),
        // A fraction type: its member `fraction`, then what names it.
        Role::PartFraction | Role::RationalFraction => {
            let signed = name == Role::RationalFraction;
            let (of, top, bottom) = if signed {
                (Role::Rational, Role::RationalTop, Role::RationalBottom)
            } else {
                (Role::Part, Role::PartTop, Role::PartBottom)
            };
            companion(of)
                .zip(companion(top))
                .zip(companion(bottom))
                .map(|((of, top), bottom)| Known::Fraction {
                    of,
                    top,
                    bottom,
                    signed,
                })
        }
        Role::PartTopIsPositive => companion(Role::PartFraction).map(|of| Known::FractionLaw {
            law: luminus_terms::FractionLaw::TopPositive,
            of,
        }),
        Role::PartBottomIsPositive | Role::RationalBottomIsPositive => companion(fraction_of(name))
            .map(|of| Known::FractionLaw {
                law: luminus_terms::FractionLaw::BottomPositive,
                of,
            }),
        Role::PartFractionKeepsRatio | Role::RationalFractionKeepsRatio => {
            companion(fraction_of(name)).map(|of| Known::FractionLaw {
                law: luminus_terms::FractionLaw::KeepsRatio {
                    above: name == Role::PartFractionKeepsRatio,
                },
                of,
            })
        }
        Role::PartsOfEqualCrossProductsAreEqual | Role::RationalsOfEqualCrossProductsAreEqual => {
            companion(fraction_of(name)).map(|of| Known::FractionLaw {
                law: luminus_terms::FractionLaw::OneSpelling,
                of,
            })
        }
        Role::PartSum | Role::RationalSum => {
            operation(Operation::Sum, companion(fraction_of(name)))
        }
        Role::PartHalf => operation(Operation::Half, companion(fraction_of(name))),
        Role::PartRest => operation(Operation::Difference, companion(fraction_of(name))),
        Role::PartQuotient | Role::RationalDivided => {
            operation(Operation::Quotient, companion(fraction_of(name)))
        }
        Role::PartInverse | Role::RationalInverse => {
            operation(Operation::Inverse, companion(fraction_of(name)))
        }
        Role::RationalNegation => operation(Operation::Negation, companion(fraction_of(name))),
        Role::RationalDifference => operation(Operation::Difference, companion(fraction_of(name))),
        Role::PartProduct | Role::RationalProduct => {
            let sum = if name == Role::PartProduct {
                Role::PartSum
            } else {
                Role::RationalSum
            };
            let of = companion(fraction_of(name));
            let sum = companion(sum);
            sum.and_then(|sum| operation(Operation::Product { sum }, of))
        }
        Role::PartLess | Role::RationalLess => {
            operation(Operation::Less, companion(fraction_of(name)))
        }
        Role::PartLessOrEqual | Role::RationalLessOrEqual | Role::IntegerLessOrEqual => {
            let of = if name == Role::IntegerLessOrEqual {
                companion(Role::Integer)
            } else {
                companion(fraction_of(name))
            };
            let (unit, empty) = (companion(Role::Unit), companion(Role::Empty));
            unit.zip(empty)
                .and_then(|(unit, empty)| operation(Operation::LessOrEqual { unit, empty }, of))
        }
        Role::NaturalSum => operation(Operation::Sum, companion(Role::Natural)),
        Role::TruncatedDifference => operation(Operation::Difference, companion(Role::Natural)),
        Role::Half => operation(Operation::Half, companion(Role::Natural)),
        Role::QuotientCount => operation(Operation::QuotientCount, companion(Role::Natural)),
        Role::RemainderCount => operation(Operation::RemainderCount, companion(Role::Natural)),
        Role::Equal => companion(Role::Unit)
            .zip(companion(Role::Empty))
            .map(|(unit, empty)| Known::Equal { unit, empty }),
        Role::Quotient => {
            companion(Role::Equivalent).map(|equivalent| Known::Quotient { equivalent })
        }
        Role::Computes => companion(Role::Equal).map(|equal| Known::Computes { equal }),
        Role::Gives => Some(Known::Gives),
        Role::Integer => companion(Role::Natural).map(|natural| Known::Integer { natural }),
        Role::FixedInteger => companion(Role::Sign)
            .zip(companion(Role::Width))
            .map(|(sign, width)| Known::FixedInteger { sign, width }),
        Role::NaturalProduct | Role::PowerOfTwo | Role::IntegerProduct => {
            let (of, sum) = if name == Role::IntegerProduct {
                (Role::Integer, Role::IntegerSum)
            } else {
                (Role::Natural, Role::NaturalSum)
            };
            let (of, sum) = (companion(of), companion(sum));
            sum.and_then(|sum| {
                let made = if name == Role::PowerOfTwo {
                    Operation::PowerOfTwo { sum }
                } else {
                    Operation::Product { sum }
                };
                operation(made, of)
            })
        }
        Role::NaturalLessOrEqual => {
            let (of, unit, empty) = (
                companion(Role::Natural),
                companion(Role::Unit),
                companion(Role::Empty),
            );
            unit.zip(empty)
                .and_then(|(unit, empty)| operation(Operation::LessOrEqual { unit, empty }, of))
        }
        Role::SignedDifference => {
            let (of, integer) = (companion(Role::Natural), companion(Role::Integer));
            integer.and_then(|integer| operation(Operation::SignedDifference { integer }, of))
        }
        Role::NaturalOf | Role::IntegerOf => {
            let (of, fixed) = if name == Role::NaturalOf {
                (companion(Role::Natural), companion(Role::FixedInteger))
            } else {
                (companion(Role::Integer), companion(Role::FixedInteger))
            };
            of.zip(fixed).map(|(of, fixed)| Known::NumberOf {
                number: if name == Role::NaturalOf {
                    NumberOf::Natural { fixed }
                } else {
                    NumberOf::Integer { fixed }
                },
                of,
            })
        }
        Role::IntegerNegation => operation(Operation::Negation, companion(Role::Integer)),
        Role::IntegerSum => operation(Operation::Sum, companion(Role::Integer)),
        Role::NaturalTotalQuotient => operation(Operation::Quotient, companion(Role::Natural)),
        Role::NaturalTotalRemainder => operation(Operation::Remainder, companion(Role::Natural)),
        Role::IntegerTotalQuotient => operation(Operation::Quotient, companion(Role::Integer)),
        Role::IntegerTotalRemainder => operation(Operation::Remainder, companion(Role::Integer)),
        Role::FlooredQuotient => operation(Operation::FlooredQuotient, companion(Role::Integer)),
        Role::Modulo => operation(Operation::Modulo, companion(Role::Integer)),
        Role::IntegerMinimum => operation(Operation::Minimum, companion(Role::Integer)),
        Role::IntegerMaximum => operation(Operation::Maximum, companion(Role::Integer)),
        // Names the compiler reads, that no rule of the kernel knows.
        Role::ViewEqual
        | Role::ViewDiffer
        | Role::ViewNotDiffer
        | Role::ViewInRange
        | Role::ViewInjective
        | Role::Symmetry
        | Role::Transitivity
        | Role::Congruence
        | Role::Not
        | Role::Decision
        | Role::DecideNot
        | Role::NaturalFirstPairsAreAccessible
        | Role::Lexicographic
        | Role::PartTop
        | Role::PartBottom
        | Role::RationalTop
        | Role::RationalBottom
        | Role::DecidePartLess
        | Role::DecidePartLessOrEqual
        | Role::DecidePartEqual
        | Role::Accessible
        | Role::EveryNaturalIsAccessible
        | Role::Length
        | Role::Append
        | Role::Take
        | Role::Drop
        | Role::Update
        | Role::Contents
        | Role::ContentAt
        | Role::FrameCell
        | Role::Forgettable
        | Role::Sliceable
        | Role::Reinterpretable
        | Role::EqualContentsGiveEqualArrays
        | Role::Freezable
        | Role::Kept
        | Role::CellsAsArray
        | Role::ToBytes
        | Role::Text
        | Role::TextOf
        | Role::TextFrozen
        | Role::ConstantFrozen
        | Role::ReadAt
        | Role::MoveOutAt
        | Role::WriteAt
        | Role::IndexOf
        | Role::AtCell
        | Role::FilledCells
        | Role::Solid
        | Role::PrependKeepsCellsFilled
        | Role::ValueWithoutArrayIsFilled
        | Role::Convert
        | Role::Absurd
        | Role::FloatLiteral
        | Role::Valid
        | Role::Bounded
        | Role::BytesOf
        | Role::Number
        | Role::Piece
        | Role::AddressAs
        | Role::FromNumbers
        | Role::Numbers
        | Role::Whole
        | Role::NumbersAtReadAsInteger
        | Role::NumberAt
        | Role::NumberAtReadsAsByte
        | Role::SizeOf
        | Role::NaturalDifference
        | Role::NaturalQuotient
        | Role::NaturalRemainder
        | Role::NaturalLess
        | Role::IntegerDifference
        | Role::IntegerQuotient
        | Role::IntegerRemainder
        | Role::IntegerLess
        | Role::FixedIntegerMinimum
        | Role::FixedIntegerMaximum
        | Role::FixedIntegerLess
        | Role::FixedIntegerLessOrEqual
        | Role::DecideNaturalLess
        | Role::DecideNaturalLessOrEqual
        | Role::DecideNaturalEqual
        | Role::DecideIntegerLess
        | Role::DecideIntegerLessOrEqual
        | Role::DecideIntegerEqual
        | Role::Full
        | Role::Filled
        | Role::Read
        | Role::MoveOut
        | Role::Write
        | Role::Before
        | Role::BeforeOrSame
        | Role::Same
        | Role::DecideBefore
        | Role::DecideBeforeOrSame
        | Role::DecideSame
        | Role::DecideNotSame
        | Role::Order
        | Role::DecidableOrder
        | Role::DecidableEquality
        | Role::Addition
        | Role::Monoid
        | Role::Subtraction
        | Role::Multiplication
        | Role::Division
        | Role::Remainder
        | Role::Less
        | Role::LessOrEqual
        | Role::Minimum
        | Role::Maximum
        | Role::SumOf
        | Role::DifferenceOf
        | Role::ProductOf
        | Role::QuotientOf
        | Role::RemainderOf
        | Role::NamedPiece
        | Role::Frozen
        | Role::Option
        | Role::Effects
        | Role::Event
        | Role::Exited
        | Role::LaneCount
        | Role::Bool
        | Role::Precision
        | Role::Layout
        | Role::Scalar
        | Role::TokenBounded
        | Role::TokensApart
        | Role::TokensAgree
        | Role::BelowFrozen
        | Role::Placed
        | Role::Result => None,
    };
    if let Some(missing) = missing {
        return Err(crate::roles::not_played(check, name, missing, node));
    }
    // A role is checked by each reader it has: the rule of the kernel
    // that reads it, and the type the elaborator writes it at, written
    // beside its variant (`roles.rs`). A rule of the kernel may read less
    // than a call is written by: an instruction is read by its kind alone.
    debug_assert!(
        known.is_some() || name.expected().is_some() || crate::roles::reads_constructors(name),
        "the role `{}` has neither a rule of the kernel, an expected type nor constructors read by place",
        name.name()
    );
    if known.is_some() {
        check.writer_mut().state_known(member, known);
        if check.stated_known(member).is_err() {
            check.writer_mut().state_known(member, None);
            return Err(check.elaboration.error_found_by(
                Code::AttributeDoesNotFit,
                "library.md#roles",
                at_node(node),
                Message::new(
                    "this declaration does not have the shape the role `{role}` is read by",
                )
                .with("role", Named::Text(name.name().to_owned())),
            ));
        }
    }
    if let Err(stop) = crate::roles::fits_expected(check, name, member, node) {
        check.writer_mut().state_known(member, None);
        return Err(stop);
    }
    check.elaboration.roles_in_work.push((name, member));
    Ok(())
}

/// Lists a definition that failed for a name with no type as not checked.
fn untyped(check: &mut Elaborator<'_>, name: &str, outcome: Elab<()>) -> Elab<()> {
    crate::roles::rows_told(check);
    let run = &mut check.elaboration;
    if let (Err(_), Some((mentions, failure))) = (&outcome, &run.of_statement.mentions_untyped) {
        run.logs.not_checked.push(NotChecked {
            name: name.to_owned(),
            mentions: (*mentions).to_owned(),
            statement: run.statement_index,
            failure: failure.clone(),
        });
    }
    outcome
}

/// The rule of a type a declaration writes, driven: `walk` walks it where
/// nothing is counted, and the answer is the type typed.
pub(crate) fn declared_driven<'s>(
    check: &mut Elaborator<'s>,
    walk: impl FnOnce(&mut Elaborator<'s>) -> Elab<Typed>,
) -> Elab<Typed> {
    let declaring = check.declared_type();
    let typed = walk(check)?;
    Ok(declaring.answer(check, typed)?)
}

/// The rule of the body of a definition, driven: `walk` walks it at the
/// type the member declares.
pub(crate) fn body_driven<'s>(
    check: &mut Elaborator<'s>,
    member: Member,
    walk: impl FnOnce(&mut Elaborator<'s>, luminus_kernel::Expected) -> Elab<Typed>,
) -> Elab<Typed> {
    let defining = check.body_of(member)?;
    let walked = walk(check, defining.expected())?;
    Ok(defining.answer(check, walked)?)
}

/// A declared type: a type in which nothing is left to find. `signature`
/// is given where it is the declared type of the member in work, a
/// function type as written, with the function under the mark of `node`.
fn declared(
    check: &mut Elaborator<'_>,
    node: Node,
    first: usize,
    signature: Option<(Node, luminus_kernel::AwaitedSignature)>,
) -> Elab<(Typed, Value)> {
    let typed = declared_driven(check, |check| {
        if let Some((function, awaited)) = signature {
            return crate::expression::own_signature(check, (node, function), awaited);
        }
        match crate::some::formed(check, node)? {
            Some(some) => Ok(some),
            None => crate::expression::type_form(check, node),
        }
    })
    .map_err(|stop| blame(check, stop, at_node(node)))?;
    let type_ = check.value(&typed)?;
    finish(check, first)?;
    Ok((typed, type_))
}

/// The declared type of a member, walked with the member in work: its
/// binders, where it is a function type, are the parameters the calls in
/// it are read against.
fn signature(
    check: &mut Elaborator<'_>,
    member: Member,
    node: Node,
    first: usize,
) -> Elab<(Typed, Value)> {
    let statement = check.elaboration.statement;
    let form = match marking(statement, node) {
        Marking::Kind(_, operand) => operand,
        _ => node,
    };
    check.caller_begins(member);
    let signature = match statement.expression(form) {
        Expression::Function { body: None, .. } => Some((form, check.signature_first())),
        _ => None,
    };
    let declared = declared(check, node, first, signature);
    check.caller_ends();
    declared
}

/// The type a definition writes after its forward declaration, which
/// must convert with the type declared (`language/syntax.md`,
/// Definitions): each fits the other, so neither stands at a higher
/// level.
fn declaration_converts(
    check: &mut Elaborator<'_>,
    member: Member,
    written_type: Node,
    first: usize,
) -> Elab<()> {
    let Some(Declaration::Declared { type_ }) = check.writer().declaration(member) else {
        return Err(Wrong::Malformed.into());
    };
    let environment = check.writer().environment_now();
    let declared_type = check.evaluate(type_, environment)?;
    let (_, written) = declared(check, written_type, first, None)?;
    let at = at_node(written_type);
    crate::unify::fits(check, written, declared_type, at)?;
    crate::unify::fits(check, declared_type, written, at)
}

/// The body of a member declared ahead, against its declared type.
fn define_ahead(
    check: &mut Elaborator<'_>,
    member: Member,
    value: Node,
    first: usize,
) -> Elab<luminus_kernel::Declared> {
    let Some(Declaration::Declared { type_ }) = check.writer().declaration(member) else {
        return Err(Wrong::Malformed.into());
    };
    // A body that fails leaves the member with its type alone. One that
    // stands is the definition, whatever the class of its type refuses,
    // as it is where the definition states its type itself.
    if let Err(stop) = body(check, member, value, first) {
        check.writer_mut().keep_declared(member);
        return Err(stop);
    }
    let environment = check.writer().environment_now();
    let type_ = check.evaluate(type_, environment)?;
    top_level_class(check, type_, false, None, value)
}

fn body(check: &mut Elaborator<'_>, member: Member, value: Node, first: usize) -> Elab<()> {
    let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
    run.of_statement.self_value = Some(member);
    run.of_statement.self_function = own_function(run.statement, value);
    run.of_statement.self_label = run.of_statement.self_function.and_then(|function| {
        match run.statement.expression(function) {
            Expression::Function {
                name: Some(label), ..
            } => Some((run.statement.token_text(label), member)),
            _ => None,
        }
    });
    run.of_statement.defining = Some(member);
    if run.of_statement.only_when_closed {
        writer.state_only_when_closed(member);
    }
    // The calls of a part walked when the statement ends are of this
    // body too. A function that writes its signature is walked as one
    // with its type declared: the signature first, then the body, whose
    // rule is given the body the member awaits.
    let function = own_function(check.elaboration.statement, value);
    let awaited = match function {
        Some(_) => {
            let body = check.function_caller_begins(member);
            let signature = check.signature_first();
            Some(crate::functions::Awaited {
                body: Some(body),
                signature: Some(signature),
            })
        }
        None => {
            check.caller_begins(member);
            None
        }
    };
    let body = body_driven(check, member, |check, expected| match (function, awaited) {
        (Some(function), Some(awaited)) => {
            crate::expression::own_body(check, (value, function), expected, awaited)
        }
        _ => check_against(check, value, expected),
    })
    .and_then(|body| finish(check, first).map(|()| body));
    check.caller_ends();
    let body = body?;
    let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
    writer.define(member, &body);
    if let Some(source) = crate::measure::Source::of(run.statement, run.statement_index, value) {
        run.cycles.sources.insert(member, source);
    }
    Ok(())
}

/// The function a value is, under its mark, where it is one written
/// with its body: its binders are then the parameters its calls are
/// compared with (`luminus_kernel`, `termination.rs`).
fn own_function(statement: Statement<'_>, value: Node) -> Option<Node> {
    let form = match marking(statement, value) {
        Marking::Kind(_, operand) => operand,
        _ => value,
    };
    matches!(
        statement.expression(form),
        Expression::Function { body: Some(_), .. } | Expression::Lambda { .. }
    )
    .then_some(form)
}

/// A definition: its declared type and its body against it, or a function
/// whose binders and result give its type, or a value and the type found
/// for it. `member` is told the member as soon as it has a type.
fn definition<'s>(
    check: &mut Elaborator<'s>,
    name: Token,
    declared_type: Option<Node>,
    value: Node,
    first: usize,
    member: &mut Option<Member>,
) -> Elab<luminus_kernel::Declared> {
    // The member is reserved before its type is walked: a mention there
    // of a member of its own cycle is one of its own
    // (`language/syntax.md`, Termination).
    let reserved = reserve(check, at_token(name));
    let defined = definition_of(check, reserved, declared_type, value, first, member);
    if member.is_none() {
        check.writer_mut().failed(reserved);
    }
    defined
}

fn definition_of<'s>(
    check: &mut Elaborator<'s>,
    reserved: Member,
    declared_type: Option<Node>,
    value: Node,
    first: usize,
    member: &mut Option<Member>,
) -> Elab<luminus_kernel::Declared> {
    let statement = check.elaboration.statement;
    if let Some(declared_type) = declared_type {
        let (typed, type_) = signature(check, reserved, declared_type, first)?;
        check.writer_mut().declare(reserved, &typed);
        decide_by_type(check, reserved, type_);
        *member = Some(reserved);
        body(check, reserved, value, first)?;
        return top_level_class(check, type_, false, None, declared_type);
    }
    let (kind, form) = match marking(statement, value) {
        Marking::Kind(kind, operand) => (Some(kind), operand),
        _ => (None, value),
    };
    if let Expression::Function {
        body: Some(_),
        name: label,
        ..
    } = statement.expression(form)
    {
        let label = label.map(|label| statement.token_text(label));
        let mut declare = |check: &mut Elaborator<'s>, signature: &Typed| {
            finish(check, first)?;
            let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
            writer.declare(reserved, signature);
            run.of_statement.self_value = Some(reserved);
            run.of_statement.self_label = label.map(|label| (label, reserved));
            run.of_statement.defining = Some(reserved);
            if run.of_statement.only_when_closed {
                writer.state_only_when_closed(reserved);
            }
            let type_ = check.value(signature)?;
            decide_by_type(check, reserved, type_);
            *member = Some(reserved);
            Ok(())
        };
        // The signature is walked first, as the declared type of the
        // member, and then the body.
        let awaited = crate::functions::Awaited {
            body: Some(check.function_caller_begins(reserved)),
            signature: Some(check.signature_first()),
        };
        let subject = check.subject();
        let written = check
            .definition_walked(|check| {
                function(
                    check,
                    form,
                    kind,
                    crate::functions::Before::Declare(&mut declare),
                    awaited,
                )
            })
            .and_then(|written| {
                check.defined(&subject, &written.typed)?;
                finish(check, first).map(|()| written)
            });
        check.caller_ends();
        let written = written?;
        if member.is_none() || written.signature.is_none() {
            return Err(Wrong::Malformed.into());
        }
        let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
        writer.define(reserved, &written.typed);
        if let Some(source) = crate::measure::Source::of(run.statement, run.statement_index, value)
        {
            run.cycles.sources.insert(reserved, source);
        }
        return top_level_class(check, written.typed.type_(), false, None, value);
    }
    let subject = check.subject();
    check.caller_begins(reserved);
    let walked = check
        .definition_walked(|check| infer(check, value))
        .and_then(|typed| {
            check.defined(&subject, &typed)?;
            finish(check, first)?;
            // The type found is the declared type of the member.
            let found = typed.type_();
            let signature = match check.weak_head(found)? {
                Value::FunctionType(_) => {
                    let awaited = check.signature_first();
                    check.written_signature(found, awaited)?
                }
                _ => check.written_typed(found)?,
            };
            Ok((typed, found, signature))
        });
    check.caller_ends();
    let (typed, found, signature) = walked?;
    let (run, writer) = (&mut check.elaboration, check.check.writer_mut());
    writer.declare(reserved, &signature);
    writer.define(reserved, &typed);
    run.of_statement.defining = Some(reserved);
    if run.of_statement.only_when_closed {
        writer.state_only_when_closed(reserved);
    }
    *member = Some(reserved);
    top_level_class(check, found, false, None, value)
}

/// What the class of its type asks of a member of the top level, blamed
/// at a node.
fn top_level_class(
    check: &mut Elaborator<'_>,
    type_: Value,
    external: bool,
    mark: Option<luminus_terms::Class>,
    node: Node,
) -> Elab<luminus_kernel::Declared> {
    check
        .declared_class(type_, external, mark)
        .map_err(|refusal| blame(check, refusal.into(), at_node(node)))
}

/// A `type`: its former, of the type its parameters give, then each
/// constructor, of the type its fields give under the parameters. The
/// former is `Self` from its parameters on, and stays where a constructor
/// fails, with the constructors before that one.
fn type_definition(
    check: &mut Elaborator<'_>,
    (name, class, node, tag): (
        Token,
        Option<luminus_terms::Class>,
        Node,
        Option<(TagWidth, Node)>,
    ),
    first: usize,
    constructors: &mut Vec<Constructor>,
    ahead: Option<Member>,
) -> Elab<()> {
    type_over(
        check,
        (at_token(name), class, node),
        first,
        constructors,
        ahead,
        (&[], false),
        tag.map(|(width, _)| width),
    )?;
    // `tag(W)` stands before a `type` that needs a tag, not `ghost` or
    // `tracked`, whose last constructor `W` holds.
    if let Some((width, at)) = tag {
        let bytes = width.bytes();
        let Some(former) = check.elaboration.of_statement.self_type else {
            return Ok(());
        };
        let last = constructors.len().saturating_sub(1) as u64;
        let held = u32::from(bytes) * 8 >= 64 || last >> (u32::from(bytes) * 8) == 0;
        let erased = matches!(
            class,
            Some(luminus_terms::Class::Ghost | luminus_terms::Class::Tracked)
        );
        let needs = check.own_needs_tag(former)?;
        if !held || erased || !needs {
            return Err(crate::attributes::does_not_fit(check, at));
        }
    }
    Ok(())
}

/// A `type` whose first parameters stand for the locals of a body it
/// mentions (`local.rs`), before those it writes. The answer is the
/// former.
pub(crate) fn type_in_block(
    check: &mut Elaborator<'_>,
    (name, class, node): (At, Option<luminus_terms::Class>, Node),
    closed: (&[crate::signatures::Item], bool),
) -> Elab<Member> {
    let first = crate::elaboration::unknowns(check).len();
    let mut constructors = Vec::new();
    type_over(
        check,
        (name, class, node),
        first,
        &mut constructors,
        None,
        closed,
        None,
    )?;
    check
        .elaboration
        .of_statement
        .self_type
        .ok_or(Wrong::Malformed.into())
}

/// A `type`, whose label names it in its body from its former on.
/// `closed` holds the locals it closes over, and whether nothing binds
/// it: such a `type` belongs to no module, so every module may write its
/// constructors and none is `public` (LUS0005).
fn type_over(
    check: &mut Elaborator<'_>,
    written: (At, Option<luminus_terms::Class>, Node),
    first: usize,
    constructors: &mut Vec<Constructor>,
    ahead: Option<Member>,
    closed: (&[crate::signatures::Item], bool),
    tag: Option<TagWidth>,
) -> Elab<()> {
    let labelled = |check: &Elaborator<'_>| {
        check
            .elaboration
            .context
            .innermost::<crate::local::TypeLabel<'_>>()
            .map(|(at, _)| at)
    };
    let around = labelled(check);
    let outcome = type_labelled(check, written, first, constructors, ahead, closed, tag);
    if labelled(check) != around {
        check
            .elaboration
            .context
            .pop::<crate::local::TypeLabel<'_>>();
    }
    outcome
}

fn type_labelled(
    check: &mut Elaborator<'_>,
    (name, class, node): (At, Option<luminus_terms::Class>, Node),
    first: usize,
    constructors: &mut Vec<Constructor>,
    ahead: Option<Member>,
    (closed, unbound): (&[crate::signatures::Item], bool),
    tag: Option<TagWidth>,
) -> Elab<()> {
    let statement = check.elaboration.statement;
    let Expression::Type {
        name: label,
        parameters,
        constructors: declared,
    } = statement.expression(node)
    else {
        return Err(Wrong::Malformed.into());
    };
    // The class of the type is known with its last constructor.
    check.declaring(true);
    let all: Vec<Node> = parameters.into_iter().flatten().collect();
    let declared: Vec<Node> = declared.collect();
    let sort = |check: &mut Elaborator<'_>| Ok(check.sort(Fresh::NEW, class, false)?);
    let mut binders_of = closed.to_vec();
    binders_of.extend(as_written(&all));
    let former_type = if binders_of.is_empty() {
        sort(check)?
    } else {
        binders_to(check, None, (None, None), &binders_of, sort)?.0
    };
    finish(check, first)?;
    let written_stated = stated_parameters(check, &all, &declared);
    let parameters = &all[..written_stated];
    // The locals it closes over are parameters before those it writes.
    let stated = closed.len() + written_stated;
    let former = match ahead {
        Some(member) => {
            // The type the declaration wrote is the type of the former.
            let Some(Declaration::Declared { type_ }) = check.writer().declaration(member) else {
                return Err(Wrong::Malformed.into());
            };
            let environment = check.writer().environment_now();
            let declared = check.evaluate(type_, environment)?;
            let found = check.value(&former_type)?;
            crate::unify::fits(check, found, declared, name)?;
            member
        }
        None => reserve(check, name),
    };
    check.declare_former(former, &former_type, stated as u32, tag)?;
    let run = &mut check.elaboration;
    run.of_statement.self_type = Some(former);
    if let Some(label) = label {
        let label = crate::local::TypeLabel {
            name: statement.token_text(label),
            former,
            closed: (!closed.is_empty()).then(|| closed.to_vec()),
        };
        run.context.push(label);
    }
    run.own_types.insert(former, Vec::new());
    check.forming(Some(former));

    // The value parameters and the indices, which a some-type leaves out
    // and reaches by name as it reaches a field.
    let left_out: Vec<&str> = all
        .iter()
        .filter_map(|&binder| match statement.binder(binder) {
            BinderForm::Binder {
                name,
                declared_type,
                ..
            } if !writes_a_sort(statement, declared_type) => Some(statement.token_text(name)),
            _ => None,
        })
        .collect();
    for constructor in declared {
        let form = statement.constructor(constructor);
        let fields: Vec<Node> = form.fields.into_iter().flatten().collect();
        for &field in &fields {
            if let BinderForm::Binder { name, .. } = statement.binder(field)
                && left_out.contains(&statement.token_text(name))
            {
                return Err(check.elaboration.error(
                    Code::ParameterAndFieldShareName,
                    at_token(name),
                    Message::new(
                        "`{name}` is a value parameter or an index of the type, which is reached by this name where it is left out: name the field otherwise",
                    )
                    .with("name", Named::Text(statement.token_text(name).to_owned())),
                ));
            }
        }
        for &field in &fields {
            if !matches!(statement.binder(field), BinderForm::Binder { .. }) {
                return Err(not_built(
                    check,
                    field,
                    "this field",
                    "syntax.md#inductive-types",
                ));
            }
        }
        let binders: Vec<Node> = parameters.iter().chain(&fields).copied().collect();
        let mut items = closed.to_vec();
        items.extend(as_written(&binders));
        let depth = check.elaboration.scope.len();
        let result = |check: &mut Elaborator<'_>| match form.result {
            Some(result) => infer(check, result),
            None if written_stated == all.len() => at_parameters(check, former, depth, stated),
            // The type at the parameters alone is no type: an index is
            // what the constructor says it is.
            None => Err(check.elaboration.error(
                Code::WrongNumberOfArguments,
                at_node(constructor),
                Message::new("the type has an index, so each constructor writes its result type"),
            )),
        };
        let type_ = if items.is_empty() {
            // The rule of a declared type, as the kernel reads a
            // constructor's type that is no function type.
            declared_driven(check, result)
                .map_err(|stop| blame(check, stop, at_node(constructor)))?
        } else {
            // Building a value is no call: the kind of the type of a
            // constructor says nothing, and is not found.
            binders_to(
                check,
                Some(Kind::Runs),
                (Some(items.len() - fields.len()), None),
                &items,
                result,
            )?
            .0
        };
        if !items.is_empty() {
            let value = check.value(&type_)?;
            crate::functions::warn_defaults(check, &items, value);
        }
        finish(check, first)?;
        let at = form.name.map_or(at_node(constructor), at_token);
        if unbound && form.public {
            return Err(check.elaboration.error_found_by(
                Code::StatementNotAllowedHere,
                "syntax.md#inductive-types",
                at_node(constructor),
                Message::new(
                    "a `type` that nothing binds belongs to no module: every module may build its values, so `public` says nothing here; a named `type` holds an invariant",
                ),
            ));
        }
        let member = reserve(check, at);
        check.declare_constructor(member, former, &type_)?;
        let run = &mut check.elaboration;
        let written = Constructor {
            name: form.name.map(|name| statement.token_text(name).to_owned()),
            member,
            public: form.public || unbound,
        };
        run.own_types
            .get_mut(&former)
            .expect("the type is there")
            .push(written.clone());
        run.fields.insert(
            member,
            Written {
                statement: run.statement_index,
                parameters: stated as u32,
                fields,
                result: form.result,
            },
        );
        constructors.push(written);
    }
    check.forming(None);
    // The type has its last constructor: the kinds that read it while it
    // lacked some are found, which wakes what waited on them.
    check
        .kinds_owed()
        .map_err(|refusal| blame(check, refusal.into(), name))?;
    crate::unify::drain(check)?;
    if !former_stands(check, former, name)? {
        let run = &mut check.elaboration;
        run.logs
            .formers_owed
            .push((former, run.statement_index, name));
    }
    Ok(())
}

/// Whether the type a binder writes is a sort, marked or not: the
/// binder is then a type, which no some-type leaves out.
fn writes_a_sort(statement: Statement<'_>, declared_type: Node) -> bool {
    matches!(statement.expression(declared_type), Expression::Sort)
        || matches!(marking(statement, declared_type), Marking::Sort(..))
}

/// Asks of a `type` whose constructors are written what its class and a
/// `proposition` it states ask of its fields. The answer is whether what
/// was read is final: none of it was a `type` of the block that lacks
/// constructors.
fn former_stands(check: &mut Elaborator<'_>, former: Member, name: At) -> Elab<bool> {
    let asked = check.answered(|check| {
        check
            .stated_class_fits(former)
            .and_then(|()| check.proposition_holds(former))
    });
    match asked {
        luminus_kernel::Answered::NotFinal(_) => Ok(false),
        luminus_kernel::Answered::Final(asked) => asked
            .map(|()| true)
            .map_err(|refusal| blame(check, refusal.into(), name)),
    }
}

/// How many of the parameters of a `type` are parameters, and not
/// indices: the longest run of them, from the first, that the result
/// every constructor writes repeats as written, each by its name in its
/// place (`language/syntax.md`, Parameters and indices). A parameter with
/// a default that a result leaves out is read as repeated, and the rule of
/// a constructor refuses the result that finds another value for it. A
/// constructor that writes no result repeats them all. O(the constructors times the
/// parameters).
fn stated_parameters(check: &Elaborator<'_>, parameters: &[Node], constructors: &[Node]) -> usize {
    let statement = check.elaboration.statement;
    let name = |binder: Node| match statement.binder(binder) {
        BinderForm::Binder { name, .. } | BinderForm::Given { name, .. } => {
            Some(statement.token_text(name))
        }
        _ => None,
    };
    let has_default = |binder: Node| {
        matches!(
            statement.binder(binder),
            BinderForm::Binder {
                default: Some(_),
                ..
            } | BinderForm::Given {
                default: Some(_),
                ..
            }
        )
    };
    let mut stated = parameters.len();
    for &constructor in constructors {
        let Some(result) = statement.constructor(constructor).result else {
            continue;
        };
        let entries: Vec<Node> = match statement.expression(result) {
            Expression::Operand { primary, postfixes }
                if matches!(statement.expression(primary), Expression::SelfType) =>
            {
                let mut postfixes = postfixes.into_iter();
                match (
                    postfixes.next().map(|first| statement.postfix(first)),
                    postfixes.next(),
                ) {
                    (Some(Postfix::Call(entries)), None) => entries.into_iter().collect(),
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        };
        // A positional entry goes to the next parameter that writes no
        // default, and a named one to the parameter of its name; a
        // parameter with a default that the result leaves out is found
        // there, and counts as repeated.
        let is_name = |entry: Node, parameter: Node| {
            matches!(
                statement.expression(statement.entry(entry).value),
                Expression::Name(written) if name(parameter) == Some(statement.token_text(written))
            )
        };
        let mut positional = entries
            .iter()
            .filter(|entry| statement.entry(**entry).name.is_none());
        let repeated = parameters
            .iter()
            .take_while(|parameter| {
                let named = entries.iter().find(|entry| {
                    statement
                        .entry(**entry)
                        .name
                        .map(|written| statement.token_text(written))
                        == name(**parameter)
                        && name(**parameter).is_some()
                });
                match (named, has_default(**parameter)) {
                    (Some(entry), _) => is_name(*entry, **parameter),
                    (None, true) => true,
                    (None, false) => positional
                        .next()
                        .is_some_and(|entry| is_name(*entry, **parameter)),
                }
            })
            .count();
        stated = stated.min(repeated);
    }
    stated
}

/// Asks positivity of the types of the block, once every member has its
/// body: a field that breaks the rule is LUS5004 where it is written.
fn positivity(check: &mut Elaborator<'_>) -> bool {
    let mut formers: Vec<Member> = check.elaboration.own_types.keys().copied().collect();
    formers.sort_unstable();
    let broken = match check.positive(&formers) {
        Ok(broken) => broken,
        // What a field waits on was said where it was written.
        Err(luminus_kernel::Refusal::Stuck(_)) => None,
        Err(luminus_kernel::Refusal::Wrong(wrong) | luminus_kernel::Refusal::Differs(wrong, _)) => {
            let at = check.elaboration.statement.root();
            blame(check, wrong.into(), at_node(at));
            return false;
        }
    };
    let Some((constructor, field)) = broken else {
        return of_its_thread(check, &formers);
    };
    let message = match field {
        Some(_) => "the type being defined stands here where it is not strictly positive",
        None => "the type being defined stands in an index",
    };
    let place = field_place(check, constructor, field);
    check.elaboration.logs.diagnostics.push(Diagnostic::new(
        Code::NotStrictlyPositive,
        place,
        Message::new(message),
    ));
    false
}

/// Asks of each field of the types of the block that its type mention
/// no former of its thread (`language/concurrency.md`, Masks): LUS4025
/// where one does.
fn of_its_thread(check: &mut Elaborator<'_>, formers: &[Member]) -> bool {
    let stored = match check.stored_of_its_thread(formers) {
        Ok(stored) => stored,
        // What a field waits on was said where it was written.
        Err(luminus_kernel::Refusal::Stuck(_)) => None,
        Err(luminus_kernel::Refusal::Wrong(wrong) | luminus_kernel::Refusal::Differs(wrong, _)) => {
            let at = check.elaboration.statement.root();
            blame(check, wrong.into(), at_node(at));
            return false;
        }
    };
    let Some((constructor, field)) = stored else {
        return true;
    };
    let place = field_place(check, constructor, Some(field));
    check.elaboration.logs.diagnostics.push(Diagnostic::new(
        Code::OfItsThreadStored,
        place,
        Message::new(
            "a field holds a value of its thread, as a `Mask` or an `Opened`, which stays where its thread holds it: pass it as a binder instead",
        ),
    ));
    false
}

/// Where a field of a constructor is written, or its result where no
/// field is named.
fn field_place(check: &mut Elaborator<'_>, constructor: Member, field: Option<u32>) -> Place {
    let run = &mut check.elaboration;
    let (statement, at) = match run.fields.get(&constructor) {
        Some(written) => {
            let node = match field {
                Some(field) => written
                    .fields
                    .get((field - written.parameters) as usize)
                    .copied(),
                None => written.result,
            };
            match node {
                Some(node) => (written.statement, at_node(node)),
                None => (written.statement, run.places[constructor.index()].at),
            }
        }
        None => {
            let place = run.places[constructor.index()];
            (place.statement, place.at)
        }
    };
    Place { statement, at }
}

/// The former at the parameters in scope from `depth`: what a constructor
/// gives where it writes no result.
fn at_parameters(
    check: &mut Elaborator<'_>,
    former: Member,
    depth: usize,
    count: usize,
) -> Elab<Typed> {
    let head = own(check, former)?;
    if count == 0 {
        return Ok(head);
    }
    let subject = check.subject();
    let applied = crate::call::called(check, head, &subject, count, |check, parameter| {
        let Value::Local(local) = check.elaboration.scope[depth + parameter.position].local else {
            return Err(Stop::from(luminus_kernel::Wrong::Malformed));
        };
        Ok::<_, Stop>(check.variable(Fresh::NEW, local)?)
    })?;
    Ok(applied)
}
