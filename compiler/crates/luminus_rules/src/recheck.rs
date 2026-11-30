//! A second check of a block that stood, from its frozen terms alone:
//! the experiment of `scratchpad/specification/map/recheck.json`.
//!
//! The block is written back into a builder (`TermBuilder::of_frozen`),
//! and a fresh check, which holds only the blocks frozen before it,
//! declares each member again through the rules in the order the block's
//! clock wrote them, each typed by the driver of a finished term: the
//! declared type of a definition and its body, a former and its
//! constructors, an `external`. What the block states of each member
//! that a search found (whether it acts, how its cycle ends, a name the
//! rules know, a budget, `#[unfolds_only_when_closed]`, a log) is stated
//! again, as a proposer states it, and the rules check it as they check
//! the first proposer's. The block then ends and is admitted, as the
//! first check's was. Nothing of the first check reaches this one: no
//! log of the count, no lean, no answer kept, no open entry.
//!
//! Time: what the rules cost over the terms of the block, once. Space:
//! the copy of the block and what the check holds.

use std::sync::Arc;

use luminus_terms::{
    Block, CopiedMember, Declaration, Form, Holds, Measure, Member, Polarity, Read, Term,
    TermBuilder,
};
use luminus_typing::declarations::Defined;
use luminus_typing::layer::Typing;
use luminus_work::for_rules::WorkForRules;
use luminus_work::layer::Work;
use luminus_work::rules_in_force::InForceForBlock;
use luminus_work::run::{Limits, Refusal, Wrong};

use crate::admitted::{Admissions, Lemmas};
use crate::check::Check;
use crate::value::{Environment, Region};

/// What the second check said of one member of the block.
#[derive(Clone, Debug)]
pub struct MemberRechecked {
    pub member: Member,
    /// What the block declares it: `definition`, `static`, `former`,
    /// `constructor`, `external`, `declared`.
    pub kind: &'static str,
    /// Why the rules refused it where they did: the step and the
    /// refusal. None where every step stood.
    pub refused: Option<String>,
}

/// What the second check said of a block.
#[derive(Clone, Debug, Default)]
pub struct Rechecked {
    pub members: Vec<MemberRechecked>,
    /// What the judgments of the end of the block refused, where one
    /// did.
    pub end: Option<String>,
    /// Why the admission refused the block, where it did.
    pub admission: Option<String>,
    /// Whether the block the second check froze is the same words as
    /// the first: the same terms, kinds and statements.
    pub same_words: Option<bool>,
}

/// One position of the clock of the frozen block: a member declared, a
/// body given, or a cycle closed.
#[derive(Clone, Debug)]
enum Event {
    Declared(Member),
    Defined(Member),
    Closed(Vec<Member>),
}

/// Checks a block that stood again from its frozen terms, in a fresh
/// check over the blocks frozen before it.
#[must_use]
pub fn recheck_block<'s>(
    block: &'s Arc<Block>,
    region: Region,
    limits: Limits,
    in_force: InForceForBlock<'s>,
    admissions: &mut Admissions,
    lemmas: &Lemmas<'_>,
) -> (Rechecked, Region) {
    let (builder, members) = TermBuilder::of_frozen(block);
    let ranks = luminus_levels::LeastRanks::new(limits.steps);
    let work = <Work<'s> as WorkForRules<'s>>::over(builder, region, limits, in_force);
    let mut check = Check::over(work, ranks);
    let said = check
        .errors_said()
        .expect("a check made now has lent nothing");
    let mut rechecked = Rechecked::default();
    let mut outcome: Vec<Option<String>> = vec![None; members.len()];
    for event in events(&members) {
        match event {
            Event::Declared(member) => {
                let refused = declared(&mut check, &members, member, limits);
                if let Err(refused) = refused {
                    note(&mut outcome, member, refused);
                }
            }
            Event::Defined(member) => {
                let refused = defined(&mut check, &members, member, limits);
                if let Err(refused) = refused {
                    note(&mut outcome, member, refused);
                }
            }
            Event::Closed(cycle) => {
                let endings: Vec<(Member, Vec<Measure>, Box<[Holds]>)> = cycle
                    .iter()
                    .filter_map(|member| {
                        let termination = members[member.index()].stated.termination.as_ref()?;
                        Some((
                            *member,
                            termination.order.to_vec(),
                            termination.holds.clone(),
                        ))
                    })
                    .collect();
                let cycle: Vec<luminus_terms::Ending<'_>> = endings
                    .iter()
                    .map(|(member, order, holds)| (*member, order.as_slice(), holds.clone()))
                    .collect();
                let closable = cycle.iter().all(|(member, _, _)| {
                    matches!(
                        check.writer().declaration(*member),
                        Some(Declaration::Definition { .. } | Declaration::StaticCell { .. })
                    )
                });
                if closable {
                    check.close_cycle(&cycle);
                }
                // A definition the rules know is checked by its body,
                // which unfolds once its cycle is closed.
                for (member, _, _) in &endings {
                    if let Err(refused) = known_after(&mut check, &members[member.index()]) {
                        note(&mut outcome, *member, refused);
                    }
                }
            }
        }
    }
    for copied in &members {
        rechecked.members.push(MemberRechecked {
            member: copied.member,
            kind: kind_of(&copied.declaration),
            refused: outcome[copied.member.index()].clone(),
        });
    }
    let judged = check.block_ends();
    rechecked.end = judged
        .end()
        .refused()
        .map(|refused| format!("{:?} at {:?}", refused.reason, refused.member));
    let (frozen, region) = judged.admit(admissions, &[], said, lemmas);
    match frozen {
        Ok(frozen) => {
            rechecked.admission = frozen
                .shown
                .admitted
                .as_ref()
                .err()
                .map(|refused| format!("{:?} at {:?}", refused.reason, refused.member));
            rechecked.same_words = Some(frozen.shown.block.shape() == block.shape());
        }
        Err(not) => rechecked.admission = Some(format!("not frozen: {not:?}")),
    }
    (rechecked, region)
}

/// The first refusal of a member is the one kept.
fn note(outcome: &mut [Option<String>], member: Member, refused: String) {
    let slot = &mut outcome[member.index()];
    if slot.is_none() {
        *slot = Some(refused);
    }
}

fn kind_of(declaration: &Declaration) -> &'static str {
    match declaration {
        Declaration::Declared { .. } => "declared",
        Declaration::Definition { .. } => "definition",
        Declaration::StaticCell { .. } => "static",
        Declaration::External { .. } => "external",
        Declaration::Former { .. } => "former",
        Declaration::Constructor { .. } => "constructor",
    }
}

/// The positions of the clock of the block, in their order. A
/// constructor is declared with its former.
fn events(members: &[CopiedMember]) -> Vec<Event> {
    let mut positioned: Vec<(u32, Event)> = Vec::new();
    let mut closes: Vec<(u32, Vec<Member>)> = Vec::new();
    for copied in members {
        let member = copied.member;
        if matches!(copied.declaration, Declaration::Constructor { .. }) {
            continue;
        }
        let written = copied.written;
        positioned.push((written.declared, Event::Declared(member)));
        if written.defined != written.declared {
            positioned.push((written.defined, Event::Defined(member)));
        }
        if let Some(termination) = &copied.stated.termination {
            match closes.iter_mut().find(|(at, _)| *at == termination.closed) {
                Some((_, cycle)) => cycle.push(member),
                None => closes.push((termination.closed, vec![member])),
            }
        }
    }
    for (at, cycle) in closes {
        positioned.push((at, Event::Closed(cycle)));
    }
    positioned.sort_by_key(|(at, _)| *at);
    positioned.into_iter().map(|(_, event)| event).collect()
}

/// Reserves the members of the builder up to `member`.
fn reserve_to(check: &mut Check<'_>, member: Member) {
    while check.writer().builder.members_made() <= member.index() {
        check.reserve_member();
    }
}

/// What a refusal says, with the step it was refused at.
fn said(step: &str, refusal: &Refusal) -> String {
    match refusal {
        Refusal::Wrong(wrong) => format!("{step}: {wrong:?}"),
        Refusal::Differs(wrong, _) => format!("{step}: {wrong:?} (two types differ)"),
        Refusal::Stuck(unknown) => format!("{step}: waits on {unknown:?}"),
    }
}

fn wrong_said(step: &str, wrong: Wrong) -> String {
    format!("{step}: {wrong:?}")
}

/// Starts a statement: the writer stands at the top, within the budgets
/// of the member, `budget(n)` times where it states one.
fn starts(check: &mut Check<'_>, copied: &CopiedMember, limits: Limits) {
    check.statement_starts();
    let limits = match copied.stated.budget {
        Some(budget) => limits.times(budget.get()),
        None => limits,
    };
    check.within(limits);
}

/// Ends a statement that stood, with the bodies it gave, or one that
/// failed.
fn ends(check: &mut Check<'_>, bodies: &[Defined], stood: bool) -> Result<(), String> {
    if !stood {
        return check
            .statement_fails()
            .map_err(|wrong| wrong_said("the end of a statement that failed", wrong));
    }
    match check.statement_ends(bodies) {
        Ok(ended) => match ended.faults {
            Ok(faults) => match faults.iter().find(|fault| !fault.kind.is_warning()) {
                Some(fault) => Err(format!("the count of uses: {:?}", fault.kind)),
                None => Ok(()),
            },
            Err(wrong) => Err(wrong_said("the count of uses", wrong)),
        },
        Err(wrong) => {
            let failed = check.statement_fails();
            Err(format!(
                "the end of the statement: {wrong:?}{}",
                failed
                    .err()
                    .map_or(String::new(), |also| format!(", then {also:?}"))
            ))
        }
    }
}

/// What the block states of a member that whoever proposes it states
/// as soon as it is declared: whether it acts, a budget, whether it
/// unfolds only when closed.
fn stated_when_declared(check: &mut Check<'_>, member: Member, copied: &CopiedMember) {
    if matches!(
        copied.declaration,
        Declaration::Definition { .. } | Declaration::StaticCell { .. }
    ) {
        check.state_acts(member, copied.stated.acts);
    }
    if let Some(budget) = copied.stated.budget {
        check.state_budget(member, budget);
    }
    if copied.stated.only_when_closed {
        check.state_only_when_closed(member);
    }
}

/// What the block states of a member that whoever proposes it states
/// where its statement ends: a name the rules know, the logs of a
/// former.
fn stated_when_ended(
    check: &mut Check<'_>,
    member: Member,
    copied: &CopiedMember,
) -> Result<(), String> {
    for log in copied.stated.logs.iter() {
        check.state_log(member, *log);
    }
    if let Some(known) = copied.stated.known {
        check
            .state_known(member, Some(known))
            .map_err(|refusal| said("the name the rules know", &refusal))?;
    }
    Ok(())
}

/// A member at the position its declaration was written: a definition
/// declared ahead of its body, an `external`, a former with its
/// constructors.
fn declared(
    check: &mut Check<'_>,
    members: &[CopiedMember],
    member: Member,
    limits: Limits,
) -> Result<(), String> {
    let copied = &members[member.index()];
    reserve_to(check, member);
    starts(check, copied, limits);
    let walked = match copied.declaration {
        Declaration::Definition { type_, .. }
        | Declaration::StaticCell { type_, .. }
        | Declaration::Declared { type_ } => {
            ahead(check, member, type_).map(|()| stated_when_declared(check, member, copied))
        }
        Declaration::External {
            type_,
            mark,
            variadic,
            polarities,
            depth,
            on_values,
        } => external(
            check,
            member,
            type_,
            (mark, variadic),
            (polarities, depth, on_values),
        ),
        Declaration::Former {
            type_,
            parameters,
            tag,
        } => former(check, members, member, (type_, parameters, tag)),
        Declaration::Constructor { .. } => Err("a constructor stands with its former".to_owned()),
    };
    let stood = walked.is_ok();
    let ended = ends(check, &[], stood);
    walked?;
    ended?;
    if !matches!(
        copied.declaration,
        Declaration::Definition { .. } | Declaration::StaticCell { .. }
    ) {
        stated_when_ended(check, member, copied)?;
    }
    Ok(())
}

/// The declared type of a definition, walked as its signature, and the
/// member declared at it.
fn ahead(check: &mut Check<'_>, member: Member, type_: Term) -> Result<(), String> {
    let typed = Typing::definition_body(check, member, |check, _, signature| {
        let declaring = check.declared_type();
        let typed = check.infer_signature(type_, Environment::EMPTY, signature)?;
        declaring.answer(check, typed)
    })
    .map_err(|refusal| said("the declared type", &refusal))?;
    check
        .declare(member, &typed)
        .map_err(|wrong| wrong_said("the declaration", wrong))
}

/// The body of a definition, at the position it was written, checked
/// against the type its member declares; then what the class of its
/// type asks of a member of the top level.
fn defined(
    check: &mut Check<'_>,
    members: &[CopiedMember],
    member: Member,
    limits: Limits,
) -> Result<(), String> {
    let copied = &members[member.index()];
    let (type_, body) = match copied.declaration {
        Declaration::Definition { type_, body } => (type_, body),
        Declaration::StaticCell { type_, call } => (type_, call),
        _ => return Ok(()),
    };
    reserve_to(check, member);
    starts(check, copied, limits);
    let is_function = matches!(check.writer().form(body), Form::Function { .. });
    let walked = Typing::definition_body(check, member, |check, awaited, _| {
        let defining = check.body_of(member)?;
        let expected = defining.expected().type_();
        let body = match is_function {
            true => check.check_body(body, Environment::EMPTY, expected, awaited)?,
            false => check.check_term(body, Environment::EMPTY, expected)?,
        };
        defining.answer(check, body)
    })
    .map_err(|refusal| said("the body", &refusal));
    let class = walked.as_ref().ok().map(|_| {
        check
            .evaluate(type_, Environment::EMPTY)
            .map_err(Refusal::from)
            .and_then(|type_| check.declared_class(type_, false, None))
            .map_err(|refusal| said("the class of the declared type", &refusal))
    });
    let (bodies, stood) = match walked {
        Ok(defined) => (vec![defined], true),
        Err(refused) => {
            ends(check, &[], false)?;
            return Err(refused);
        }
    };
    ends(check, &bodies, stood)?;
    if let Some(class) = class {
        class?;
    }
    for log in copied.stated.logs.iter() {
        check.state_log(member, *log);
    }
    Ok(())
}

/// The name the rules know a definition is, stated once its cycle is
/// closed.
fn known_after(check: &mut Check<'_>, copied: &CopiedMember) -> Result<(), String> {
    match copied.stated.known {
        Some(known) => check
            .state_known(copied.member, Some(known))
            .map_err(|refusal| said("the name the rules know", &refusal)),
        None => Ok(()),
    }
}

/// An `external`: its type, what its attributes stated read against it
/// by their names as the type writes them, and the member declared.
fn external(
    check: &mut Check<'_>,
    member: Member,
    type_: Term,
    (mark, variadic): (Option<luminus_terms::Class>, Option<u32>),
    (polarities, depth, on_values): (luminus_terms::Polarities, Option<u8>, bool),
) -> Result<(), String> {
    let declaring = check.declared_type();
    let typed = check
        .infer_written(type_, Environment::EMPTY)
        .and_then(|typed| declaring.answer(check, typed))
        .map_err(|refusal| said("the declared type", &refusal))?;
    let value = check
        .evaluate(type_, Environment::EMPTY)
        .map_err(|wrong| wrong_said("the declared type", wrong))?;
    check
        .declared_class(value, true, mark)
        .map_err(|refusal| said("the class of the declared type", &refusal))?;
    // The names of the binders, as the attributes name them.
    let names: Vec<Option<String>> = match check.writer().form(type_) {
        Form::FunctionType { binders, .. } => (0..binders.len())
            .map(|at| {
                binders
                    .get(at)
                    .name
                    .map(|name| check.writer().text(name).to_owned())
            })
            .collect(),
        _ => Vec::new(),
    };
    let named = |position: usize| names.get(position).cloned().flatten();
    let mut written_polarities: Vec<(String, Polarity)> = Vec::new();
    for position in 0..luminus_terms::Polarities::BINDERS {
        let polarity = polarities.of(position);
        if polarity != Polarity::Mixed {
            let name = named(position as usize)
                .ok_or_else(|| "the polarity of a binder with no name".to_owned())?;
            written_polarities.push((name, polarity));
        }
    }
    let depth = match depth {
        Some(position) => Some(
            named(usize::from(position))
                .ok_or_else(|| "the depth of a binder with no name".to_owned())?,
        ),
        None => None,
    };
    let polarities: Vec<(&str, Polarity)> = written_polarities
        .iter()
        .map(|(name, polarity)| (name.as_str(), *polarity))
        .collect();
    let written = crate::declaring::ExternalWritten {
        polarities: &polarities,
        depth: depth.as_deref(),
        on_values,
    };
    let stated = check
        .external_stated(value, &written)
        .map_err(|refusal| said("the attributes of the external", &refusal))?
        .map_err(|refused| format!("the attributes of the external: {refused:?}"))?;
    check
        .declare_external(member, &typed, mark, variadic, stated)
        .map_err(|refusal| said("the declaration of the external", &refusal))
}

/// A former, of its type, and each of its constructors, of theirs; then
/// what its class and proposition ask.
fn former(
    check: &mut Check<'_>,
    members: &[CopiedMember],
    member: Member,
    (type_, parameters, tag): (Term, u32, Option<luminus_terms::TagWidth>),
) -> Result<(), String> {
    check.declares_types();
    let declaring = check.declared_type();
    let typed = check
        .infer_written(type_, Environment::EMPTY)
        .and_then(|typed| declaring.answer(check, typed))
        .map_err(|refusal| said("the type of the former", &refusal))?;
    let forming = check
        .declare_former(member, &typed, parameters, tag)
        .map_err(|refusal| said("the former", &refusal))?;
    for &constructor in &members[member.index()].constructors {
        reserve_to(check, constructor);
        let Declaration::Constructor {
            type_,
            name,
            former,
            ..
        } = members[constructor.index()].declaration
        else {
            return Err("a constructor of the former is no constructor".to_owned());
        };
        if former != member {
            return Err("a constructor of another former".to_owned());
        }
        let is_function = matches!(check.writer().form(type_), Form::FunctionType { .. });
        let declaring = check.declared_type();
        let typed = match is_function {
            true => check.infer_function_type(type_, Environment::EMPTY, Some(parameters as usize)),
            false => check.infer_written(type_, Environment::EMPTY),
        }
        .and_then(|typed| declaring.answer(check, typed))
        .map_err(|refusal| said("the type of a constructor", &refusal))?;
        let name = name.map(|name| check.writer().text(name).to_owned());
        forming
            .declare_constructor(check, constructor, &typed, name.as_deref())
            .map_err(|refusal| said("a constructor", &refusal))?;
    }
    let formed = forming
        .ends(check)
        .map_err(|refusal| said("the last constructor", &refusal))?;
    formed
        .judged(check)
        .map_err(|refusal| said("the class and proposition of the former", &refusal))
}
