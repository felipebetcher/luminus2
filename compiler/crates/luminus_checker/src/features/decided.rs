//! Decided holes (`language/proofs.md`, Decided holes, Decided
//! arithmetic): a hole the elaborator decided is a `decided` term of its
//! goal, which is checked again here by lookups; nothing is searched.
//!
//! The term is closed: its goal is a function type that reads nothing of
//! the scope, typed where no local is visible, whose first `locals`
//! binders are the locals the proof reads and whose others are its
//! hypotheses; its result is what is proved. Its type is the goal, and its
//! site applies it to the locals and the hypotheses, which the rule of a
//! call checks at the binders. The rule opens the binders, each a new
//! variable, reads the types of the hypotheses and the result into a
//! problem (`reading.rs`), and the certificate must refute it
//! (`certificate.rs`) and read every hypothesis: a hypothesis no step
//! reads is one the proof does not stand on, and the term says no more
//! than was checked. Where it does not, and an atom read waits on what
//! another feature opens, that feature is named (`Reading::waits`). What
//! a type a `depth` reads reaches is a property of the type
//! (`properties/depth.rs`), asked where the reading wants it; the hole is
//! then read again, with it.
//!
//! A goal of a judgment read off a type (`Objective`, `Splits`,
//! `Capturable`, `NoSize`, `Plain`, `NoMask`) has no certificate: the
//! type is walked with the hypotheses as the facts
//! (`properties/judgments.rs`), and the walk must read every hypothesis.
//!
//! Time: the goal's binders, the reading, once more for each round of
//! `depth`s it wants, and the check of the certificate. Space: the problem read.

use luminus_rules::Root;
use luminus_rules::{Array, Feature, Refusal, ask, indices, rule};
use luminus_rules::{Chain, FrozenMap, InRun, waits};
use luminus_terms::arithmetic::Certificate;
use luminus_terms::{Form, Judgment, Term};

use crate::World;
use crate::certificate::refutes;
use crate::evaluate::Reader;
use crate::features::answers::{Parts, Stands, answer, place};
use crate::features::properties::judgments::Judged;
use crate::features::properties::{Matching, Property, PropertyAsked, Standing};
use crate::features::{Here, computed};
use crate::propositions::judgment_goal;
use crate::questions::Infer;
use crate::reading::{Hole, Wanted};
use crate::values::{Node, Value, Values};
use crate::waiting::Budget;
use crate::world::{Context, Typed, Wrong};

pub struct Decided;
impl Feature for Decided {}

#[rule]
pub(crate) fn infer_decided<'w, 'b>(
    question: Infer,
    world: &'w World<'b>,
) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Decided {
        goal,
        locals,
        certificate,
    } = world.source(asked.source).form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let mut parts = Parts::default();
    let typed = {
        let answered = ask(world.infer(here.erased(goal, Context::EMPTY))).await?;
        parts.part(answered)
    };
    let goal_type = typed.type_(world);
    let parts = place(asked, (parts, typed, Stands::Erased), world).await?;
    let reader = here.reader_in(Context::EMPTY);
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(goal_opened(
            here.in_run(region),
            reader.in_run(region),
            (goal_type, goal),
            locals,
        ))
    };
    let (mut budget, (goal, opened, judgment)) =
        computed(asked, Budget::new(), step, world).await?;
    let Some((judgment, part)) = judgment else {
        // What each type a `depth` reads reaches is asked where the
        // reading wants it, and the hole read again. Each answer is
        // kept as its word, in the order given.
        let mut depths: Array<(Value, u64)> = Array::new();
        loop {
            let step = move |root: Root<'_, 'w>| {
                let region = root.region();
                root.begin(refuted(reader.in_run(region), opened, certificate, depths))
            };
            let wanted = {
                let (spent, wanted) = computed(asked, budget, step, world).await?;
                budget = spent;
                let at = |Wanted { of, bound }: Wanted| {
                    let context = bound.iter().fold(opened.context, |context, type_| {
                        world.bind(context, *type_, None)
                    });
                    (of, context)
                };
                Array::of(wanted.into_iter().map(at), world)
            };
            if wanted.is_empty() {
                return answer(asked, (parts, goal), world).await;
            }
            for at in indices(0..wanted.len()) {
                let (of, context) = wanted.read(world)[at];
                let reach = ask(world.property(Property::Depth, of, context, asked.clock))
                    .await
                    .map_err(|refusal| world.placed(asked, refusal))?;
                depths = depths.with((of, reach.0), world);
            }
        }
    };
    if !certificate.is_empty() {
        return Err(here.refuse(Wrong::Unrefuted));
    }
    let judged = ask(world.property_asked(PropertyAsked {
        property: Property::Judgment(judgment),
        type_: part,
        context: opened.context,
        clock: asked.clock,
        facts: opened.hypotheses,
        standing: Standing::NONE,
        inside: None,
        matching: Matching::NONE,
    }))
    .await
    .map_err(|refusal| world.placed(asked, refusal))?;
    let judged = Judged::of_word(judged.0);
    if !judged.holds() || judged.read().count() != world.store.list(opened.hypotheses).len() {
        return Err(here.refuse(Wrong::Unrefuted));
    }
    answer(asked, (parts, goal), world).await
}

/// A closed goal with its binders opened, each a new variable: the
/// context they are bound in, the types of the hypotheses, and what is
/// proved.
#[derive(Clone, Copy, Debug)]
struct Opened {
    context: Context,
    hypotheses: Values,
    proved: Value,
}

#[waits]
fn opened<'w, 'b>(reader: Reader<'w, 'b>, goal: Value, locals: u32) -> Result<Opened, Wrong> {
    let world = reader.world;
    let store = reader.store();
    let Node::FunctionType { closure, .. } = store.node(reader.weak_head(goal).await?) else {
        return Err(Wrong::Malformed);
    };
    let count = reader.binders(closure);
    if count < locals as usize {
        return Err(Wrong::Malformed);
    }
    let values = reader.freeze_each((0..count as u32).map(|place| store.variable(place)));
    let mut hypotheses = Chain::EMPTY;
    let mut context = reader.context;
    for place in 0..count {
        let type_ = reader.binder_type(closure, &values[..place]).await?;
        if place >= locals as usize {
            hypotheses = hypotheses.with(reader, type_);
        }
        context = world.bind(context, type_, None);
    }
    let hypotheses = {
        let mut types: Vec<Value> = hypotheses.last_first().collect();
        types.reverse();
        store.values(&types)
    };
    let proved = reader.result(closure, values).await?;
    Ok(Opened {
        context,
        hypotheses,
        proved,
    })
}

/// The goal, of type `goal_type`, checked to be a type and opened, and
/// the judgment it states, where it states one.
#[waits]
fn goal_opened<'w, 'b>(
    here: Here<'w, 'b>,
    reader: Reader<'w, 'b>,
    (goal_type, goal): (Value, Term),
    locals: u32,
) -> Result<(Value, Opened, Option<(Judgment, Value)>), Wrong> {
    here.sort_level(goal_type).await?;
    let goal = here.evaluate(Context::EMPTY, goal).await?;
    let opened = opened(reader, goal, locals).await?;
    let judgment = judgment_goal(reader, opened.proved).await?;
    Ok((goal, opened, judgment))
}

/// Whether `certificate` refutes what the hypotheses and the result of
/// the opened goal read, and reads every hypothesis, given what the
/// types a `depth` reads reach, each kept as its word in `depths`; or the
/// types the reading wants.
#[waits]
fn refuted<'w, 'b, 'a>(
    reader: Reader<'w, 'b>,
    opened: Opened,
    certificate: &'a [u32],
    depths: Array<(Value, u64)>,
) -> Result<Vec<Wanted>, Wrong> {
    let world = reader.world;
    let depths = depths
        .read(world)
        .iter()
        .fold(FrozenMap::new(), |reaches, &(of, word)| {
            reaches.insert(reader, of, reader.own(world.reach(word)))
        });
    let (hypotheses, proved) = (reader.store().list(opened.hypotheses), opened.proved);
    let count = reader.world.depth(opened.context);
    // The binders are the variables of what is read, typed in its context.
    let reader = Reader {
        context: opened.context,
        depth: count,
        refinements: reader.world.refinements(opened.context),
        ..reader
    };
    let read = Hole::new(reader).read_hole((count, depths), hypotheses, proved);
    let reading = match read.await? {
        Ok(reading) => reading.ok_or(Wrong::Unrefuted)?,
        Err(wanted) => return Ok(wanted),
    };
    let certificate = Certificate::from_words(certificate).ok_or(Wrong::Unrefuted)?;
    // Each place named is a hypothesis's, once: every one is named where
    // as many are.
    match refutes(&reading.problem, &certificate) {
        Ok(read) if reading.named(&read).len() == hypotheses.len() => Ok(Vec::new()),
        _ => Err(Wrong::Unrefuted),
    }
}
