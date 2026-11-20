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
//! another feature opens, that feature is named (`Reading::waits`).
//!
//! A goal of a judgment read off a type (`Objective`, `Splits`,
//! `Capturable`, `NoSize`, `Plain`, `NoMask`) has no certificate: the
//! type is walked with the hypotheses as the facts, which is the feature
//! of type properties (`Missing::Judgment`).
//!
//! Time: the goal's binders, the reading and the check of the
//! certificate. Space: the problem read.

use luminus_rules::{Feature, Refusal, ask, rule};
use luminus_terms::arithmetic::Certificate;
use luminus_terms::{Form, Judgment, Read};

use crate::World;
use crate::certificate::refutes;
use crate::evaluate::{Budget, Reader, Work};
use crate::features::Here;
use crate::features::termination::Reaching;
use crate::questions::Infer;
use crate::reading::Hole;
use crate::values::{Node, Value};
use crate::world::{Context, Missing, Typed, Wrong};

pub struct Decided;
impl Feature for Decided {}

#[rule]
pub(crate) fn infer_decided<'b>(question: Infer, world: &World<'b>) -> Result<Typed, Refusal> {
    let asked = world.asked(question.0);
    let here = Here::new(world, asked);
    let Form::Decided {
        goal,
        locals,
        certificate,
    } = world.block.form(asked.term)
    else {
        return Err(here.refuse(Wrong::Malformed));
    };
    let certificate = certificate.to_vec();
    let typed = ask(world.infer(here.part(goal, Context::EMPTY, None))).await?;
    let mut budget = Budget::new();
    here.type_level(&mut budget, typed)?;
    let goal = here.evaluate(&mut budget, Context::EMPTY, goal)?;
    let reader = here.reader_in(Context::EMPTY);
    refuted(reader, &mut budget.work(), goal, locals, &certificate)
        .map_err(|wrong| here.refuse(wrong))?;
    let mut reaching = Reaching::default();
    reaching.add(world, typed);
    Ok(here.typed_reaching(goal, reaching))
}

/// Whether `certificate` refutes what the hypotheses and the result of
/// the closed goal `goal` read, and reads every hypothesis.
fn refuted(
    reader: Reader<'_, '_>,
    work: &mut Work<'_>,
    goal: Value,
    locals: u32,
    certificate: &[u32],
) -> Result<(), Wrong> {
    let store = reader.store();
    let Node::FunctionType { closure, .. } = store.node(reader.weak_head(work, goal)?) else {
        return Err(Wrong::Malformed);
    };
    let count = reader.binders(closure);
    if count < locals as usize {
        return Err(Wrong::Malformed);
    }
    let mut values = Vec::with_capacity(count);
    let mut hypotheses = Vec::with_capacity(count - locals as usize);
    let mut context = reader.context;
    for place in 0..count {
        let type_ = reader.binder_type(work, closure, &values)?;
        if place >= locals as usize {
            hypotheses.push(type_);
        }
        values.push(store.variable(place as u32));
        context = reader.world.bind(context, type_, None);
    }
    // The binders are the variables of what is read, typed in its context.
    let reader = Reader {
        context,
        depth: count as u32,
        refinements: reader.world.refinements(context),
        ..reader
    };
    let proved = reader.result(work, closure, &values)?;
    if is_judgment(reader, work, proved)? {
        return Err(Wrong::Missing(Missing::Judgment));
    }
    let reading = Hole::new(reader, count as u32)
        .read_hole(work, &hypotheses, proved)?
        .ok_or(Wrong::Unrefuted)?;
    let certificate = Certificate::from_words(certificate).ok_or(Wrong::Unrefuted)?;
    // Each place named is a hypothesis's, once: every one is named where
    // as many are.
    match refutes(&reading.problem, &certificate) {
        Ok(read) if reading.named(&read).len() == hypotheses.len() => Ok(()),
        _ => Err(reading
            .waits(reader, work)
            .map_or(Wrong::Unrefuted, Wrong::Missing)),
    }
}

/// Whether a goal is a judgment read off a type, at its one argument, at
/// its head or opened to it a step at a time.
fn is_judgment(reader: Reader<'_, '_>, work: &mut Work<'_>, goal: Value) -> Result<bool, Wrong> {
    let mut value = goal;
    loop {
        if let Some((global, _, arguments)) = reader.applied(value)
            && arguments.len() == 1
            && let Some(known) = reader.known(global)
            && Judgment::of(known).is_some()
        {
            return Ok(true);
        }
        match reader.open(work, value)? {
            Some(next) => value = next,
            None => return Ok(false),
        }
    }
}
