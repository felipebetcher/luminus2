//! Rules of computation the program states: a declared function, stated
//! to compute so on a successor, steps so wherever a value of it is
//! opened. Using one reads what the program told; a call no stated rule
//! names does not step.
//!
//! The statement is a fact (`Stated`): what the function is on the
//! successor of a number, as a body under the number. The step is a rule
//! of `Unfold` for a call, which every rule that answers must agree on.
//!
//! Time: a lookup for each call opened, and the heads of its function and
//! its argument.

use crate::engine::{App, Body, Cell, Closure, Cx, Got, Language, Question, Rules, Stop, Term, Unfold, Value, Waiting, cell, make};
use crate::program::{Program, apply, digits, function, lambda, named, sort};
use crate::typing::{Call, Instance, Read, Successor};

/// What a declared function is on the successor of a number.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Stated {
    pub function: Cell,
}

impl Question for Stated {
    type Answer = Closure;
    type Subject = ();
    const NAME: &'static str = "stated";
    fn subject(&self) {}
}

/// A call of a declared function on a successor steps as stated, where
/// a rule is stated.
fn stated_call<L: Language>(_: Unfold, call: Call<Value>, cx: &mut Cx<L>) -> Got<Option<Value>> {
    let Some(read) = call.function.is::<Read<Value>>() else { return Ok(None) };
    let Some(declared) = read.definition.is::<Waiting>() else { return Ok(None) };
    let rule = match cx.ask(Stated { function: declared.cell }) {
        Ok(rule) => rule,
        Err(Stop::Waits(_)) => return Ok(None),
        Err(stop) => return Err(stop),
    };
    let argument = cx.head(call.argument)?;
    Ok(argument.is::<Successor<Value>>().map(|successor| rule.given(successor.of)))
}

/// Stated rules, in every language.
pub fn rules<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.answer(stated_call)
}

/// What the cases of stated rules show.
pub fn cases<E: Language, K: Language>() {
    let mut program = Program::<E, K>::new();
    let natural = || named("Natural");
    println!();
    println!("== STATED RULES: `f (successor n) = g n`, stated by the program, steps where a value is opened");
    program.declare("f", function(&[("n", natural())], natural()));
    program.declare("g", function(&[("n", natural())], natural()));
    program.declare("P", function(&[("n", natural())], sort()));
    let g = Term::reference(program.cell("g"));
    let mention = make(Read { definition: g, instance: make(Instance { under: Term::reference(cell(0)), site: cell(0) }) });
    let rule = Body::under(make(Call { function: mention, argument: Term::variable(0) })).alone();
    let stated = Stated { function: program.cell("f") };
    let before = |program: &mut Program<E, K>, text: &str, name: &'static str| {
        let typed = function(&[("p", apply(named("P"), &[apply(named("f"), &[digits(3)])]))], apply(named("P"), &[apply(named("g"), &[digits(2)])]));
        program.block(text, name, typed, Some(lambda(&["p"], named("p"))));
    };
    before(&mut program, "unstated : function (p: P (f 3)) -> P (g 2) = fn p. p   (no rule stated yet)", "unstated");
    program.kernel.tell(stated, rule).expect("a fact told");
    program.elaborator.tell(stated, rule).expect("a fact told");
    println!("-- `f (successor n) = g n` is stated");
    before(&mut program, "stepped : function (p: P (f 3)) -> P (g 2) = fn p. p", "stepped");
}
