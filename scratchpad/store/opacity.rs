//! Opacity: a block the program states opaque does not unfold. It is
//! compared as written, and is the same as itself only.
//!
//! The statement is a fact (`Opaque`); the veto is a rule of `Unfolds`,
//! whose law is that every feature must permit a mention to unfold.
//!
//! Time: a lookup for each mention that would unfold.

use crate::engine::{App, Body, Cell, Cx, Got, Language, Question, Rules, Term, Value, cell, make};
use crate::program::{Program, apply, digits, function, lambda, named, sort};
use crate::typing::{Call, Function, FunctionType, Instance, Read, Reading, Unfolds, is_told};

/// That a block does not unfold.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Opaque {
    pub block: Cell,
}

impl Question for Opaque {
    type Answer = ();
    type Subject = ();
    const NAME: &'static str = "opaque";
    fn subject(&self) {}
}

/// A mention of a block stated opaque may not unfold.
fn permits<L: Language>(_: Unfolds, read: Read<Value>, cx: &mut Cx<L>) -> Got<bool> {
    let Some(reading) = read.definition.is::<Reading<Value>>() else { return Ok(true) };
    Ok(!is_told(cx, Opaque { block: reading.block })?)
}

/// Opacity, in every language.
pub fn rules<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.answer(permits)
}

/// What the cases of opacity show.
pub fn cases<E: Language, K: Language>() {
    let mut program = Program::<E, K>::new();
    let natural = || named("Natural");
    println!();
    println!("== OPACITY: a block stated opaque does not unfold; every feature must permit a mention to unfold");
    let cases = |on, zero, successor| crate::engine::make(crate::elaborator::Cases { on, zero, name: "m", successor });
    let kind = lambda(&["n"], cases(named("n"), natural(), named("Flag")));
    program.block("kind : function (n: Natural) -> Type = fn n. cases n { zero => Natural; successor m => Flag }", "kind", function(&[("n", natural())], sort()), Some(kind));
    program.declare("only", function(&[("T", sort()), ("x", named("T"))], natural()));
    program.block("seen : Natural = 0", "seen", natural(), Some(digits(0)));
    program.block("hidden : Natural = 0", "hidden", natural(), Some(digits(0)));
    let hidden = Opaque { block: program.cell("hidden") };
    program.kernel.tell(hidden, ()).expect("a fact told");
    program.elaborator.tell(hidden, ()).expect("a fact told");
    println!("-- `hidden` is stated opaque");
    let only = |of: &'static str| apply(named("only"), &[apply(named("kind"), &[named(of)]), digits(3)]);
    program.block("through : Natural = only (kind seen) 3", "through", natural(), Some(only("seen")));
    program.block("blocked : Natural = only (kind hidden) 3", "blocked", natural(), Some(only("hidden")));
    program.by_hand("itself : function (k: kind hidden) -> kind hidden = fn k. k, one mention read once: the same as written", |program, root| {
        let mut mention = |name: &'static str| -> Term {
            let definition = Term::reference(program.cell(name));
            make(Read { definition, instance: make(Instance { under: root, site: cell(0) }) })
        };
        let kind: Term = make(Call { function: mention("kind"), argument: mention("hidden") });
        let type_ = make(FunctionType { first: true, parameter: kind, result: Body::under(kind) });
        (type_, Some(make(Function { body: Body::under(Term::variable(0)) })))
    });
}
