//! A prototype of the compiler's rules as plain functions:
//! `rustc --edition 2024 -O main.rs && ./main`.
//!
//! `engine.rs` is what every feature shares. A feature is a file of plain
//! functions, and a plugin function that gives a language its rules, as a
//! Bevy plugin gives an app its systems: `typing.rs` is the base language
//! and what is valid of it, `elaborator.rs` how to arrive at a term. This
//! file is the one place that lists, for each language, its plugins, and
//! the cases each feature shows. `program.rs` runs a program through the
//! two languages; `direct.rs` is a checker with no rules, to measure
//! against.

#![recursion_limit = "256"]

mod classes;
mod direct;
mod elaborator;
mod engine;
mod levels;
mod program;
mod typing;

use std::rc::Rc;
use std::time::Instant;

use elaborator::{Elaborate, Elaborates};
use engine::{App, Body, Cell, Context, Engine, Got, Language, Rules, Step, Term, Value, asked, cell, make};
use typing::{Call, Defined, Flag, Function, FunctionType, Instance, Lowest, Natural, Off, Read, Sort, Type, Zero};

/// What is valid: the kernel's language.
pub struct Kernel;

impl Language for Kernel {
    type Host = Type;
    type Found = classes::Counted;
    type Down = classes::At;
    fn build() -> impl Rules<Self> {
        App::new().add_plugin(typing::kernel).add_plugin(levels::kernel).add_plugin(classes::kernel)
    }
}

/// How to arrive at a term: the elaborator's language.
pub struct Elaborator;

impl Language for Elaborator {
    type Host = Elaborate;
    type Found = ();
    type Down = ();
    fn build() -> impl Rules<Self> {
        App::new().add_plugin(elaborator::elaborator).add_plugin(levels::elaborator).add_plugin(classes::elaborator)
    }
}

impl Elaborates for Elaborator {}

/// The cases of each feature.
fn cases() {
    engine().run(levels::cases::<Elaborator, Kernel>);
    engine().run(classes::cases::<Elaborator, Kernel>);
    engine().run(program::cases::<Elaborator, Kernel>);
}

fn engine() -> Engine {
    let built = Engine::new(engine::steps::<Kernel>());
    let built = built.unwrap_or_else(|faults| panic!("the rules are refused: {:?}", faults.0));
    let faults = built.run(|| [engine::faults::<Kernel>(), engine::faults::<Elaborator>()].concat());
    assert!(faults.is_empty(), "the rules are refused: {faults:?}");
    built
}

fn runs() -> bool {
    std::env::var_os("RUNS").is_some()
}

// ------------------------------------------------- rules that are refused

/// A language given the base and one rule more that answers what a rule
/// of the base answers.
struct Twice;

fn types_zero<L: Language>(_: Type, _: Zero, _: &mut Context<L>) -> Got<Value> {
    Ok(make(Natural))
}

impl Language for Twice {
    type Host = Type;
    type Found = ();
    type Down = ();
    fn build() -> impl Rules<Self> {
        App::new().add_plugin(typing::kernel).answer(types_zero)
    }
}

/// The base alone.
struct Base;

impl Language for Base {
    type Host = Type;
    type Found = ();
    type Down = ();
    fn build() -> impl Rules<Self> {
        App::new().add_plugin(typing::kernel)
    }
}

/// A block of the base whose body is a piece of classes: `Held Natural`.
fn shown_a_piece_of_classes() -> String {
    let (cell, root) = (engine::cell(0), engine::cell(0));
    let type_ = make(Sort { level: make(Lowest) });
    let body = make(classes::Held { mark: classes::Class::Free, type_: make(Natural) });
    match Context::<Base>::new().check(make(Defined { cell, root, type_, body })) {
        Ok(_) => "admitted".to_string(),
        Err(stop) => format!("refused by the kernel: {}", program::said(stop)),
    }
}

fn the_faults() {
    fn call_of_anything(step: Step<Call<Value>, Value>) -> Value {
        step.made
    }
    println!();
    println!("== RULES THAT CANNOT STAND are refused when the engine is built");
    println!("{}", engine().run(|| engine::faults::<Twice>().join("; ")));
    println!("{}", Engine::new(vec![Step::rule(call_of_anything)]).err().map_or("built".to_string(), |faults| faults.0.join("; ")));
    println!("-- a piece of a kind no rule of the language names is refused where it is met");
    println!("the base alone, shown `Held Natural : Type`\n      -> {}", engine().run(shown_a_piece_of_classes));
}

// ---------------------------------------------------------------- how fast

/// What builds the same term for the rules and for the direct checker.
trait Builds {
    type Term: Clone;
    fn variable(&mut self, index: u32) -> Self::Term;
    fn constant(&mut self, name: usize) -> Self::Term;
    fn call(&mut self, function: Self::Term, argument: Self::Term) -> Self::Term;
    fn function(&mut self, parameter: Self::Term, body: Self::Term) -> Self::Term;
    /// The type of one function of these binders.
    fn function_type(&mut self, parameters: &[Self::Term], result: Self::Term) -> Self::Term;
    fn natural(&mut self) -> Self::Term;
    fn zero(&mut self) -> Self::Term;
}

struct Direct;

impl Builds for Direct {
    type Term = Rc<direct::Term>;
    fn variable(&mut self, index: u32) -> Self::Term {
        Rc::new(direct::Term::Variable(index))
    }
    fn constant(&mut self, name: usize) -> Self::Term {
        Rc::new(direct::Term::Constant(name))
    }
    fn call(&mut self, function: Self::Term, argument: Self::Term) -> Self::Term {
        Rc::new(direct::Term::Call(function, argument))
    }
    fn function(&mut self, parameter: Self::Term, body: Self::Term) -> Self::Term {
        Rc::new(direct::Term::Function(parameter, body))
    }
    fn function_type(&mut self, parameters: &[Self::Term], result: Self::Term) -> Self::Term {
        parameters.iter().rev().fold(result, |result, parameter| Rc::new(direct::Term::FunctionType(parameter.clone(), result)))
    }
    fn natural(&mut self) -> Self::Term {
        Rc::new(direct::Term::Natural)
    }
    fn zero(&mut self) -> Self::Term {
        Rc::new(direct::Term::Zero)
    }
}

/// Terms of the kernel. A constant is read at one site.
struct Ruled {
    root: Cell,
    constants: Vec<Cell>,
}

impl Builds for Ruled {
    type Term = Term;
    fn variable(&mut self, index: u32) -> Term {
        Term::variable(index)
    }
    fn constant(&mut self, name: usize) -> Term {
        let instance = make(Instance { under: Term::reference(self.root), site: name as u32 + 1 });
        make(Read { definition: Term::reference(self.constants[name]), instance })
    }
    fn call(&mut self, function: Term, argument: Term) -> Term {
        make(Call { function, argument })
    }
    fn function(&mut self, _: Term, body: Term) -> Term {
        make(Function { body: Body::under(body) })
    }
    fn function_type(&mut self, parameters: &[Term], result: Term) -> Term {
        let binder =
            |result, (at, &parameter): (usize, &Term)| make(FunctionType { first: at == 0, parameter, result: Body::under(result) });
        parameters.iter().enumerate().rev().fold(result, binder)
    }
    fn natural(&mut self) -> Term {
        if runs() { make(Flag) } else { make(Natural) }
    }
    fn zero(&mut self) -> Term {
        if runs() { make(Off) } else { make(Zero) }
    }
}

/// `both left right` over leaves that are each different: under one
/// `both`, sixteen functions and sixteen numbers, a leaf is three of the
/// functions called on one of the numbers, chosen by its place.
fn tree<B: Builds>(builds: &mut B, depth: u32, place: &mut u32) -> B::Term {
    if depth == 0 {
        let mut leaf = builds.variable(15 - (*place & 15));
        for digit in 1..4 {
            let function = builds.variable(31 - (*place >> (4 * digit) & 15));
            leaf = builds.call(function, leaf);
        }
        *place += 1;
        return leaf;
    }
    let (left, right) = (tree(builds, depth - 1, place), tree(builds, depth - 1, place));
    let both = builds.variable(32);
    let half = builds.call(both, left);
    builds.call(half, right)
}

/// The tree with its variables bound, and its type.
fn bound<B: Builds>(builds: &mut B, depth: u32) -> (B::Term, B::Term) {
    let natural = builds.natural();
    let one = builds.function_type(&[natural.clone()], natural.clone());
    let two = builds.function_type(&[natural.clone(), natural.clone()], natural.clone());
    let parameters: Vec<B::Term> =
        [two].into_iter().chain(std::iter::repeat_n(one, 16)).chain(std::iter::repeat_n(natural.clone(), 16)).collect();
    let body = tree(builds, depth, &mut 0);
    let term = parameters.iter().rev().fold(body, |body, parameter| builds.function(parameter.clone(), body));
    (term, builds.function_type(&parameters, natural))
}

/// One part drawn once and used twice at each of `depth` floors.
fn shared<B: Builds>(builds: &mut B, depth: u32) -> B::Term {
    let mut term = builds.zero();
    for _ in 0..depth {
        let both = builds.constant(0);
        let half = builds.call(both, term.clone());
        term = builds.call(half, term);
    }
    term
}

/// `both : function (a: Natural, b: Natural) -> Natural = fn a b. a`.
fn both<B: Builds>(builds: &mut B) -> (B::Term, B::Term) {
    let natural = builds.natural();
    let type_ = builds.function_type(&[natural.clone(), natural.clone()], natural.clone());
    let first = builds.variable(1);
    let inner = builds.function(natural.clone(), first);
    (builds.function(natural, inner), type_)
}

fn best(times: u32, mut run: impl FnMut() -> f64) -> f64 {
    (0..times).map(|_| run()).fold(f64::MAX, f64::min)
}

fn timed(run: impl FnOnce() -> bool) -> f64 {
    let start = Instant::now();
    assert!(run(), "the term measured is valid");
    start.elapsed().as_secs_f64()
}

fn the_speed() {
    println!();
    println!(
        "== SPEED against a checker written directly (the best of 5 runs; functions {}; the direct one keeps no levels and no count)",
        if runs() { "that run, over Flag" } else { "erased, over Natural" }
    );
    let nothing = direct::Constants(Vec::new());
    let (term, type_) = bound(&mut Direct, 14);
    let direct_time = best(5, || {
        timed(|| {
            let mut context = direct::Context::new(&nothing);
            let type_ = direct::value(&type_, &None, &nothing);
            context.check(&term, &type_).is_ok()
        })
    });
    let (mut questions, mut building) = (0, 0.0);
    let rules_time = best(5, || {
        engine().run(|| {
            let start = Instant::now();
            let (block, root) = (cell(0), cell(0));
            let (body, type_) = bound(&mut Ruled { root, constants: Vec::new() }, 14);
            building = start.elapsed().as_secs_f64();
            let mut kernel = Context::<Kernel>::new();
            let node = make(Defined { cell: block, root, type_, body });
            let time = timed(|| kernel.check(node).is_ok());
            questions = asked();
            time
        })
    });
    println!(
        "81,918 calls in a tree, no part drawn twice: direct {:.1} ms, rules {:.1} ms ({:.1}x), {} questions, {:.0} ns each; the term is built in {:.1} ms",
        direct_time * 1e3,
        rules_time * 1e3,
        rules_time / direct_time,
        questions,
        rules_time * 1e9 / questions as f64,
        building * 1e3
    );

    let (both_body, both_type) = both(&mut Direct);
    let constants = direct::Constants(vec![(direct::value(&both_type, &None, &nothing), direct::value(&both_body, &None, &nothing))]);
    let term = shared(&mut Direct, 20);
    let direct_time = best(3, || {
        timed(|| {
            let mut context = direct::Context::new(&constants);
            context.check(&term, &Rc::new(direct::Value::Natural)).is_ok()
        })
    });
    let rules_time = best(3, || {
        engine().run(|| {
            let mut kernel = Context::<Kernel>::new();
            let (block, root) = (cell(0), cell(0));
            let (body, type_) = both(&mut Ruled { root, constants: Vec::new() });
            assert!(kernel.check(make(Defined { cell: block, root, type_, body })).is_ok());
            let (user, root) = (cell(0), cell(0));
            let mut builds = Ruled { root, constants: vec![block] };
            let body = shared(&mut builds, 20);
            let node = make(Defined { cell: user, root, type_: builds.natural(), body });
            let time = timed(|| kernel.check(node).is_ok());
            questions = asked();
            time
        })
    });
    println!(
        "one part drawn once and used 1,048,576 times: direct {:.1} ms, rules {:.3} ms, {} questions",
        direct_time * 1e3,
        rules_time * 1e3,
        questions
    );
}

fn main() {
    let run = || {
        cases();
        the_faults();
        the_speed();
    };
    std::thread::Builder::new().stack_size(1 << 28).spawn(run).unwrap().join().unwrap();
}
