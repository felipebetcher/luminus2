//! A prototype of the compiler's rules as plain functions that answer a
//! closed list of questions: `rustc --edition 2024 -O main.rs && ./main`.
//!
//! `engine.rs` is what every law shares. `kernel.rs` says what is valid,
//! with three questions. `elaborator.rs` says how to arrive at a term,
//! with the same three and one more. `direct.rs` is a checker with no
//! rules, to measure against.

mod direct;
mod elaborator;
mod engine;
mod kernel;

use std::rc::Rc;
use std::time::Instant;

use elaborator::{Apply, Arrow, Backwards, Blank, Cases, Either, Elaborator, Found, Lambda, Name, Number, Universe};
use engine::{Body, Cell, Comparing, Context, Engine, Equal, Got, Rule, Step, Stop, Term, Type, Value, Written, asked, cell, make, write};
use kernel::{Call, Definition, Function, FunctionType, Kernel, Natural, Sort, Zero, admit};

fn said(stop: Stop) -> String {
    match stop {
        Stop::Wrong(why) => why.to_string(),
        Stop::Waits(cell) => format!("it waits for {cell:?}"),
        Stop::NoRule { question, about } => format!("no rule to {question} a {about}"),
        Stop::TooDeep => "too deep".to_string(),
    }
}

fn engine() -> Engine {
    let built =
        Engine::new(kernel::steps()).and_then(|engine| engine.law(kernel::rules())).and_then(|engine| engine.law(elaborator::rules()));
    built.unwrap_or_else(|faults| panic!("the rules are refused: {:?}", faults.0))
}

// ------------------------------------------------------- what is written

fn name(text: &'static str) -> Written {
    write(Name { text })
}
fn lambda(names: &[&'static str], body: Written) -> Written {
    names.iter().rev().fold(body, |body, &name| write(Lambda { name, body }))
}
fn apply(function: Written, arguments: &[Written]) -> Written {
    arguments.iter().fold(function, |function, &argument| write(Apply { function, argument }))
}
fn digits(value: u32) -> Written {
    write(Number { value })
}
fn sort() -> Written {
    write(Universe)
}
/// `function (binders) -> result`: one function, however many binders.
fn function(binders: &[(&'static str, Written)], result: Written) -> Written {
    binders.iter().rev().fold(result, |result, &(name, parameter)| write(Arrow { name, parameter, result }))
}

/// A program: what is written goes through the elaborator, and what the
/// elaborator hands on through the kernel.
#[derive(Default)]
struct Program {
    elaborator: Context<Elaborator>,
    kernel: Context<Kernel>,
}

impl Program {
    fn new() -> Program {
        let mut program = Program::default();
        elaborator::name(&mut program.elaborator, "Natural", make(Natural), make(Sort));
        elaborator::name(&mut program.elaborator, "Flag", make(kernel::Flag), make(Sort));
        program
    }

    /// Shows one block and what came of it. Where the kernel refuses it,
    /// the elaborator takes it back too.
    fn block(&mut self, text: &str, name: &'static str, type_: Written, body: Option<Written>) {
        let Program { elaborator, kernel } = self;
        let verdict = elaborator.attempt(|elaborator| {
            let definition =
                elaborator::define(elaborator, name, type_, body).map_err(|stop| format!("the elaborator has no term: {}", said(stop)))?;
            admit(kernel, definition).map_err(|stop| format!("refused by the kernel: {}", said(stop)))?;
            Ok("admitted".to_string())
        });
        println!("{text}\n      -> {}", verdict.unwrap_or_else(|refused: String| refused));
    }
}

// ---------------------------------------------------------- the elaborator

fn the_elaborator() {
    let mut program = Program::new();
    let natural = || name("Natural");
    let blank = || write(Blank);
    println!("== THE ELABORATOR: the same three questions its way, and Find. What it hands on, the kernel types again.");
    let polymorphic = || function(&[("A", sort()), ("x", name("A"))], name("A"));
    program.block("identity : function (A: Type, x: A) -> A = fn A x. x", "identity", polymorphic(), Some(lambda(&["A", "x"], name("x"))));
    println!("-- a blank, decided by comparing");
    program.block("three : Natural = identity _ 3", "three", natural(), Some(apply(name("identity"), &[blank(), digits(3)])));
    program.block(
        "ignore : function (A: Type) -> Natural = fn A. 0",
        "ignore",
        function(&[("A", sort())], natural()),
        Some(lambda(&["A"], digits(0))),
    );
    program.block("lost : Natural = ignore _", "lost", natural(), Some(apply(name("ignore"), &[blank()])));
    println!("-- Find: a term from its type alone");
    program.block(
        "constant : function (n: Natural) -> Natural = found",
        "constant",
        function(&[("n", natural())], natural()),
        Some(write(Found)),
    );
    program.block("pick : function (A: Type, x: A) -> A = fn A x. found", "pick", polymorphic(), Some(lambda(&["A", "x"], write(Found))));
    println!("-- a try that fails is taken back whole");
    let same = function(&[("A", sort()), ("x", name("A")), ("y", name("A"))], natural());
    program.block(
        "same : function (A: Type, x: A, y: A) -> Natural = fn A x y. 0",
        "same",
        same,
        Some(lambda(&["A", "x", "y"], digits(0))),
    );
    let first = apply(name("same"), &[blank(), digits(0), sort()]);
    program.block("tried : Natural = either (same _ 0 Type) 2", "tried", natural(), Some(write(Either { first, second: digits(2) })));
    println!("-- a comparison that waits for a blank is made when the blank is decided");
    let family = || function(&[("n", natural())], sort());
    let kind =
        lambda(&["n"], write(Cases { on: name("n"), zero: natural(), name: "m", successor: function(&[("x", natural())], natural()) }));
    program.block(
        "kind : function (n: Natural) -> Type = fn n. cases n { zero => Natural; successor m => function (x: Natural) -> Natural }",
        "kind",
        family(),
        Some(kind),
    );
    let takes = function(
        &[("P", family()), ("n", natural()), ("k", apply(name("kind"), &[name("n")])), ("p", apply(name("P"), &[name("n")]))],
        natural(),
    );
    program.block(
        "takes : function (P: function (n: Natural) -> Type, n: Natural, k: kind n, p: P n) -> Natural = fn P n k p. 0",
        "takes",
        takes,
        Some(lambda(&["P", "n", "k", "p"], digits(0))),
    );
    let waited = function(&[("P", family()), ("p", apply(name("P"), &[digits(0)]))], natural());
    let waits = lambda(&["P", "p"], apply(name("takes"), &[name("P"), blank(), digits(0), name("p")]));
    program.block(
        "waited : function (P: function (n: Natural) -> Type, p: P 0) -> Natural = fn P p. takes P _ 0 p",
        "waited",
        waited,
        Some(waits),
    );
    println!("-- an elaborator that is wrong: the kernel refuses what it hands on");
    let backwards = write(Backwards { function: apply(name("identity"), &[natural()]), argument: digits(3) });
    program.block("wrong : Natural = identity Natural 3, written with the two exchanged", "wrong", natural(), Some(backwards));
}

// ------------------------------------------------- rules that are refused

fn the_faults() {
    fn types_zero(_: Type<Zero>, _: &mut Context<Kernel>) -> Got<Value> {
        Ok(make(Natural))
    }
    fn zero_and_other(_: Equal<Zero, Value>, _: &mut Comparing<Kernel>) -> Got<()> {
        Ok(())
    }
    fn other_and_natural(_: Equal<Value, Natural>, _: &mut Comparing<Kernel>) -> Got<()> {
        Ok(())
    }
    fn call_of_anything(step: Step<Call<Value>, Value>) -> Value {
        step.made
    }
    let refused = |rules: Vec<Rule<Kernel>>| match Engine::new(kernel::steps()).and_then(|engine| engine.law(rules)) {
        Ok(_) => "built".to_string(),
        Err(faults) => faults.0.join("; "),
    };
    println!();
    println!("== RULES THAT CANNOT STAND are refused when the engine is built");
    println!("{}", refused(vec![Type::rule(types_zero), Type::rule(types_zero)]));
    println!("{}", refused(vec![Equal::rule(zero_and_other), Equal::rule(other_and_natural)]));
    println!("{}", Engine::new(vec![Step::rule(call_of_anything)]).err().map_or("built".to_string(), |faults| faults.0.join("; ")));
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

/// Terms of the kernel.
struct Ruled {
    constants: Vec<Cell>,
}

impl Builds for Ruled {
    type Term = Term;
    fn variable(&mut self, index: u32) -> Term {
        Term::variable(index)
    }
    fn constant(&mut self, name: usize) -> Term {
        Term::reference(self.constants[name])
    }
    fn call(&mut self, function: Term, argument: Term) -> Term {
        make(Call { function, argument })
    }
    fn function(&mut self, _: Term, body: Term) -> Term {
        make(Function { body: Body::under(body) })
    }
    fn function_type(&mut self, parameters: &[Term], result: Term) -> Term {
        parameters.iter().rev().fold(result, |result, &parameter| make(FunctionType { parameter, result: Body::under(result) }))
    }
    fn natural(&mut self) -> Term {
        make(Natural)
    }
    fn zero(&mut self) -> Term {
        make(Zero)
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
    println!("== SPEED against a checker written directly (the best of 5 runs; the two check the same language)");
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
            let block = cell(0);
            let (body, type_) = bound(&mut Ruled { constants: Vec::new() }, 14);
            building = start.elapsed().as_secs_f64();
            let mut kernel = Context::<Kernel>::default();
            let definition = Definition { cell: block, type_, body: Some(body) };
            let time = timed(|| admit(&mut kernel, definition).is_ok());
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
            let mut kernel = Context::<Kernel>::default();
            let block = cell(0);
            let (body, type_) = both(&mut Ruled { constants: Vec::new() });
            assert!(admit(&mut kernel, Definition { cell: block, type_, body: Some(body) }).is_ok());
            let body = shared(&mut Ruled { constants: vec![block] }, 20);
            let definition = Definition { cell: cell(0), type_: make(Natural), body: Some(body) };
            let time = timed(|| admit(&mut kernel, definition).is_ok());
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
        engine().run(the_elaborator);
        the_faults();
        the_speed();
    };
    std::thread::Builder::new().stack_size(1 << 28).spawn(run).unwrap().join().unwrap();
}
