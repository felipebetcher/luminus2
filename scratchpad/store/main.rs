//! A prototype of the compiler's rules over one store of questions and
//! answers: `rustc --edition 2024 -O main.rs && ./main`.
//!
//! `engine.rs` is what every feature shares. A feature is a file of plain
//! functions, and a plugin function that gives a language its rules, as a
//! Bevy plugin gives an app its systems: `typing.rs` is the base language
//! and what is valid of it, `elaborator.rs` how to arrive at a term. This
//! file is the one place that lists, for each language, its plugins, and
//! the cases each feature shows. `program.rs` runs a program through the
//! two languages; `direct.rs` is a checker with no rules, to measure
//! against.

#![recursion_limit = "512"]

mod classes;
mod derived;
mod direct;
mod elaborator;
mod engine;
mod equations;
mod generative;
mod levels;
mod opacity;
mod records;
mod program;
mod typing;

use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use engine::{Answered, App, Body, Cell, Cx, Engine, Language, Rules, Term, asked, cell, make};
#[cfg(twice)]
use typing::Type;
use typing::{Admit, Call, Defined, Flag, Function, FunctionType, Instance, Natural, Off, Read, Zero};

/// What is valid: the kernel's language.
pub struct Kernel;

impl Language for Kernel {
    fn build() -> impl Rules<Self> {
        App::new()
            .add_plugin(typing::kernel)
            .add_plugin(levels::kernel)
            .add_plugin(classes::kernel)
            .add_plugin(records::kernel)
            .add_plugin(opacity::rules)
            .add_plugin(equations::rules)
            .add_plugin(generative::kernel)
    }
}

/// How to arrive at a term: the elaborator's language.
pub struct Elaborator;

impl Language for Elaborator {
    fn build() -> impl Rules<Self> {
        App::new()
            .add_plugin(elaborator::elaborator)
            .add_plugin(levels::elaborator)
            .add_plugin(classes::elaborator)
            .add_plugin(records::elaborator)
            .add_plugin(opacity::rules)
            .add_plugin(equations::rules)
    }
}

/// The base alone.
pub struct Base;

impl Language for Base {
    fn build() -> impl Rules<Self> {
        App::new().add_plugin(typing::kernel)
    }
}

/// The cases of each feature.
fn cases() {
    engine().run(levels::cases::<Elaborator, Kernel>);
    engine().run(classes::cases::<Elaborator, Kernel>);
    engine().run(program::cases::<Elaborator, Kernel>);
    engine().run(opacity::cases::<Elaborator, Kernel>);
    engine().run(equations::cases::<Elaborator, Kernel>);
    engine().run(records::cases::<Elaborator, Kernel>);
    engine().run(generative::cases::<Elaborator, Kernel>);
}

/// The engine, tuned as the environment says: `FORGET` gives no answer
/// again, `LATEST` wakes the latest check first. No answer may change.
fn engine() -> Engine {
    let built = Engine::new();
    let tuning = engine::Tuning {
        remember: std::env::var_os("FORGET").is_none(),
        latest_first: std::env::var_os("LATEST").is_some(),
        ..engine::Tuning::default()
    };
    let built = built.tuned(tuning);
    built
}

/// Whether the functions measured run, over `Flag`, or are erased, over
/// `Natural`.
static RUNS: AtomicBool = AtomicBool::new(false);

fn runs() -> bool {
    RUNS.load(Ordering::Relaxed)
}

// ------------------------------------------------- rules that are refused

/// A language given the base and one rule more that answers what a rule
/// of the base answers: it does not compile (`rustc --cfg twice`).
#[cfg(twice)]
struct Twice;

#[cfg(twice)]
fn types_zero<L: Language>(_: Type, zero: Zero, _: &mut Cx<L>) -> typing::Typed<Zero> {
    Ok((zero, make(Natural)))
}

#[cfg(twice)]
impl Language for Twice {
    fn build() -> impl Rules<Self> {
        App::new().add_plugin(typing::kernel).by_parts(types_zero)
    }
}

/// A language given the base and one rule more that says what a call of
/// a function steps to: it does not compile either.
#[cfg(twice)]
struct TwiceStepped;

#[cfg(twice)]
fn calls_again<L: Language>(_: engine::Unfold, (call, _): (typing::Call<engine::Value>, typing::Function<engine::Value>), _: &mut Cx<L>) -> engine::Got<Option<engine::Value>> {
    Ok(Some(call.argument))
}

#[cfg(twice)]
impl Language for TwiceStepped {
    fn build() -> impl Rules<Self> {
        App::new().add_plugin(typing::kernel).answer(calls_again)
    }
}

fn the_faults() {
    println!();
    println!("== RULES THAT CANNOT STAND are refused when the engine is built");
    #[cfg(twice)]
    engine().run(|| Cx::<Twice>::new().ask(typing::Admit { block: make(Zero) }).ok());
    #[cfg(twice)]
    engine().run(|| Cx::<TwiceStepped>::new().ask(typing::Admit { block: make(Zero) }).ok());
    println!("two rules that type a `zero` do not compile (rustc --cfg twice)");
    println!("two rules that step a call of a function do not compile (rustc --cfg twice)");
    engine().run(classes::shown_to_the_base::<Base>);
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
    constants: Vec<(Cell, Cell)>,
}

impl Builds for Ruled {
    type Term = Term;
    fn variable(&mut self, index: u32) -> Term {
        Term::variable(index)
    }
    fn constant(&mut self, name: usize) -> Term {
        let (block, site) = self.constants[name];
        let instance = make(Instance { under: Term::reference(self.root), site });
        make(Read { definition: Term::reference(block), instance })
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

/// Shows a block to the kernel, and says why where it is refused.
fn admitted<L: Language>(kernel: &mut Cx<L>, node: Term) -> bool {
    kernel.ask(Admit { block: node }).map_err(|stop| panic!("refused: {}", program::said(stop))).is_ok()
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
    let (mut questions, mut building, mut kept) = (0, 0.0, (0, 0));
    let rules_time = best(5, || {
        engine().run(|| {
            let start = Instant::now();
            let (block, root) = (cell(0), cell(0));
            let (body, type_) = bound(&mut Ruled { root, constants: Vec::new() }, 14);
            building = start.elapsed().as_secs_f64();
            let mut kernel = Cx::<Kernel>::new();
            let node = make(Defined { cell: block, root, type_, body });
            let time = timed(|| admitted(&mut kernel, node));
            questions = asked();
            kept = kernel.kept();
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
    println!(
        "   the store keeps {} answers, {:.0} bytes each, {:.0} bytes and {:.2} answers for each call",
        kept.0,
        kept.1 as f64 / kept.0 as f64,
        kept.1 as f64 / 81_918.0,
        kept.0 as f64 / 81_918.0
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
            let mut kernel = Cx::<Kernel>::new();
            let (block, root) = (cell(0), cell(0));
            let (body, type_) = both(&mut Ruled { root, constants: Vec::new() });
            assert!(admitted(&mut kernel, make(Defined { cell: block, root, type_, body })));
            let (user, root) = (cell(0), cell(0));
            let mut builds = Ruled { root, constants: vec![(block, cell(0))] };
            let body = shared(&mut builds, 20);
            let node = make(Defined { cell: user, root, type_: builds.natural(), body });
            let before = asked();
            let time = timed(|| admitted(&mut kernel, node));
            questions = asked() - before;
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

// ------------------------------------------------- the forms, side by side

/// Typing alone.
struct Typed;

impl Language for Typed {
    fn build() -> impl Rules<Self> {
        App::new().add_plugin(typing::kernel)
    }
}

/// Typing and levels.
struct Leveled;

impl Language for Leveled {
    fn build() -> impl Rules<Self> {
        App::new().add_plugin(typing::kernel).add_plugin(levels::kernel)
    }
}

/// The tree: seconds to admit it, and what the store keeps.
fn tree_time<L: Language>() -> (f64, (usize, usize), u64) {
    engine().run(|| {
        let (block, root) = (cell(0), cell(0));
        let (body, type_) = bound(&mut Ruled { root, constants: Vec::new() }, 14);
        let mut kernel = Cx::<L>::new();
        let node = make(Defined { cell: block, root, type_, body });
        let before = asked();
        let time = timed(|| admitted(&mut kernel, node));
        (time, kernel.kept(), asked() - before)
    })
}

/// One part drawn once and used 1,048,576 times: seconds to admit it.
fn shared_time<L: Language>() -> (f64, (usize, usize), u64) {
    engine().run(|| {
        let mut kernel = Cx::<L>::new();
        let (block, root) = (cell(0), cell(0));
        let (body, type_) = both(&mut Ruled { root, constants: Vec::new() });
        assert!(admitted(&mut kernel, make(Defined { cell: block, root, type_, body })));
        let (user, root) = (cell(0), cell(0));
        let mut builds = Ruled { root, constants: vec![(block, cell(0))] };
        let body = shared(&mut builds, 20);
        let node = make(Defined { cell: user, root, type_: builds.natural(), body });
        let before = asked();
        let time = timed(|| admitted(&mut kernel, node));
        (time, kernel.kept(), asked() - before)
    })
}

/// The forms of the kernel on each workload, alternated inside each round.
fn bench() {
    type Measure = fn() -> (f64, (usize, usize), u64);
    let rounds: usize = std::env::var("ROUNDS").ok().and_then(|rounds| rounds.parse().ok()).unwrap_or(9);
    let forms: [(&str, Measure, Measure); 3] = [
        ("typing", tree_time::<Typed>, shared_time::<Typed>),
        ("+levels", tree_time::<Leveled>, shared_time::<Leveled>),
        ("+classes", tree_time::<Kernel>, shared_time::<Kernel>),
    ];
    let workloads = [("tree, erased (Natural)", false, true), ("tree, runs (Flag)", true, true), ("shared x1,048,576, erased", false, false), ("shared x1,048,576, runs", true, false)];
    let mut best = [[(f64::MAX, (0, 0), 0); 3]; 4];
    for _ in 0..rounds {
        for (at, &(_, flag, tree)) in workloads.iter().enumerate() {
            RUNS.store(flag, Ordering::Relaxed);
            for (form, &(_, in_tree, in_shared)) in forms.iter().enumerate() {
                let measured = if tree { in_tree() } else { in_shared() };
                if measured.0 < best[at][form].0 {
                    best[at][form] = measured;
                }
            }
        }
    }
    println!("best of {rounds} rounds, forms alternated inside each round; ms; questions asked; answers kept; bytes kept for each call");
    for (at, (name, _, tree)) in workloads.iter().enumerate() {
        println!("== {name}");
        for (form, (features, _, _)) in forms.iter().enumerate() {
            let (time, (answers, bytes), questions) = best[at][form];
            let calls = if *tree { 81_918.0 } else { 40.0 };
            println!("one store   {features:<9} {:>9.3}  {questions:>7}  {answers:>7}  {:>6.0}", time * 1e3, bytes as f64 / calls);
        }
    }
}

// ------------------------------------------------------------- sharing

/// The parts of a term, counted with no recursion.
fn counted(term: Term) -> usize {
    let (mut work, mut count) = (vec![term], 0);
    while let Some(term) = work.pop() {
        count += 1;
        work.extend(engine::parts(term));
    }
    count
}

fn the_sharing() {
    println!();
    println!("== SHARING: a store whose run is over is frozen, and read by threads with no lock");
    let built = engine();
    let node = built.run(|| {
        let (block, root) = (cell(0), cell(0));
        let (body, type_) = bound(&mut Ruled { root, constants: Vec::new() }, 10);
        let node = make(Defined { cell: block, root, type_, body });
        assert!(admitted(&mut Cx::<Kernel>::new(), node));
        node
    });
    let frozen = built.freeze(Vec::new());
    let counts: Vec<usize> = std::thread::scope(|threads| {
        let readers: Vec<_> = (0..2).map(|_| threads.spawn(|| frozen.read(|| counted(node)))).collect();
        readers.into_iter().map(|reader| reader.join().expect("a reader")).collect()
    });
    println!("a block of 5,118 calls, admitted, then frozen\n      -> two threads read it at once: {} and {} parts", counts[0], counts[1]);

    // Blocks admitted over a frozen store, each on a thread of its own,
    // and the same blocks admitted in one run.
    let identity = || program::function(&[("A", program::sort()), ("x", program::named("A"))], program::named("A"));
    let natural = || program::named("Natural");
    let blocks = || {
        let apply = |arguments: &[Term]| program::apply(program::named("identity"), arguments);
        [
            ("two", natural(), apply(&[natural(), program::digits(2)])),
            ("lifted", program::sort(), apply(&[program::sort(), program::sort()])),
            ("wrong", natural(), apply(&[program::named("Flag"), program::digits(2)])),
        ]
    };
    let alone: Vec<String> = engine().run(|| {
        let mut program = program::Program::<Elaborator, Kernel>::new();
        program.verdict("identity", identity(), Some(program::lambda(&["A", "x"], program::named("x"))));
        blocks().into_iter().map(|(name, type_, body)| program.verdict(name, type_, Some(body))).collect()
    });
    let built = engine();
    let answered = built.run(|| {
        let mut program = program::Program::<Elaborator, Kernel>::new();
        program.verdict("identity", identity(), Some(program::lambda(&["A", "x"], program::named("x"))));
        vec![Answered::from(program.elaborator), Answered::from(program.kernel)]
    });
    let base = built.freeze(answered);
    let over: Vec<String> = std::thread::scope(|threads| {
        let admitting: Vec<_> = (0..3)
            .map(|at| {
                let base = &base;
                threads.spawn(move || {
                    Engine::over(base).run(|| {
                        let (name, type_, body) = blocks().into_iter().nth(at).expect("a block");
                        program::Program::<Elaborator, Kernel>::over().verdict(name, type_, Some(body))
                    })
                })
            })
            .collect();
        admitting.into_iter().map(|thread| thread.join().expect("a thread that admits")).collect()
    });
    println!("identity : function (A: Type, x: A) -> A = fn A x. x, admitted, then frozen with what each context found");
    let texts = ["two : Natural = identity Natural 2", "lifted : Type = identity Type Type", "wrong : Natural = identity Flag 2"];
    for (text, (over, alone)) in texts.into_iter().zip(over.iter().zip(&alone)) {
        let same = if over == alone { "as in one run" } else { "UNLIKE ONE RUN" };
        println!("{text}, on a thread of its own over it\n      -> {over} ({same})");
    }
}

/// A term nested a million deep, evaluated on a small thread where no
/// stack may be taken: the loop makes its value, nesting nothing.
fn the_depth() {
    println!();
    println!("== DEPTH: evaluation is a loop with a stack of its own");
    let small = std::thread::Builder::new().stack_size(1 << 20).spawn(|| {
        let tuning = engine::Tuning { stack: 0, ..engine::Tuning::default() };
        engine().tuned(tuning).run(|| {
            let nested = (0..1_000_000).fold(make(Zero), |of, _| make(typing::Successor { of }));
            let mut value = Cx::<Kernel>::new().value(nested);
            let mut deep = 0;
            while let Some(successor) = value.is::<typing::Successor<engine::Value>>() {
                (value, deep) = (successor.of, deep + 1);
            }
            deep
        })
    });
    let deepest = small.expect("a thread").join().expect("the evaluation ends");
    println!("successor (successor (... 0)), nested 1,000,000 deep, evaluated on a thread of 1 MiB with no stack to take\n      -> a value {deepest} deep");
}

/// That a value is zero: a check that waits for a cell to be filled.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct IsZero {
    of: engine::Value,
}

impl engine::Question for IsZero {
    type Answer = ();
    type Subject = engine::Value;
    const NAME: &'static str = "is zero";
    fn subject(&self) -> engine::Value {
        self.of
    }
    fn otherwise<L: Language>(self, cx: &mut Cx<L>) -> engine::Got<()> {
        let value = cx.head(self.of)?;
        if value.is::<Zero>().is_some() {
            return Ok(());
        }
        match value.is::<engine::Waiting>() {
            Some(waiting) => cx.ask(engine::Filled { cell: waiting.cell }).map(|_| ()),
            None => Err(engine::refuse("not zero")),
        }
    }
}

/// An attempt answers for its own work: a check told around it that it
/// wakes is taken up around it.
fn the_attempts() {
    println!();
    println!("== ATTEMPTS: an attempt answers for its own work, and what it wakes around it is taken up there");
    let (inner, outer) = engine().run(|| {
        let mut cx = Cx::<Base>::new();
        let unknown = cell(0);
        let mut inner = String::new();
        let outer = cx.attempt(|cx| {
            let waiting = cx.value(Term::reference(unknown));
            cx.tell(IsZero { of: waiting }, ())?;
            let one = make(typing::Successor { of: make(Zero) });
            inner = match cx.attempt(|cx| cx.tell(engine::Filled { cell: unknown }, one)) {
                Ok(()) => "kept".to_string(),
                Err(stop) => format!("refused: {}", program::said(stop)),
            };
            Ok(())
        });
        (inner, outer.map_or_else(|stop| format!("refused: {}", program::said(stop)), |()| "kept".to_string()))
    });
    println!("a check waits for ?a to be zero; an attempt inside the one around it fills ?a with one\n      -> the attempt inside: {inner}; the one around it: {outer}");
}

/// Fills each hole from `at` on with a candidate, in order, each choice
/// an attempt for its hole followed by the rest: a choice that leaves no
/// candidate for a later hole is given up for the next. Where `asks`, the
/// last hole asks that the first be zero.
fn choose<L: Language>(cx: &mut Cx<L>, holes: &[Cell], at: usize, asks: bool, deepest: &mut usize) -> engine::Got<()> {
    let here = 0u8;
    *deepest = (*deepest).min(std::hint::black_box(&here) as *const u8 as usize);
    let Some(&hole) = holes.get(at) else { return Ok(()) };
    for candidate in [make(typing::Successor { of: make(Zero) }), make(Zero)] {
        let chosen = cx.attempt(|cx| {
            cx.tell(engine::Filled { cell: hole }, candidate)?;
            if asks && at + 1 == holes.len() {
                let first = cx.value(Term::reference(holes[0]));
                cx.tell(IsZero { of: first }, ())?;
            }
            choose(cx, holes, at + 1, asks, deepest)
        });
        match chosen {
            Ok(()) => return Ok(()),
            // A bound stops the search: it is no answer of the choice.
            Err(stop @ engine::Stop::Bound(_)) => return Err(stop),
            Err(_) => {}
        }
    }
    Err(engine::refuse("no candidate is left"))
}

/// Backtracking over holes with `attempt` as it is.
fn the_choices() {
    println!();
    println!("== CHOICES: holes filled in order, a later hole giving up an earlier choice");
    let (two, bytes) = engine().run(|| {
        let mut cx = Cx::<Base>::new();
        let holes = [cell(0), cell(0)];
        let mut deepest = usize::MAX;
        let two = choose(&mut cx, &holes, 0, true, &mut deepest).map(|()| cx.value(Term::reference(holes[0])).is::<Zero>().is_some());
        let holes: Vec<Cell> = (0..10_000).map(|_| cell(0)).collect();
        let here = 0u8;
        let top = std::hint::black_box(&here) as *const u8 as usize;
        let mut deepest = usize::MAX;
        let _ = choose(&mut cx, &holes, 0, false, &mut deepest);
        (two, (top - deepest) / holes.len())
    });
    println!("two holes, each `one` then `zero`; the second asks that the first be zero\n      -> the first is zero: {two:?}");
    println!("10,000 holes, the first candidate of each kept\n      -> each hole nests {bytes} bytes of the thread's stack");
    let tuning = engine::Tuning { stack: 1 << 20, ..engine::Tuning::default() };
    let bounded = engine().tuned(tuning).run(|| {
        let mut cx = Cx::<Base>::new();
        let holes: Vec<Cell> = (0..10_000).map(|_| cell(0)).collect();
        choose(&mut cx, &holes, 0, false, &mut usize::MAX.clone()).map_or_else(program::said, |()| "filled".to_string())
    });
    println!("the same, where the questions and attempts open may take 1 MiB of stack\n      -> {bounded}");
}

/// Whether the variable at level 0 is a `Natural`, tried in an attempt
/// whose failure is the answer `false`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct FirstIsNatural {
    key: engine::Value,
}

impl engine::Question for FirstIsNatural {
    type Answer = bool;
    type Subject = engine::Value;
    const NAME: &'static str = "first is natural";
    fn subject(&self) -> engine::Value {
        self.key
    }
    fn otherwise<L: Language>(self, cx: &mut Cx<L>) -> engine::Got<bool> {
        let natural = cx.attempt(|cx| {
            let type_ = cx.entry(0).ok_or(engine::refuse("no variable"))?;
            match cx.head(type_)?.is::<Natural>() {
                Some(_) => Ok(()),
                None => Err(engine::refuse("not natural")),
            }
        });
        Ok(natural.is_ok())
    }
}

/// Whether a value takes no step.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Stuck {
    of: engine::Value,
}

impl engine::Question for Stuck {
    type Answer = bool;
    type Subject = engine::Value;
    const NAME: &'static str = "stuck";
    fn subject(&self) -> engine::Value {
        self.of
    }
    fn otherwise<L: Language>(self, cx: &mut Cx<L>) -> engine::Got<bool> {
        Ok(cx.head(self.of)? == self.of)
    }
}

/// What the type of the variable at level 0 is, read in the scope of the
/// body of a function as typing asked it: a rule that rides on typing.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct FirstUnderBody {
    typed: typing::Type,
}

impl engine::Question for FirstUnderBody {
    type Answer = Option<engine::Value>;
    type Subject = Term;
    const NAME: &'static str = "first under body";
    fn subject(&self) -> Term {
        self.typed.of
    }
}

fn first_under_body<L: Language>(question: FirstUnderBody, function: Function<Term>, cx: &mut Cx<L>) -> engine::Got<Option<engine::Value>> {
    let typed = cx.parts(question.typed, function)?;
    cx.scope(|cx| {
        cx.under(&typed.body);
        Ok(cx.entry(0))
    })
}

/// The base and a rule that rides on typing.
struct Riding;

impl Language for Riding {
    fn build() -> impl Rules<Self> {
        App::new().add_plugin(typing::kernel).answer(first_under_body)
    }
}

/// A fact whose join refuses one where it holds two, and keeps the higher
/// of two otherwise.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Odd;

impl engine::Question for Odd {
    type Answer = u32;
    type Subject = ();
    const NAME: &'static str = "odd";
    fn subject(&self) {}
    fn join(first: u32, second: u32) -> engine::Got<u32> {
        if (first, second) == (2, 1) { Err(engine::refuse("one where two holds")) } else { Ok(first.max(second)) }
    }
}

/// Whether telling `Odd` one is accepted, tried and taken back.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct AcceptsOne {
    key: engine::Value,
}

impl engine::Question for AcceptsOne {
    type Answer = bool;
    type Subject = engine::Value;
    const NAME: &'static str = "accepts one";
    fn subject(&self) -> engine::Value {
        self.key
    }
    fn otherwise<L: Language>(self, cx: &mut Cx<L>) -> engine::Got<bool> {
        let tried: engine::Got<()> = cx.attempt(|cx| {
            cx.tell(Odd, 1)?;
            Err(engine::refuse("taken back"))
        });
        Ok(matches!(tried, Err(engine::Stop::Wrong(refusal)) if refusal.reason.to_string() == "taken back"))
    }
}

/// The type of the variable at level 1, where one is open.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct SecondType {
    key: engine::Value,
}

impl engine::Question for SecondType {
    type Answer = bool;
    type Subject = engine::Value;
    const NAME: &'static str = "second type";
    fn subject(&self) -> engine::Value {
        self.key
    }
    fn otherwise<L: Language>(self, cx: &mut Cx<L>) -> engine::Got<bool> {
        Ok(cx.entry(1).is_some())
    }
}

/// The head of a cycle: one where the variable at level 0 is a `Natural`,
/// two otherwise, and the highest of that and what its tail says.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct CycleHead {
    key: engine::Value,
}

impl engine::Question for CycleHead {
    type Answer = u32;
    type Subject = engine::Value;
    const NAME: &'static str = "cycle head";
    fn subject(&self) -> engine::Value {
        self.key
    }
    fn assumed(&self) -> Option<u32> {
        Some(0)
    }
    fn join(first: u32, second: u32) -> engine::Got<u32> {
        Ok(first.max(second))
    }
    fn otherwise<L: Language>(self, cx: &mut Cx<L>) -> engine::Got<u32> {
        let type_ = cx.entry(0).ok_or(engine::refuse("no variable"))?;
        let own = if cx.head(type_)?.is::<Natural>().is_some() { 1 } else { 2 };
        Ok(own.max(cx.ask(CycleTail { key: self.key })?))
    }
}

/// The tail of a cycle: what its head says.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct CycleTail {
    key: engine::Value,
}

impl engine::Question for CycleTail {
    type Answer = u32;
    type Subject = engine::Value;
    const NAME: &'static str = "cycle tail";
    fn subject(&self) -> engine::Value {
        self.key
    }
    fn assumed(&self) -> Option<u32> {
        Some(0)
    }
    fn join(first: u32, second: u32) -> engine::Got<u32> {
        Ok(first.max(second))
    }
    fn otherwise<L: Language>(self, cx: &mut Cx<L>) -> engine::Got<u32> {
        cx.ask(CycleHead { key: self.key })
    }
}

/// An answer is given again only where what it read gives the same: each
/// case answers the same with answers kept and with none.
fn the_records() {
    println!();
    println!("== MEMORY: an answer is given again only where what it read gives the same");
    let run = |remember: bool| {
        let tuning = engine::Tuning { remember, ..engine::Tuning::default() };
        engine().tuned(tuning).run(|| {
            let mut cx = Cx::<Base>::new();
            let key = make(Zero);
            let flag_first = cx.scope(|cx| {
                cx.bind(make(Flag))?;
                cx.ask(FirstIsNatural { key })
            });
            let natural_then = cx.scope(|cx| {
                cx.bind(make(Natural))?;
                cx.ask(FirstIsNatural { key })
            });
            let refined = cx.scope(|cx| {
                let n = cx.bind(make(Natural))?;
                let outside = cx.ask(Stuck { of: n })?;
                cx.refine(0, make(Zero))?;
                Ok((outside, cx.ask(Stuck { of: n })?))
            });
            let mut rider = Cx::<Riding>::new();
            let identity = make(Function { body: Body::under(Term::variable(0)) });
            let first = |rider: &mut Cx<Riding>, sort: engine::Value| {
                rider.scope(|cx| {
                    cx.bind(sort)?;
                    let expected = cx.value(make(FunctionType { first: true, parameter: Term::variable(0), result: Body::under(Term::variable(1)) }));
                    let typed = typing::Type { of: identity, expected: Some(expected) };
                    let read = cx.ask(FirstUnderBody { typed })?;
                    Ok(read.map(|type_| type_.name()))
                })
            };
            let (natural, flag) = (first(&mut rider, make(Natural)).ok(), first(&mut rider, make(Flag)).ok());
            let mut facts = Cx::<Base>::new();
            let told = facts.tell(Odd, 2).and_then(|()| {
                let two = facts.ask(AcceptsOne { key })?;
                facts.tell(Odd, 3)?;
                Ok((two, facts.ask(AcceptsOne { key })?))
            });
            let mut more = Cx::<Base>::new();
            let one = more.scope(|cx| {
                cx.bind(make(Natural))?;
                let one = cx.ask(SecondType { key })?;
                cx.bind(make(Natural))?;
                Ok((one, cx.ask(SecondType { key })?))
            });
            let cycle = more.scope(|cx| {
                cx.bind(make(Natural))?;
                cx.ask(CycleHead { key })
            });
            let tail = more.scope(|cx| {
                cx.bind(make(Flag))?;
                cx.ask(CycleTail { key })
            });
            format!(
                "{:?}, {:?}; {:?}; {:?}, {:?}; {:?}; {:?}; {:?}, {:?}",
                flag_first.ok(),
                natural_then.ok(),
                refined.ok(),
                natural,
                flag,
                told.ok(),
                one.ok(),
                cycle.ok(),
                tail.ok()
            )
        })
    };
    let (kept, forgotten) = (run(true), run(false));
    let same = if kept == forgotten { "the same" } else { "NOT THE SAME" };
    println!("a failed attempt that read a variable's type; a head found stuck, then refined; a rider on typing's parts of `fn x. x`, under `[A: Natural]` then `[A: Flag]`; telling one where two holds, then three; the type at level 1 under one variable, then two; a cycle's head under `[x: Natural]`, then its tail under `[x: Flag]`\n      -> kept: {kept}\n         forgotten: {forgotten}: {same}");
}

/// A fact that grows: the highest told.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Grows;

impl engine::Question for Grows {
    type Answer = u32;
    type Subject = ();
    const NAME: &'static str = "grows";
    fn subject(&self) {}
    fn join(first: u32, second: u32) -> engine::Got<u32> {
        Ok(first.max(second))
    }
}

/// A fact that grows with what a check read of `Grows`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Follows;

impl engine::Question for Follows {
    type Answer = u32;
    type Subject = ();
    const NAME: &'static str = "follows";
    fn subject(&self) {}
    fn join(first: u32, second: u32) -> engine::Got<u32> {
        Ok(first.max(second))
    }
}

/// A check that reads `Grows` and tells `Follows` what it read.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Copies {
    key: engine::Value,
}

impl engine::Question for Copies {
    type Answer = ();
    type Subject = engine::Value;
    const NAME: &'static str = "copies";
    fn subject(&self) -> engine::Value {
        self.key
    }
    fn otherwise<L: Language>(self, cx: &mut Cx<L>) -> engine::Got<()> {
        let read = cx.ask(Grows)?;
        cx.tell(Follows, read)
    }
}

/// A check that waits on a fact that grows is run again as it grows: the
/// order the fact is told in changes no answer.
fn the_waiting() {
    println!();
    println!("== WAITING: a check that read a fact that grows is run again as it grows");
    let told = |order: [u32; 2]| {
        engine().run(|| {
            let mut cx = Cx::<Base>::new();
            let key = make(Zero);
            cx.tell(Copies { key }, ())?;
            for value in order {
                cx.tell(Grows, value)?;
            }
            cx.ask(Follows)
        })
        .ok()
    };
    println!("a check waits on `Grows` and tells `Follows` what it read\n      -> told 1 then 2: {:?}; told 2 then 1: {:?}", told([1, 2]), told([2, 1]));
}

fn main() {
    RUNS.store(std::env::var_os("RUNS").is_some(), Ordering::Relaxed);
    let bench_only = std::env::args().nth(1).is_some_and(|argument| argument == "bench");
    let run = move || {
        if bench_only {
            return bench();
        }
        cases();
        the_faults();
        the_sharing();
        the_attempts();
        the_choices();
        the_records();
        the_waiting();
        the_depth();
        the_speed();
    };
    std::thread::Builder::new().stack_size(1 << 28).spawn(run).unwrap().join().unwrap();
}
