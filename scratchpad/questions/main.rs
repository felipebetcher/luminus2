//! A prototype of the compiler's rules as plain functions that answer a
//! closed list of questions: `rustc --edition 2024 -O main.rs && ./main`.
//!
//! `engine.rs` is what every law shares. `kernel.rs` says what is valid,
//! with three questions. `elaborator.rs` says how to arrive at a term,
//! with the same three and one more. `levels.rs` is a state of the laws'
//! own. `direct.rs` is the same checker with no rules, to measure against.

mod direct;
mod elaborator;
mod engine;
mod kernel;
mod levels;

use std::rc::Rc;
use std::time::Instant;

use elaborator::{Apply, Arrow, Backwards, Blank, Cases, Either, Elaborator, Found, Lambda, Name, Number, Universe};
use engine::{
    Body, Cell, Engine, Environment, Equal, Got, Rule, Step, Stop, Term, Type, Value, Written, asked, cell, evaluate, fill, make, show,
    show_value, write,
};
use kernel::{Call, Definition, Function, FunctionType, Kernel, Mark, Match, Natural, Sort, Successor, Zero};
use levels::{Constraint, Level, above, named, zero};

// ------------------------------------------------------- terms, by hand

fn variable(index: u32) -> Term {
    Term::variable(index)
}
fn sort(level: Level) -> Term {
    make(Sort { level })
}
fn arrow(mark: Mark, parameter: Term, result: Term) -> Term {
    make(FunctionType { mark, parameter, result: Body::under(result) })
}
fn function(mark: Mark, parameter: Term, body: Term) -> Term {
    make(Function { mark, parameter, body: Body::under(body) })
}
fn call(function: Term, argument: Term) -> Term {
    make(Call { function, argument })
}
fn natural() -> Term {
    make(Natural)
}
fn number(value: u32) -> Term {
    (0..value).fold(make(Zero), |of, _| make(Successor { of }))
}
fn matched(on: Term, zero: Term, successor: Term) -> Term {
    make(Match { on, result: natural(), zero, successor: Body::under(successor) })
}

fn said<T>(got: &Got<T>) -> String {
    match got {
        Ok(_) => "valid".to_string(),
        Err(Stop::Wrong(why)) => format!("refused: {why}"),
        Err(Stop::Waits(cell)) => format!("waits for {cell:?}"),
        Err(Stop::NoRule { question, about }) => format!("refused: no rule to {question} a {about}"),
        Err(Stop::TooDeep) => "refused: too deep".to_string(),
    }
}

/// Shows the kernel a term of a type, as a definition with no name.
fn valid(kernel: &mut Kernel, constraints: Vec<Constraint>, body: Term, type_: Term) -> String {
    said(&kernel.accept(&Definition { cell: cell(0), constraints, type_, body }))
}

fn engine() -> Engine {
    let built =
        Engine::new(kernel::steps()).and_then(|engine| engine.law(kernel::rules())).and_then(|engine| engine.law(elaborator::rules()));
    built.unwrap_or_else(|faults| panic!("the rules are refused: {:?}", faults.0))
}

// -------------------------------------------------------------- the kernel

fn the_kernel() {
    use Mark::{Many, Once};
    let mut kernel = Kernel::default();
    let type_zero = || sort(zero());

    println!("== THE KERNEL: Type, Equal, Step");
    println!("-- a type may mention a value");
    let identity = function(Many, type_zero(), function(Many, variable(0), variable(0)));
    let identity_type = arrow(Many, type_zero(), arrow(Many, variable(0), variable(1)));
    println!("fn A. fn (x: A). x : (A: Type) -> A -> A             {}", valid(&mut kernel, vec![], identity, identity_type));
    let to_natural = arrow(Many, type_zero(), arrow(Many, variable(0), natural()));
    println!("fn A. fn (x: A). x : (A: Type) -> A -> Natural       {}", valid(&mut kernel, vec![], identity, to_natural));

    println!("-- a type is compared after it is computed");
    let double = cell(0);
    let twice = successor_twice(call(Term::reference(double), variable(0)));
    let body = function(Many, natural(), matched(variable(0), number(0), twice));
    let defined = kernel.accept(&Definition { cell: double, constraints: vec![], type_: arrow(Many, natural(), natural()), body });
    println!("double := fn n. match n {{ zero => zero; successor m => successor (successor (double m)) }}   {}", said(&defined));
    println!(
        "double 2 comes to                                    {}",
        show_value(evaluate(call(Term::reference(double), number(2)), Environment::EMPTY))
    );
    let family = arrow(Many, natural(), type_zero());
    let of_four = call(variable(0), number(4));
    let of_double = call(variable(0), call(Term::reference(double), number(2)));
    let keeps = function(Many, family, function(Many, of_four, variable(0)));
    let keeps_type = |result: u32| arrow(Many, family, arrow(Many, of_double, call(variable(1), number(result))));
    println!("fn P. fn (p: P 4). p : (P) -> P (double 2) -> P 4    {}", valid(&mut kernel, vec![], keeps, keeps_type(4)));
    println!("fn P. fn (p: P 4). p : (P) -> P (double 2) -> P 5    {}", valid(&mut kernel, vec![], keeps, keeps_type(5)));
    let one = arrow(Many, natural(), natural());
    let over = arrow(Many, one, type_zero());
    let wrapped = call(variable(1), function(Many, natural(), call(variable(1), variable(0))));
    let unwraps = function(Many, over, function(Many, one, function(Many, wrapped, variable(0))));
    let unwraps_type = |of: u32| arrow(Many, over, arrow(Many, one, arrow(Many, wrapped, call(variable(2), variable(of)))));
    println!("fn P. fn f. fn (p: P (fn x. f x)). p : ... -> P f     {}", valid(&mut kernel, vec![], unwraps, unwraps_type(1)));

    println!("-- a term that mentions no variable is typed once, alone; the type expected of it may mention one");
    let stuck = cell(0);
    let body =
        function(Many, natural(), make(Match { on: variable(0), result: type_zero(), zero: natural(), successor: Body::under(natural()) }));
    let family_of = kernel.accept(&Definition { cell: stuck, constraints: vec![], type_: arrow(Many, natural(), type_zero()), body });
    println!("family := fn n. match n {{ zero => Natural; successor m => Natural }}   {}", said(&family_of));
    let of = |index: u32| call(Term::reference(stuck), variable(index));
    let alone = function(Many, natural(), function(Many, of(0), variable(0)));
    let around = |result: u32| arrow(Many, natural(), arrow(Many, natural(), arrow(Many, of(0), of(result))));
    println!(
        "fn a. (fn x. fn (p: family x). p) : (a) -> (x) -> family x -> family x     {}",
        valid(&mut kernel, vec![], function(Many, natural(), alone), around(1))
    );
    println!(
        "fn a. (fn x. fn (p: family x). p) : (a) -> (x) -> family x -> family a     {}",
        valid(&mut kernel, vec![], function(Many, natural(), alone), around(2))
    );

    println!("-- levels of universes: a state the kernel defines, which the engine knows nothing of");
    let (lower, upper) = (named(1), named(2));
    let lifted = function(Many, sort(lower), variable(0));
    let lifted_type = arrow(Many, sort(lower), sort(upper));
    let below = Constraint { lower: 1, by: 0, upper: 2 };
    println!("fn (A: Type u1). A : Type u1 -> Type u2, no level declared     {}", valid(&mut kernel, vec![], lifted, lifted_type));
    println!("the same, with u1 <= u2 declared                     {}", valid(&mut kernel, vec![below], lifted, lifted_type));
    println!("Type u1 : Type u1+1                                  {}", valid(&mut kernel, vec![], sort(lower), sort(above(lower))));
    println!("Type u1 : Type u1                                    {}", valid(&mut kernel, vec![], sort(lower), sort(lower)));
    let circle = vec![Constraint { lower: 3, by: 1, upper: 4 }, Constraint { lower: 4, by: 0, upper: 3 }];
    println!("anything, with u3 < u4 and u4 <= u3 declared         {}", valid(&mut kernel, circle, number(0), natural()));

    println!("-- a value to use once: the kernel's own count, kept beside the open variables");
    let once = |body: Term| function(Once, natural(), body);
    let once_type = arrow(Once, natural(), natural());
    println!("fn once x. x                                         {}", valid(&mut kernel, vec![], once(variable(0)), once_type));
    println!("fn once x. zero                                      {}", valid(&mut kernel, vec![], once(number(0)), once_type));
    let two_once = arrow(Once, natural(), arrow(Once, natural(), natural()));
    let with_both = |body: Term| function(Many, two_once, once(body));
    let with_both_type = arrow(Many, two_once, once_type);
    let twice = call(call(variable(1), variable(0)), variable(0));
    println!("fn both. fn once x. both x x                         {}", valid(&mut kernel, vec![], with_both(twice), with_both_type));
    let each = function(Many, two_once, once(once(call(call(variable(2), variable(1)), variable(0)))));
    println!(
        "fn both. fn once x. fn once y. both x y              {}",
        valid(&mut kernel, vec![], each, arrow(Many, two_once, arrow(Once, natural(), once_type)))
    );
    let many = arrow(Many, natural(), natural());
    let kept = function(Many, many, once(call(variable(1), variable(0))));
    println!("fn (keep: Natural -> Natural). fn once x. keep x     {}", valid(&mut kernel, vec![], kept, arrow(Many, many, once_type)));
    let branches = |successor: Term| once(function(Many, natural(), matched(variable(0), variable(1), successor)));
    let branches_type = arrow(Once, natural(), arrow(Many, natural(), natural()));
    println!(
        "fn once x. fn n. match n {{ zero => x; successor m => x }}       {}",
        valid(&mut kernel, vec![], branches(variable(2)), branches_type)
    );
    println!(
        "fn once x. fn n. match n {{ zero => x; successor m => zero }}    {}",
        valid(&mut kernel, vec![], branches(number(0)), branches_type)
    );
    let in_type = function(Many, family, once(function(Many, call(variable(1), variable(0)), variable(1))));
    let in_type_type = arrow(Many, family, arrow(Once, natural(), arrow(Many, call(variable(1), variable(0)), natural())));
    println!("fn P. fn once x. fn (y: P x). x                      {}", valid(&mut kernel, vec![], in_type, in_type_type));
    let takes_once = arrow(Many, once_type, natural());
    let gives = function(Many, takes_once, call(variable(0), once(variable(0))));
    println!(
        "fn (keep: (once Natural -> Natural) -> Natural). keep (fn once y. y)     {}",
        valid(&mut kernel, vec![], gives, arrow(Many, takes_once, natural()))
    );

    println!("-- what a refused definition declared is taken back, with the answers kept under it");
    let (lower, upper) = (named(5), named(6));
    let lifted = function(Many, sort(lower), variable(0));
    let lifted_type = arrow(Many, sort(lower), sort(upper));
    let below = Constraint { lower: 5, by: 0, upper: 6 };
    let filled = cell(0);
    fill(filled, evaluate(number(0), Environment::EMPTY)).expect("a cell just made is empty");
    let refused = kernel.accept(&Definition { cell: filled, constraints: vec![below], type_: lifted_type, body: lifted });
    println!("fn (A: Type u5). A : Type u5 -> Type u6, with u5 <= u6, in a cell that is filled     {}", said(&refused));
    println!("the same, with no level declared                     {}", valid(&mut kernel, vec![], lifted, lifted_type));
}

fn successor_twice(of: Term) -> Term {
    make(Successor { of: make(Successor { of }) })
}

// ---------------------------------------------------------- the elaborator

fn name(text: &'static str) -> Written {
    write(Name { text })
}
fn lambda(name: &'static str, body: Written) -> Written {
    write(Lambda { name, body })
}
fn to(name: &'static str, parameter: Written, result: Written) -> Written {
    write(Arrow { name, mark: Mark::Many, parameter, result })
}
fn apply(function: Written, arguments: &[Written]) -> Written {
    arguments.iter().fold(function, |function, &argument| write(Apply { function, argument }))
}
fn digits(value: u32) -> Written {
    write(Number { value })
}

/// Elaborates a definition and shows the kernel what came of it.
fn define(elaborator: &mut Elaborator, kernel: &mut Kernel, name: &'static str, type_: Written, body: Written) -> String {
    match elaborator.define(name, type_, body) {
        Err(stop) => format!("the elaborator has no term: {}", said::<()>(&Err(stop))),
        Ok(definition) => {
            let levels = if definition.constraints.is_empty() {
                String::new()
            } else {
                format!(", {} levels declared", definition.constraints.len())
            };
            format!("{}{}   -> the kernel: {}", show(definition.body), levels, said(&kernel.accept(&definition)))
        }
    }
}

fn the_elaborator() {
    let (mut elaborator, mut kernel) = (Elaborator::default(), Kernel::default());
    elaborator.name("Natural", natural(), make(Sort { level: zero() }));
    let universe = || write(Universe);
    let natural = || name("Natural");
    let blank = || write(Blank);

    println!();
    println!("== THE ELABORATOR: the same three questions its way, and Find. What it hands on, the kernel types again.");
    println!("-- names, and a function with the type expected of it");
    let polymorphic = to("A", universe(), to("x", name("A"), name("A")));
    println!(
        "identity : (A: Type) -> A -> A := fn A. fn x. x\n    {}",
        define(&mut elaborator, &mut kernel, "identity", polymorphic, lambda("A", lambda("x", name("x"))))
    );

    println!("-- a blank, decided by comparing");
    println!(
        "three : Natural := identity _ 3\n    {}",
        define(&mut elaborator, &mut kernel, "three", natural(), apply(name("identity"), &[blank(), digits(3)]))
    );
    println!(
        "ignore : (A: Type) -> Natural := fn A. 0\n    {}",
        define(&mut elaborator, &mut kernel, "ignore", to("A", universe(), natural()), lambda("A", digits(0)))
    );
    println!(
        "lost : Natural := ignore _\n    {}",
        define(&mut elaborator, &mut kernel, "lost", natural(), apply(name("ignore"), &[blank()]))
    );

    println!("-- levels that are not written: each `Type` gets a name, and comparing adds what must hold");
    println!("U : Type := Type\n    {}", define(&mut elaborator, &mut kernel, "U", universe(), universe()));
    println!("inside : U := U\n    {}", define(&mut elaborator, &mut kernel, "inside", name("U"), name("U")));

    println!("-- Find: a term from its type alone");
    println!(
        "constant : Natural -> Natural := found\n    {}",
        define(&mut elaborator, &mut kernel, "constant", to("n", natural(), natural()), write(Found))
    );
    println!(
        "pick : (A: Type) -> A -> A := fn A. fn x. found\n    {}",
        define(&mut elaborator, &mut kernel, "pick", polymorphic, lambda("A", lambda("x", write(Found))))
    );

    println!("-- a try that fails is taken back whole");
    let same_type = to("A", universe(), to("x", name("A"), to("y", name("A"), name("A"))));
    println!(
        "same : (A: Type) -> A -> A -> A := fn A. fn x. fn y. x\n    {}",
        define(&mut elaborator, &mut kernel, "same", same_type, lambda("A", lambda("x", lambda("y", name("x")))))
    );
    let first = apply(name("same"), &[blank(), digits(0), universe()]);
    println!(
        "tried : Natural := either (same _ 0 Type) 2\n    {}",
        define(&mut elaborator, &mut kernel, "tried", natural(), write(Either { first, second: digits(2) }))
    );

    println!("-- a comparison that waits for a blank is made when the blank is decided");
    let kind = lambda("n", write(Cases { on: name("n"), zero: natural(), name: "m", successor: to("x", natural(), natural()) }));
    println!(
        "kind : Natural -> Type := fn n. cases n {{ zero => Natural; successor m => Natural -> Natural }}\n    {}",
        define(&mut elaborator, &mut kernel, "kind", to("n", natural(), universe()), kind)
    );
    let family = || to("n", natural(), universe());
    let takes_type = to(
        "P",
        family(),
        to("n", natural(), to("k", apply(name("kind"), &[name("n")]), to("p", apply(name("P"), &[name("n")]), natural()))),
    );
    println!(
        "takes : (P: Natural -> Type) -> (n: Natural) -> kind n -> P n -> Natural := fn P. fn n. fn k. fn p. 0\n    {}",
        define(&mut elaborator, &mut kernel, "takes", takes_type, lambda("P", lambda("n", lambda("k", lambda("p", digits(0))))))
    );
    let waited_type = to("P", family(), to("p", apply(name("P"), &[digits(0)]), natural()));
    let waited = lambda("P", lambda("p", apply(name("takes"), &[name("P"), blank(), digits(0), name("p")])));
    println!(
        "waited : (P: Natural -> Type) -> P 0 -> Natural := fn P. fn p. takes P _ 0 p\n    {}",
        define(&mut elaborator, &mut kernel, "waited", waited_type, waited)
    );

    println!("-- an elaborator that is wrong: the kernel refuses what it hands on");
    let backwards = write(Backwards { function: apply(name("identity"), &[natural()]), argument: digits(3) });
    println!(
        "wrong : Natural := identity Natural 3, written with the two exchanged\n    {}",
        define(&mut elaborator, &mut kernel, "wrong", natural(), backwards)
    );
}

// ------------------------------------------------- rules that are refused

fn the_faults() {
    fn types_zero(_: Type<Zero>, _: &mut Kernel) -> Got<Value> {
        Ok(make(Natural))
    }
    fn zero_and_other(_: Equal<Zero, Value>, _: &mut levels::Declared) -> Got<()> {
        Ok(())
    }
    fn other_and_natural(_: Equal<Value, Natural>, _: &mut levels::Declared) -> Got<()> {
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
    fn arrow(&mut self, parameter: Self::Term, result: Self::Term) -> Self::Term;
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
    fn arrow(&mut self, parameter: Self::Term, result: Self::Term) -> Self::Term {
        Rc::new(direct::Term::FunctionType(parameter, result))
    }
    fn natural(&mut self) -> Self::Term {
        Rc::new(direct::Term::Natural)
    }
    fn zero(&mut self) -> Self::Term {
        Rc::new(direct::Term::Zero)
    }
}

struct Ruled {
    constants: Vec<Cell>,
}

impl Builds for Ruled {
    type Term = Term;
    fn variable(&mut self, index: u32) -> Term {
        variable(index)
    }
    fn constant(&mut self, name: usize) -> Term {
        Term::reference(self.constants[name])
    }
    fn call(&mut self, function: Term, argument: Term) -> Term {
        call(function, argument)
    }
    fn function(&mut self, parameter: Term, body: Term) -> Term {
        function(Mark::Many, parameter, body)
    }
    fn arrow(&mut self, parameter: Term, result: Term) -> Term {
        arrow(Mark::Many, parameter, result)
    }
    fn natural(&mut self) -> Term {
        natural()
    }
    fn zero(&mut self) -> Term {
        number(0)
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
    let (mut term, mut type_) = (tree(builds, depth, &mut 0), builds.natural());
    let natural = builds.natural();
    let one = builds.arrow(natural.clone(), natural.clone());
    let two = builds.arrow(natural.clone(), one.clone());
    let parameters = std::iter::repeat_n(natural, 16).chain(std::iter::repeat_n(one, 16)).chain([two]);
    for parameter in parameters {
        term = builds.function(parameter.clone(), term);
        type_ = builds.arrow(parameter, type_);
    }
    (term, type_)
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

/// `both : Natural -> Natural -> Natural := fn a. fn b. a`.
fn both<B: Builds>(builds: &mut B) -> (B::Term, B::Term) {
    let natural = builds.natural();
    let inner = builds.arrow(natural.clone(), natural.clone());
    let type_ = builds.arrow(natural.clone(), inner);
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
    println!("== SPEED against the same checker written directly (the best of 5 runs; the direct one keeps no levels and counts no uses)");
    let nothing = direct::Constants(Vec::new());
    let (term, type_) = bound(&mut Direct, 14);
    let direct_time = best(5, || {
        timed(|| {
            let mut context = direct::Context::new(&nothing);
            let type_ = direct::value(&type_, &None, &nothing);
            context.check(&term, &type_).is_ok()
        })
    });
    let mut questions = 0;
    let mut building = 0.0;
    let rules_time = best(5, || {
        engine().run(|| {
            let start = Instant::now();
            let (body, type_) = bound(&mut Ruled { constants: Vec::new() }, 14);
            building = start.elapsed().as_secs_f64();
            let mut kernel = Kernel::default();
            let time = timed(|| kernel.accept(&Definition { cell: cell(0), constraints: vec![], type_, body }).is_ok());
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
            let mut kernel = Kernel::default();
            let mut builds = Ruled { constants: vec![cell(0)] };
            let (body, type_) = both(&mut builds);
            assert!(kernel.accept(&Definition { cell: builds.constants[0], constraints: vec![], type_, body }).is_ok());
            let body = shared(&mut builds, 20);
            let time = timed(|| kernel.accept(&Definition { cell: cell(0), constraints: vec![], type_: natural(), body }).is_ok());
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
        engine().run(the_kernel);
        engine().run(the_elaborator);
        the_faults();
        the_speed();
    };
    std::thread::Builder::new().stack_size(1 << 28).spawn(run).unwrap().join().unwrap();
}
