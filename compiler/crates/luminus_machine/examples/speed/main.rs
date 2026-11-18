//! The speed of the engine against a checker written directly, on the
//! term session #1034 measured the old prototype on: a tree of 81,918
//! calls under 33 binders. `cargo run --example speed` (the profile the
//! tests use) or `--release`.

#![feature(coroutines, coroutine_clone, coroutine_trait)]

mod direct;
mod lambda;

use std::rc::Rc;
use std::time::Instant;

use luminus_machine::{Ending, Machine};
use luminus_rules::{Rules, World, asked};

trait Builds {
    type Term: Clone;
    fn variable(&mut self, index: u32) -> Self::Term;
    fn constant(&mut self, name: usize) -> Self::Term;
    fn call(&mut self, function: Self::Term, argument: Self::Term) -> Self::Term;
    fn function(&mut self, parameter: Self::Term, body: Self::Term) -> Self::Term;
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
        parameters.iter().rev().fold(result, |result, parameter| {
            Rc::new(direct::Term::FunctionType(parameter.clone(), result))
        })
    }
    fn natural(&mut self) -> Self::Term {
        Rc::new(direct::Term::Natural)
    }
    fn zero(&mut self) -> Self::Term {
        Rc::new(direct::Term::Zero)
    }
}

struct Ruled;

impl Builds for Ruled {
    type Term = lambda::Term;
    fn variable(&mut self, index: u32) -> lambda::Term {
        lambda::term(lambda::TermNode::Variable(index))
    }
    /// The language as rules has no constants: `both` is the variable a
    /// function around the term binds.
    fn constant(&mut self, _: usize) -> lambda::Term {
        lambda::term(lambda::TermNode::Variable(0))
    }
    fn call(&mut self, function: lambda::Term, argument: lambda::Term) -> lambda::Term {
        lambda::term(lambda::TermNode::Call(function, argument))
    }
    fn function(&mut self, parameter: lambda::Term, body: lambda::Term) -> lambda::Term {
        lambda::term(lambda::TermNode::Function(parameter, body))
    }
    fn function_type(&mut self, parameters: &[lambda::Term], result: lambda::Term) -> lambda::Term {
        parameters.iter().rev().fold(result, |result, parameter| {
            lambda::term(lambda::TermNode::FunctionType(*parameter, result))
        })
    }
    fn natural(&mut self) -> lambda::Term {
        lambda::term(lambda::TermNode::Natural)
    }
    fn zero(&mut self) -> lambda::Term {
        lambda::term(lambda::TermNode::Zero)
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
    let (left, right) = (
        tree(builds, depth - 1, place),
        tree(builds, depth - 1, place),
    );
    let both = builds.variable(32);
    let half = builds.call(both, left);
    builds.call(half, right)
}

/// The tree with its variables bound, and its type.
fn bound<B: Builds>(builds: &mut B, depth: u32) -> (B::Term, B::Term) {
    let natural = builds.natural();
    let one = builds.function_type(std::slice::from_ref(&natural), natural.clone());
    let two = builds.function_type(&[natural.clone(), natural.clone()], natural.clone());
    let parameters: Vec<B::Term> = [two]
        .into_iter()
        .chain(std::iter::repeat_n(one, 16))
        .chain(std::iter::repeat_n(natural.clone(), 16))
        .collect();
    let body = tree(builds, depth, &mut 0);
    let term = parameters.iter().rev().fold(body, |body, parameter| {
        builds.function(parameter.clone(), body)
    });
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

/// `SPEED=rules`: only the rules on the tree, twenty times, for a
/// profiler.
fn rules_only() {
    let (term, type_) = bound(&mut Ruled, 14);
    for _ in 0..20 {
        let expected = lambda::types_of_empty(type_);
        let question = lambda::Check {
            term,
            context: lambda::empty(),
            expected,
        };
        let block = asked(question);
        let world = World::new(());
        let mut machine = Machine::conduct(
            luminus_rules::Nothing
                .rule(lambda::infer)
                .rule(lambda::check),
            &world,
            &[block],
        );
        assert_eq!(machine.run(u64::MAX), Ending::Done);
    }
}

fn main() {
    if std::env::var_os("SPEED").is_some_and(|only| only == "rules") {
        return std::thread::Builder::new()
            .stack_size(1 << 28)
            .spawn(rules_only)
            .expect("a thread")
            .join()
            .expect("the run");
    }
    let run = || {
        let nothing = direct::Constants(Vec::new());
        let (term, type_) = bound(&mut Direct, 14);
        let direct_time = best(5, || {
            let start = Instant::now();
            let mut context = direct::Context::new(&nothing);
            let type_ = direct::value(&type_, &None, &nothing);
            assert!(context.check(&term, &type_).is_ok());
            start.elapsed().as_secs_f64()
        });
        let zero = Ruled.zero();
        let zero_question = lambda::Check {
            term: zero,
            context: lambda::empty(),
            expected: lambda::natural(),
        };
        let world = World::new(());
        let mut machine = Machine::conduct(
            luminus_rules::Nothing
                .rule(lambda::infer)
                .rule(lambda::check),
            &world,
            &[asked(zero_question)],
        );
        assert_eq!(machine.run(1000), Ending::Done);
        assert!(
            matches!(machine.verdict(asked(zero_question)), Some(Ok(_))),
            "zero is a natural number"
        );
        let (term, type_) = bound(&mut Ruled, 14);
        let mut steps = 0;
        let rules_time = best(5, || {
            let start = Instant::now();
            let expected = lambda::types_of_empty(type_);
            let question = lambda::Check {
                term,
                context: lambda::empty(),
                expected,
            };
            let language = luminus_rules::Nothing
                .rule(lambda::infer)
                .rule(lambda::check);
            let block = asked(question);
            let world = World::new(());
            let mut machine = Machine::conduct(language, &world, &[block]);
            assert_eq!(machine.run(u64::MAX), Ending::Done);
            assert!(
                matches!(machine.verdict(block), Some(Ok(_))),
                "the term measured is valid"
            );
            steps = machine.steps_taken();
            start.elapsed().as_secs_f64()
        });
        println!(
            "81,918 calls in a tree under 33 binders: direct {:.1} ms, rules {:.1} ms ({:.1}x), {} steps, {:.0} ns a step; {} values made",
            direct_time * 1e3,
            rules_time * 1e3,
            rules_time / direct_time,
            steps,
            rules_time * 1e9 / steps as f64,
            lambda::values_made(),
        );

        let (both_body, both_type) = both(&mut Direct);
        let constants = direct::Constants(vec![(
            direct::value(&both_type, &None, &nothing),
            direct::value(&both_body, &None, &nothing),
        )]);
        let term = shared(&mut Direct, 20);
        let direct_time = best(3, || {
            let start = Instant::now();
            let mut context = direct::Context::new(&constants);
            assert!(
                context
                    .check(&term, &Rc::new(direct::Value::Natural))
                    .is_ok()
            );
            start.elapsed().as_secs_f64()
        });
        let (_, both_type) = both(&mut Ruled);
        let body = shared(&mut Ruled, 20);
        let natural = Ruled.natural();
        let term = Ruled.function(both_type, body);
        let type_ = Ruled.function_type(&[both_type], natural);
        let mut taken = 0;
        let rules_time = best(3, || {
            let start = Instant::now();
            let expected = lambda::types_of_empty(type_);
            let question = lambda::Check {
                term,
                context: lambda::empty(),
                expected,
            };
            let block = asked(question);
            let world = World::new(());
            let mut machine = Machine::conduct(
                luminus_rules::Nothing
                    .rule(lambda::infer)
                    .rule(lambda::check),
                &world,
                &[block],
            );
            assert_eq!(machine.run(u64::MAX), Ending::Done);
            assert!(
                matches!(machine.verdict(block), Some(Ok(_))),
                "the shared term is valid"
            );
            steps = machine.steps_taken();
            taken = machine.answers_taken();
            start.elapsed().as_secs_f64()
        });
        println!(
            "one part drawn once and used 1,048,576 times: direct {:.1} ms, rules {:.3} ms, {} steps, {} answers taken again",
            direct_time * 1e3,
            rules_time * 1e3,
            steps,
            taken,
        );
    };
    std::thread::Builder::new()
        .stack_size(1 << 28)
        .spawn(run)
        .expect("a thread")
        .join()
        .expect("the run");
}
