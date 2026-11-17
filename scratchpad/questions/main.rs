//! A prototype of an engine built from plain functions (`engine.rs`).
//! The law of a small language with dependent types is written on it
//! (`core.rs`), with what a valid program promises beside its types
//! (`analyses.rs`), and extensions that turn what a person writes into
//! terms of the law (`surface.rs`). Here: each shown on programs, the
//! same checker written directly, and the two timed.
//!
//! Build and run: `rustc --edition 2024 -O main.rs && ./main`.

#[macro_use]
mod engine;
mod analyses;
mod core;
mod surface;

use crate::analyses::{Accepted, Ends, Used};
use crate::core::definitions::{Definition, Mention};
use crate::core::functions::{Call, Function, FunctionType};
use crate::core::holes::Hole;
use crate::core::numbers::{MatchNumber, NaturalType, Successor, Zero};
use crate::core::pairs::{Pair, PairType, TakeFirst, TakeSecond};
use crate::core::sorts::Sort;
use crate::core::stated::Stated;
use crate::core::variables::Variable;
use crate::core::*;
use crate::engine::*;
use crate::surface::{Apply, Backwards, Blank, DefaultValue, Globals, Lambda, Name, Number, Resolved, Scope, Tuple, Unify, Write};
use std::collections::HashMap;
use std::rc::Rc;
use std::time::Instant;

// ---------------------------------------------------------- a finished program, as a person would draw it
enum T {
    Variable(u32), Function(Mark, Rc<T>), Call(Rc<T>, Rc<T>), FunctionType(Mark, Rc<T>, Rc<T>),
    PairType(Rc<T>, Rc<T>), Pair(Rc<T>, Rc<T>), TakeFirst(Rc<T>), TakeSecond(Rc<T>),
    Natural, Zero, Successor(Rc<T>), Match(Rc<T>, Rc<T>, Rc<T>), Sort, Stated(Rc<T>, Rc<T>), Mention(&'static str), Hole(u32),
}
fn variable(between: u32) -> Rc<T> { Rc::new(T::Variable(between)) }
fn function(body: Rc<T>) -> Rc<T> { Rc::new(T::Function(Mark::Many, body)) }
fn function_once(body: Rc<T>) -> Rc<T> { Rc::new(T::Function(Mark::Once, body)) }
fn call(function: Rc<T>, argument: Rc<T>) -> Rc<T> { Rc::new(T::Call(function, argument)) }
fn arrow(parameter: Rc<T>, result: Rc<T>) -> Rc<T> { Rc::new(T::FunctionType(Mark::Many, parameter, result)) }
fn arrow_once(parameter: Rc<T>, result: Rc<T>) -> Rc<T> { Rc::new(T::FunctionType(Mark::Once, parameter, result)) }
fn pair_type(first: Rc<T>, second: Rc<T>) -> Rc<T> { Rc::new(T::PairType(first, second)) }
fn pair(first: Rc<T>, second: Rc<T>) -> Rc<T> { Rc::new(T::Pair(first, second)) }
fn natural() -> Rc<T> { Rc::new(T::Natural) }
fn sort() -> Rc<T> { Rc::new(T::Sort) }
fn number(value: u32) -> Rc<T> { (0..value).fold(Rc::new(T::Zero), |of, _| Rc::new(T::Successor(of))) }
fn successor(of: Rc<T>) -> Rc<T> { Rc::new(T::Successor(of)) }
fn matched(scrutinee: Rc<T>, zero: Rc<T>, successor: Rc<T>) -> Rc<T> { Rc::new(T::Match(scrutinee, zero, successor)) }
fn stated(term: Rc<T>, type_: Rc<T>) -> Rc<T> { Rc::new(T::Stated(term, type_)) }
fn mention(name: &'static str) -> Rc<T> { Rc::new(T::Mention(name)) }
fn hole(name: u32) -> Rc<T> { Rc::new(T::Hole(name)) }

/// The pieces of a program: a part drawn once is one piece.
struct Loader<'e> { engine: &'e Engine, seen: HashMap<*const T, Piece>, alive: Vec<Rc<T>>, holes: HashMap<u32, Piece>, definitions: HashMap<&'static str, Piece> }
impl<'e> Loader<'e> {
    fn new(engine: &'e Engine) -> Self { Loader { engine, seen: HashMap::new(), alive: Vec::new(), holes: HashMap::new(), definitions: HashMap::new() } }
    fn unknown(&mut self, name: u32) -> Piece { *self.holes.entry(name).or_insert_with(|| self.engine.fresh()) }
    fn slot(&mut self, name: &'static str) -> Piece { *self.definitions.entry(name).or_insert_with(|| self.engine.fresh()) }
    fn define(&mut self, name: &'static str, type_: &Rc<T>, body: &Rc<T>) -> Piece {
        let slot = self.slot(name);
        let (type_, body) = (self.load(type_), self.load(body));
        let definition = self.engine.make(Definition { name, type_, body });
        self.engine.assign(slot, definition);
        definition
    }
    fn load(&mut self, term: &Rc<T>) -> Piece {
        if let Some(piece) = self.seen.get(&Rc::as_ptr(term)) { return *piece; }
        let e = self.engine;
        let piece = match &**term {
            T::Variable(between) => e.make(Variable { binders_between: *between }),
            T::Function(mark, body) => { let body = self.load(body); e.make(Function { mark: *mark, body }) }
            T::Call(f, a) => { let (function, argument) = (self.load(f), self.load(a)); e.make(Call { function, argument }) }
            T::FunctionType(mark, a, b) => { let (parameter, result) = (self.load(a), self.load(b)); e.make(FunctionType { mark: *mark, parameter, result }) }
            T::PairType(a, b) => { let (first, second) = (self.load(a), self.load(b)); e.make(PairType { first, second }) }
            T::Pair(a, b) => { let (first, second) = (self.load(a), self.load(b)); e.make(Pair { first, second }) }
            T::TakeFirst(p) => { let of = self.load(p); e.make(TakeFirst { of }) }
            T::TakeSecond(p) => { let of = self.load(p); e.make(TakeSecond { of }) }
            T::Natural => e.make(NaturalType),
            T::Zero => e.make(Zero),
            T::Successor(of) => { let of = self.load(of); e.make(Successor { of }) }
            T::Match(s, z, n) => { let (scrutinee, zero, successor) = (self.load(s), self.load(z), self.load(n)); e.make(MatchNumber { scrutinee, zero, successor }) }
            T::Sort => e.make(Sort),
            T::Stated(t, ty) => { let (term, type_) = (self.load(t), self.load(ty)); e.make(Stated { term, type_ }) }
            T::Mention(name) => { let definition = self.slot(name); e.make(Mention { definition }) }
            T::Hole(name) => { let unknown = self.unknown(*name); e.make(Hole { unknown }) }
        };
        self.seen.insert(Rc::as_ptr(term), piece);
        self.alive.push(term.clone());
        piece
    }
}

// ---------------------------------------------------------- the same checker, written directly
mod direct {
    use super::T;
    use std::rc::Rc;
    pub enum Step { None, Given(Rc<Step>, Rc<V>), First(Rc<Step>), Second(Rc<Step>) }
    pub enum V { Function(Env, Rc<T>), FunctionType(Rc<V>, Env, Rc<T>), PairType(Rc<V>, Env, Rc<T>), Pair(Rc<V>, Rc<V>), Natural, Zero, Successor(Rc<V>), Sort, Waiting(u32, Rc<Step>) }
    pub struct Node { value: Rc<V>, rest: Env }
    pub type Env = Option<Rc<Node>>;
    #[derive(Clone)] pub struct Context { pub environment: Env, pub types: Env, pub depth: u32 }
    type Got<X> = Result<X, &'static str>;
    fn bind(value: Rc<V>, rest: &Env) -> Env { Some(Rc::new(Node { value, rest: rest.clone() })) }
    fn parameter(depth: u32) -> Rc<V> { Rc::new(V::Waiting(depth, Rc::new(Step::None))) }
    fn look(mut env: &Env, between: u32) -> Got<Rc<V>> {
        for _ in 0..between { env = &env.as_ref().ok_or("a variable no binder binds")?.rest; }
        Ok(env.as_ref().ok_or("a variable no binder binds")?.value.clone())
    }
    pub fn value(term: &Rc<T>, env: &Env) -> Got<Rc<V>> {
        Ok(match &**term {
            T::Variable(between) => look(env, *between)?,
            T::Function(_, body) => Rc::new(V::Function(env.clone(), body.clone())),
            T::Call(f, a) => applied(&value(f, env)?, value(a, env)?)?,
            T::FunctionType(_, a, b) => Rc::new(V::FunctionType(value(a, env)?, env.clone(), b.clone())),
            T::PairType(a, b) => Rc::new(V::PairType(value(a, env)?, env.clone(), b.clone())),
            T::Pair(a, b) => Rc::new(V::Pair(value(a, env)?, value(b, env)?)),
            T::TakeFirst(p) => first(&value(p, env)?)?,
            T::TakeSecond(p) => second(&value(p, env)?)?,
            T::Natural => Rc::new(V::Natural),
            T::Zero => Rc::new(V::Zero),
            T::Successor(of) => Rc::new(V::Successor(value(of, env)?)),
            T::Sort => Rc::new(V::Sort),
            T::Stated(t, _) => value(t, env)?,
            T::Match(..) | T::Mention(_) | T::Hole(_) => return Err("not in the direct checker"),
        })
    }
    fn applied(f: &Rc<V>, a: Rc<V>) -> Got<Rc<V>> {
        match &**f {
            V::Function(env, body) => value(body, &bind(a, env)),
            V::Waiting(on, steps) => Ok(Rc::new(V::Waiting(*on, Rc::new(Step::Given(steps.clone(), a))))),
            _ => Err("not a function"),
        }
    }
    fn first(p: &Rc<V>) -> Got<Rc<V>> {
        match &**p { V::Pair(a, _) => Ok(a.clone()), V::Waiting(on, s) => Ok(Rc::new(V::Waiting(*on, Rc::new(Step::First(s.clone()))))), _ => Err("not a pair") }
    }
    fn second(p: &Rc<V>) -> Got<Rc<V>> {
        match &**p { V::Pair(_, b) => Ok(b.clone()), V::Waiting(on, s) => Ok(Rc::new(V::Waiting(*on, Rc::new(Step::Second(s.clone()))))), _ => Err("not a pair") }
    }
    fn same_steps(a: &Step, b: &Step, depth: u32) -> Got<bool> {
        Ok(match (a, b) {
            (Step::None, Step::None) => true,
            (Step::Given(s, x), Step::Given(t, y)) => same(x, y, depth)? && same_steps(s, t, depth)?,
            (Step::First(s), Step::First(t)) | (Step::Second(s), Step::Second(t)) => same_steps(s, t, depth)?,
            _ => false,
        })
    }
    pub fn same(a: &Rc<V>, b: &Rc<V>, depth: u32) -> Got<bool> {
        Ok(match (&**a, &**b) {
            (V::Natural, V::Natural) | (V::Sort, V::Sort) | (V::Zero, V::Zero) => true,
            (V::Successor(x), V::Successor(y)) => same(x, y, depth)?,
            (V::Waiting(h, s), V::Waiting(g, t)) => h == g && same_steps(s, t, depth)?,
            (V::Pair(a1, b1), V::Pair(a2, b2)) => same(a1, a2, depth)? && same(b1, b2, depth)?,
            (V::Function(e1, b1), V::Function(e2, b2)) => same(&value(b1, &bind(parameter(depth), e1))?, &value(b2, &bind(parameter(depth), e2))?, depth + 1)?,
            (V::Function(e1, b1), V::Waiting(..)) => same(&value(b1, &bind(parameter(depth), e1))?, &applied(b, parameter(depth))?, depth + 1)?,
            (V::Waiting(..), V::Function(e2, b2)) => same(&applied(a, parameter(depth))?, &value(b2, &bind(parameter(depth), e2))?, depth + 1)?,
            (V::FunctionType(d1, e1, b1), V::FunctionType(d2, e2, b2)) | (V::PairType(d1, e1, b1), V::PairType(d2, e2, b2)) =>
                same(d1, d2, depth)? && same(&value(b1, &bind(parameter(depth), e1))?, &value(b2, &bind(parameter(depth), e2))?, depth + 1)?,
            _ => false,
        })
    }
    fn inside(context: &Context, type_: Rc<V>) -> (Rc<V>, Context) {
        let v = parameter(context.depth);
        (v.clone(), Context { environment: bind(v, &context.environment), types: bind(type_, &context.types), depth: context.depth + 1 })
    }
    pub fn check(term: &Rc<T>, wanted: &Rc<V>, context: &Context) -> Got<()> {
        match (&**term, &**wanted) {
            (T::Function(_, body), V::FunctionType(parameter, env, result)) => {
                let (v, inside) = inside(context, parameter.clone());
                check(body, &value(result, &bind(v, env))?, &inside)
            }
            (T::Pair(a, b), V::PairType(first, env, body)) => {
                check(a, first, context)?;
                check(b, &value(body, &bind(value(a, &context.environment)?, env))?, context)
            }
            _ => if same(&type_of(term, context)?, wanted, context.depth)? { Ok(()) } else { Err("the type found is not the type expected") },
        }
    }
    pub fn type_of(term: &Rc<T>, context: &Context) -> Got<Rc<V>> {
        Ok(match &**term {
            T::Variable(between) => look(&context.types, *between)?,
            T::Call(f, a) => match &*type_of(f, context)? {
                V::FunctionType(parameter, env, result) => { check(a, parameter, context)?; value(result, &bind(value(a, &context.environment)?, env))? }
                _ => return Err("not a function"),
            },
            T::FunctionType(_, a, b) | T::PairType(a, b) => {
                check(a, &Rc::new(V::Sort), context)?;
                let (_, inside) = inside(context, value(a, &context.environment)?);
                check(b, &Rc::new(V::Sort), &inside)?;
                Rc::new(V::Sort)
            }
            T::TakeFirst(p) => match &*type_of(p, context)? { V::PairType(first, _, _) => first.clone(), _ => return Err("not a pair") },
            T::TakeSecond(p) => match &*type_of(p, context)? {
                V::PairType(_, env, body) => value(body, &bind(first(&value(p, &context.environment)?)?, env))?,
                _ => return Err("not a pair"),
            },
            T::Natural | T::Sort => Rc::new(V::Sort),
            T::Zero => Rc::new(V::Natural),
            T::Successor(of) => { check(of, &Rc::new(V::Natural), context)?; Rc::new(V::Natural) }
            T::Stated(t, ty) => { check(ty, &Rc::new(V::Sort), context)?; let ty = value(ty, &context.environment)?; check(t, &ty, context)?; ty }
            _ => return Err("no type found"),
        })
    }
}

// ---------------------------------------------------------- what is shown
fn shown<X>(got: &Got<X>) -> String {
    match got { Ok(_) => "yes".into(), Err(Stop::Wrong(why)) => format!("no: {why}"), Err(stop) => format!("{stop:?}") }
}
fn counted(value: Piece, engine: &Engine) -> Option<u32> {
    let mut count = 0;
    let mut value = value;
    while let Some(successor) = engine.entry::<core::numbers::SuccessorValue>(value) { (count, value) = (count + 1, successor.of); }
    engine.entry::<core::numbers::ZeroValue>(value).map(|_| count)
}

fn law() {
    let engine = Engine::new((core::rules(), analyses::rules()), surface::rules());
    let nothing = engine.intern(Nothing);
    let top = engine.intern(Context { environment: nothing, types: nothing, depth: 0 });
    let mut loader = Loader::new(&engine);
    let value = |piece: Piece| engine.ask(Value { term: piece, environment: nothing });

    println!("== THE LAW: what a valid program is");
    println!("-- types that depend on values");
    let any_type = value(loader.load(&pair_type(sort(), variable(0)))).unwrap();       // (A: Type, A)
    let good = loader.load(&pair(natural(), number(3)));
    let bad = loader.load(&pair(natural(), sort()));
    println!("(Natural, 3)    : (A: Type, A)   -> {}", shown(&engine.ask(Check { term: good, expected: any_type, context: top })));
    println!("(Natural, Type) : (A: Type, A)   -> {}", shown(&engine.ask(Check { term: bad, expected: any_type, context: top })));
    let (before, again) = (engine.ran.get(), engine.ask(Check { term: good, expected: any_type, context: top }));
    println!("asked again                      -> {}, {} rules run", shown(&again), engine.ran.get() - before);

    println!("-- each value used as its binder holds it (one rule, over the parts of every construct)");
    let uses = |loader: &mut Loader, term: Rc<T>| shown(&engine.ask(Used { term: loader.load(&term) }));
    println!("fn once x. x                     -> {}", uses(&mut loader, function_once(variable(0))));
    println!("fn once x. (x, x)                -> {}", uses(&mut loader, function_once(pair(variable(0), variable(0)))));
    println!("fn once x. zero                  -> {}", uses(&mut loader, function_once(number(0))));
    println!("fn once x. fn y. x               -> {}", uses(&mut loader, function_once(function(variable(1)))));
    let both = function(function_once(matched(variable(1), variable(0), variable(1))));
    let one = function(function_once(matched(variable(1), variable(0), number(0))));
    println!("match n {{ zero: x, successor: x }} -> {}", uses(&mut loader, both));
    println!("match n {{ zero: x, successor: 0 }} -> {}", uses(&mut loader, one));

    println!("-- each definition ends (one rule; the engine cuts the circle)");
    let numbers = arrow(natural(), natural());
    // double(n) = match n { zero: zero, successor m: successor(successor(double(m))) }
    let double = loader.define("double", &numbers, &function(matched(variable(0), number(0), successor(successor(call(mention("double"), variable(0)))))));
    let forever = loader.define("forever", &numbers, &function(call(mention("forever"), variable(0))));
    let ping = loader.define("ping", &numbers, &function(call(mention("pong"), variable(0))));
    loader.define("pong", &numbers, &function(call(mention("ping"), variable(0))));
    println!("double (calls itself on a smaller number) -> {}", shown(&engine.ask(Accepted { definition: double })));
    println!("forever (calls itself on the same number) -> {}", shown(&engine.ask(Ends { definition: forever })));
    println!("ping and pong (call each other)           -> {}", shown(&engine.ask(Ends { definition: ping })));
    let four = value(loader.load(&call(mention("double"), number(2)))).unwrap();
    println!("the value of double(2)                    -> {:?}", counted(four, &engine));

    println!();
    println!("== EXTENSIONS: what a person writes, turned into terms the law checks");
    let globals = engine.intern(Globals { text: "double", definition: double, rest: nothing });
    // the_same : (A: Type) -> A -> A
    let the_same = loader.define("the_same", &arrow(sort(), arrow(variable(0), variable(1))), &function(function(variable(0))));
    let globals = engine.intern(Globals { text: "the_same", definition: the_same, rest: globals });
    let scope = engine.intern(Scope { names: nothing, globals, context: top });
    let natural_type = value(loader.load(&natural())).unwrap();
    let source = |text: &'static str| engine.intern(Name { text });
    let literal = |value: u32| engine.intern(Number { value });
    // what a person wrote is valid where the law says so of the term written
    let valid = |source: Piece, expected: Piece| -> Got<Piece> {
        let goal = |engine: &Engine| engine.ask(Write { source, expected, scope }).map(|_| ());
        if let Some((_, stop)) = engine.settle(vec![("written", Box::new(goal))]).into_iter().next() { return Err(stop); }
        let written = engine.ask(Write { source, expected, scope })?;
        let term = engine.ask(Resolved { term: written.term, depth: engine.intern(Depth(0)) })?;
        engine.ask(Check { term, expected, context: top })?;
        engine.ask(Used { term })?;
        Ok(term)
    };

    println!("-- sugar: a tuple of any size is written as pairs");
    let triple_type = value(loader.load(&pair_type(natural(), pair_type(natural(), natural())))).unwrap();
    let triple = engine.intern(Tuple { parts: vec![literal(1), literal(2), literal(3)] });
    println!("(1, 2, 3) : (Natural, Natural, Natural)   -> {}", shown(&valid(triple, triple_type)));
    let wrong = engine.intern(Tuple { parts: vec![literal(1), source("Natural"), literal(3)] });
    println!("(1, Natural, 3) : the same type           -> {}", shown(&valid(wrong, triple_type)));

    println!("-- names, calls, and a function written against its type");
    let doubled = engine.intern(Apply { function: source("double"), argument: literal(3) });
    let term = valid(doubled, natural_type);
    println!("double(3) : Natural                       -> {}, value {:?}", shown(&term), term.ok().and_then(|term| counted(value(term).unwrap(), &engine)));
    let identity = engine.intern(Lambda { parameter: "x", once: true, body: source("x") });
    let once_type = value(loader.load(&arrow_once(natural(), natural()))).unwrap();
    println!("fn once x. x : once Natural -> Natural    -> {}", shown(&valid(identity, once_type)));
    let dropped = engine.intern(Lambda { parameter: "x", once: true, body: literal(0) });
    println!("fn once x. 0 : once Natural -> Natural    -> {}", shown(&valid(dropped, once_type)));

    println!("-- what is left out is found: the_same(_, 3)");
    let blank = engine.intern(Blank { unknown: engine.fresh() });
    let inferred = engine.intern(Apply { function: engine.intern(Apply { function: source("the_same"), argument: blank }), argument: literal(3) });
    println!("the_same(_, 3) : Natural                  -> {}", shown(&valid(inferred, natural_type)));
    let never = engine.intern(Blank { unknown: engine.fresh() });
    println!("_ : Natural, with nothing to find it by   -> {}", shown(&valid(never, natural_type)));

    println!("-- a question waits on an unknown, and goes on when it is solved");
    let later = value(loader.load(&hole(7))).unwrap();
    let lambda = engine.intern(Lambda { parameter: "x", once: false, body: source("x") });
    println!("fn x. x : ?t                              -> {}", shown(&engine.ask(Write { source: lambda, expected: later, scope })));
    let function_type = value(loader.load(&numbers)).unwrap();
    let zero = engine.intern(Depth(0));
    let left = engine.settle(vec![
        ("fn x. x : ?t", Box::new(|engine: &Engine| engine.ask(Write { source: lambda, expected: later, scope }).map(|_| ()))),
        ("?t is Natural -> Natural", Box::new(|engine: &Engine| engine.ask(Unify { left: later, right: function_type, depth: zero }).map(|_| ()))),
    ]);
    println!("with a second goal that solves ?t         -> {} left waiting", left.len());

    println!("-- what a comparison that fails solved is taken back");
    let tried = value(loader.load(&pair(hole(8), number(1)))).unwrap();    // (?a, 1)
    let a = value(loader.load(&hole(8))).unwrap();
    let (other, fits) = (value(loader.load(&pair(number(7), number(2)))).unwrap(), value(loader.load(&pair(number(7), number(1)))).unwrap());
    println!("(?a, 1) with (7, 2)                       -> {:?}; ?a solved: {}", engine.ask(Unify { left: tried, right: other, depth: zero }).unwrap(), engine.forced(a) != a);
    println!("(?a, 1) with (7, 1)                       -> {:?}; ?a solved: {}", engine.ask(Unify { left: tried, right: fits, depth: zero }).unwrap(), engine.forced(a) != a);

    println!("-- a term found by its type alone");
    let found = valid(engine.intern(DefaultValue), any_type);
    let first = found.clone().ok().and_then(|term| engine.entry::<Pair>(term)).map(|pair| (engine.entry::<NaturalType>(pair.first).is_some(), engine.entry::<Zero>(pair.second).is_some()));
    println!("default : (A: Type, A)                    -> {}, it is (Natural, zero): {:?}", shown(&found), first);

    println!("-- a wrong extension is refused by the law, not trusted");
    let pair_of_two = value(loader.load(&pair_type(sort(), natural()))).unwrap();       // (Type, Natural)
    let backwards = engine.intern(Backwards { first: source("Natural"), second: literal(1) });
    println!("the extension says it wrote it            -> {}", shown(&engine.ask(Write { source: backwards, expected: pair_of_two, scope })));
    println!("the law, of what it wrote                 -> {}", shown(&valid(backwards, pair_of_two)));
}

// rules that do not make an engine, and rules of the law that overstep
mod faulty {
    use crate::core::*;
    use crate::engine::*;
    use crate::question;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct TruthValue;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct TextValue;
    kinds!(Value: TruthValue, TextValue);
    fn text_and_any(_: Same<&TextValue, Known, Piece>) -> Verdict { Verdict::Different }
    fn any_and_truth(_: Same<Known, &TruthValue, Piece>) -> Verdict { Verdict::Different }
    fn same_text(_: Same<&TextValue, &TextValue, Piece>) -> Verdict { Verdict::Same }
    pub fn rules() -> Set { set((text_and_any, any_and_truth, same_text)) }
    fn an_extension_checks(_: Check<&crate::surface::Name, Known, Piece>) {}
    pub fn extension() -> Set { set((an_extension_checks,)) }
    question!(/// A rule of the law that tries what the law may not.
        Overstep<T> { on: T } -> ());
    fn the_law_solves(question: Overstep<&Unknown>) -> Got<()> { solve(question.on, make(Nothing)) }
    fn the_law_asks_an_extension(question: Overstep<Known>) -> Got<()> { ask(crate::surface::Default { type_: question.on }).map(|_| ()) }
    pub fn overstepping() -> Set { set((the_law_solves, the_law_asks_an_extension)) }
}

fn refused(build: impl FnOnce() -> Engine) {
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| { build(); }));
    let message = built.err().and_then(|panic| panic.downcast_ref::<String>().cloned()).unwrap_or_default();
    for line in message.lines().skip(1) { println!("{line}"); }
}

fn faults() {
    println!();
    println!("== RULES THAT DO NOT MAKE AN ENGINE are refused where it is built");
    std::panic::set_hook(Box::new(|_| {}));
    refused(|| Engine::new((core::rules(), faulty::rules()), ()));
    refused(|| Engine::new(core::rules(), faulty::extension()));
    let _ = std::panic::take_hook();
    println!("== A RULE OF THE LAW THAT OVERSTEPS is stopped where it runs");
    let engine = Engine::new((core::rules(), faulty::overstepping()), surface::rules());
    println!("it solves an unknown      -> {}", shown(&engine.ask(faulty::Overstep { on: engine.fresh() })));
    println!("it asks an extension      -> {}", shown(&engine.ask(faulty::Overstep { on: engine.intern(core::sorts::SortValue) })));
}

// ---------------------------------------------------------- how fast
fn tree(depth: u32, next: &mut u32) -> (Rc<T>, Rc<T>) {
    if depth == 0 {
        *next += 1;
        let identity = stated(function(variable(0)), arrow(natural(), natural()));
        return (call(identity, number(*next % 4)), natural());
    }
    let (left, left_type) = tree(depth - 1, next);
    let (right, right_type) = tree(depth - 1, next);
    (pair(left, right), pair_type(left_type, right_type))
}
fn shared(depth: u32) -> (Rc<T>, Rc<T>) {
    if depth == 0 { return tree(0, &mut 0); }
    let (below, below_type) = shared(depth - 1);
    (pair(below.clone(), below), pair_type(below_type.clone(), below_type))
}
fn best(times: u32, mut run: impl FnMut() -> bool) -> f64 {
    (0..times).map(|_| { let start = Instant::now(); assert!(run()); start.elapsed().as_secs_f64() }).fold(f64::MAX, f64::min)
}

fn speed() {
    println!();
    println!("== SPEED against the same checker written directly (the best of 3 runs)");
    let top = direct::Context { environment: None, types: None, depth: 0 };
    let rules = |term: &Rc<T>, type_: &Rc<T>, promises: bool| {
        let mut asked = 0;
        let time = best(3, || {
            let engine = Engine::new((core::rules(), analyses::rules()), surface::rules());
            let mut loader = Loader::new(&engine);
            let nothing = engine.intern(Nothing);
            let context = engine.intern(Context { environment: nothing, types: nothing, depth: 0 });
            let (term, type_) = (loader.load(term), loader.load(type_));
            let expected = engine.ask(Value { term: type_, environment: nothing }).unwrap();
            let ok = engine.ask(Check { term, expected, context }).is_ok() && (!promises || engine.ask(Used { term }).is_ok());
            asked = engine.asked.get();
            ok
        });
        (time, asked)
    };
    let (term, type_) = tree(16, &mut 0);
    let direct_time = best(3, || direct::check(&term, &direct::value(&type_, &None).unwrap(), &top).is_ok());
    let (rules_time, asked) = rules(&term, &type_, false);
    println!("65,536 calls in a tree, nothing shared: direct {:.0} ms, rules {:.0} ms ({:.1}x), {} questions, {:.0} ns each", direct_time * 1e3, rules_time * 1e3, rules_time / direct_time, asked, rules_time * 1e9 / asked as f64);
    let (with_uses, asked) = rules(&term, &type_, true);
    println!("the same, and how each value is used:   rules {:.0} ms, {} questions", with_uses * 1e3, asked);
    let (term, type_) = shared(20);
    let direct_time = best(3, || direct::check(&term, &direct::value(&type_, &None).unwrap(), &top).is_ok());
    let (rules_time, asked) = rules(&term, &type_, true);
    println!("one part drawn once and used 1,048,576 times: direct {:.0} ms, rules {:.3} ms, {} questions", direct_time * 1e3, rules_time * 1e3, asked);
}

fn main() {
    std::thread::Builder::new().stack_size(1 << 30).spawn(|| { law(); faults(); speed(); }).unwrap().join().unwrap();
}
