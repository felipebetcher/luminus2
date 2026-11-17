//! A prototype of an engine built from plain functions (`engine.rs`),
//! a small language with dependent types written as such functions
//! (`language.rs`), and here: what the engine does shown on programs,
//! the same checker written directly, and the two timed.
//!
//! Build and run: `rustc --edition 2024 -O main.rs && ./main`.

mod engine;
mod language;

use engine::*;
use language::functions::{App, Lam, Pi};
use language::holes::Hole;
use language::numbers::{NatT, Num};
use language::pairs::{Fst, Pair, Sigma, Snd};
use language::stated::Ann;
use language::universe::TypeT;
use language::variables::Var;
use language::*;
use std::collections::HashMap;
use std::rc::Rc;
use std::time::Instant;

// ---------------------------------------------------------- a program
#[derive(Debug)]
enum T { Var(u32), Lam(Rc<T>), App(Rc<T>, Rc<T>), Pi(Rc<T>, Rc<T>), Sigma(Rc<T>, Rc<T>), Pair(Rc<T>, Rc<T>), Fst(Rc<T>), Snd(Rc<T>), Nat, Num(u64), Type, Ann(Rc<T>, Rc<T>), Hole(u32) }
fn r(t: T) -> Rc<T> { Rc::new(t) }

/// The pieces of a program: a part written once is one piece.
struct Loader<'e> { engine: &'e Engine, seen: HashMap<*const T, Piece>, alive: Vec<Rc<T>>, holes: HashMap<u32, Piece> }
impl<'e> Loader<'e> {
    fn new(engine: &'e Engine) -> Self { Loader { engine, seen: HashMap::new(), alive: Vec::new(), holes: HashMap::new() } }
    fn load(&mut self, term: &Rc<T>) -> Piece {
        if let Some(piece) = self.seen.get(&Rc::as_ptr(term)) { return *piece; }
        let e = self.engine;
        let piece = match &**term {
            T::Var(index) => e.make(Var(*index)),
            T::Lam(body) => { let body = self.load(body); e.make(Lam(body)) }
            T::App(f, a) => { let (f, a) = (self.load(f), self.load(a)); e.make(App(f, a)) }
            T::Pi(a, b) => { let (a, b) = (self.load(a), self.load(b)); e.make(Pi(a, b)) }
            T::Sigma(a, b) => { let (a, b) = (self.load(a), self.load(b)); e.make(Sigma(a, b)) }
            T::Pair(a, b) => { let (a, b) = (self.load(a), self.load(b)); e.make(Pair(a, b)) }
            T::Fst(p) => { let p = self.load(p); e.make(Fst(p)) }
            T::Snd(p) => { let p = self.load(p); e.make(Snd(p)) }
            T::Nat => e.make(NatT),
            T::Num(n) => e.make(Num(*n)),
            T::Type => e.make(TypeT),
            T::Ann(t, ty) => { let (t, ty) = (self.load(t), self.load(ty)); e.make(Ann(t, ty)) }
            T::Hole(name) => { let unknown = *self.holes.entry(*name).or_insert_with(|| e.fresh()); e.make(Hole(unknown)) }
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
    pub enum Sp { Nil, App(Rc<Sp>, Rc<V>), Fst(Rc<Sp>), Snd(Rc<Sp>) }
    pub enum V { Lam(Env, Rc<T>), Pi(Rc<V>, Env, Rc<T>), Sigma(Rc<V>, Env, Rc<T>), Pair(Rc<V>, Rc<V>), Nat, Num(u64), Type, Neutral(u32, Rc<Sp>) }
    pub struct Node { value: Rc<V>, rest: Env }
    pub type Env = Option<Rc<Node>>;
    #[derive(Clone)] pub struct Ctx { pub env: Env, pub types: Env, pub depth: u32 }
    type Got<X> = Result<X, &'static str>;
    fn bind(value: Rc<V>, rest: &Env) -> Env { Some(Rc::new(Node { value, rest: rest.clone() })) }
    fn var(level: u32) -> Rc<V> { Rc::new(V::Neutral(level, Rc::new(Sp::Nil))) }
    fn look(mut env: &Env, index: u32) -> Got<Rc<V>> {
        for _ in 0..index { env = &env.as_ref().ok_or("a variable no binder binds")?.rest; }
        Ok(env.as_ref().ok_or("a variable no binder binds")?.value.clone())
    }
    pub fn eval(term: &Rc<T>, env: &Env) -> Got<Rc<V>> {
        Ok(match &**term {
            T::Var(index) => look(env, *index)?,
            T::Lam(body) => Rc::new(V::Lam(env.clone(), body.clone())),
            T::App(f, a) => apply(&eval(f, env)?, eval(a, env)?)?,
            T::Pi(a, b) => Rc::new(V::Pi(eval(a, env)?, env.clone(), b.clone())),
            T::Sigma(a, b) => Rc::new(V::Sigma(eval(a, env)?, env.clone(), b.clone())),
            T::Pair(a, b) => Rc::new(V::Pair(eval(a, env)?, eval(b, env)?)),
            T::Fst(p) => first(&eval(p, env)?)?,
            T::Snd(p) => second(&eval(p, env)?)?,
            T::Nat => Rc::new(V::Nat),
            T::Num(n) => Rc::new(V::Num(*n)),
            T::Type => Rc::new(V::Type),
            T::Ann(t, _) => eval(t, env)?,
            T::Hole(_) => return Err("a hole"),
        })
    }
    fn apply(f: &Rc<V>, a: Rc<V>) -> Got<Rc<V>> {
        match &**f {
            V::Lam(env, body) => eval(body, &bind(a, env)),
            V::Neutral(head, spine) => Ok(Rc::new(V::Neutral(*head, Rc::new(Sp::App(spine.clone(), a))))),
            _ => Err("not a function"),
        }
    }
    fn first(p: &Rc<V>) -> Got<Rc<V>> {
        match &**p { V::Pair(a, _) => Ok(a.clone()), V::Neutral(h, s) => Ok(Rc::new(V::Neutral(*h, Rc::new(Sp::Fst(s.clone()))))), _ => Err("not a pair") }
    }
    fn second(p: &Rc<V>) -> Got<Rc<V>> {
        match &**p { V::Pair(_, b) => Ok(b.clone()), V::Neutral(h, s) => Ok(Rc::new(V::Neutral(*h, Rc::new(Sp::Snd(s.clone()))))), _ => Err("not a pair") }
    }
    fn same_spine(a: &Sp, b: &Sp, level: u32) -> Got<bool> {
        Ok(match (a, b) {
            (Sp::Nil, Sp::Nil) => true,
            (Sp::App(s, x), Sp::App(t, y)) => same(x, y, level)? && same_spine(s, t, level)?,
            (Sp::Fst(s), Sp::Fst(t)) | (Sp::Snd(s), Sp::Snd(t)) => same_spine(s, t, level)?,
            _ => false,
        })
    }
    pub fn same(a: &Rc<V>, b: &Rc<V>, level: u32) -> Got<bool> {
        Ok(match (&**a, &**b) {
            (V::Nat, V::Nat) | (V::Type, V::Type) => true,
            (V::Num(x), V::Num(y)) => x == y,
            (V::Neutral(h, s), V::Neutral(g, t)) => h == g && same_spine(s, t, level)?,
            (V::Pair(a1, b1), V::Pair(a2, b2)) => same(a1, a2, level)? && same(b1, b2, level)?,
            (V::Lam(e1, b1), V::Lam(e2, b2)) => same(&eval(b1, &bind(var(level), e1))?, &eval(b2, &bind(var(level), e2))?, level + 1)?,
            (V::Lam(e1, b1), V::Neutral(..)) => same(&eval(b1, &bind(var(level), e1))?, &apply(b, var(level))?, level + 1)?,
            (V::Neutral(..), V::Lam(e2, b2)) => same(&apply(a, var(level))?, &eval(b2, &bind(var(level), e2))?, level + 1)?,
            (V::Pi(d1, e1, b1), V::Pi(d2, e2, b2)) | (V::Sigma(d1, e1, b1), V::Sigma(d2, e2, b2)) =>
                same(d1, d2, level)? && same(&eval(b1, &bind(var(level), e1))?, &eval(b2, &bind(var(level), e2))?, level + 1)?,
            _ => false,
        })
    }
    fn extended(ctx: &Ctx, type_: Rc<V>) -> (Rc<V>, Ctx) {
        let v = var(ctx.depth);
        (v.clone(), Ctx { env: bind(v, &ctx.env), types: bind(type_, &ctx.types), depth: ctx.depth + 1 })
    }
    pub fn check(term: &Rc<T>, wanted: &Rc<V>, ctx: &Ctx) -> Got<()> {
        match (&**term, &**wanted) {
            (T::Lam(body), V::Pi(domain, env, cod)) => {
                let (v, inside) = extended(ctx, domain.clone());
                check(body, &eval(cod, &bind(v, env))?, &inside)
            }
            (T::Pair(a, b), V::Sigma(first, env, body)) => {
                check(a, first, ctx)?;
                check(b, &eval(body, &bind(eval(a, &ctx.env)?, env))?, ctx)
            }
            _ => if same(&infer(term, ctx)?, wanted, ctx.depth)? { Ok(()) } else { Err("the type found is not the type expected") },
        }
    }
    pub fn infer(term: &Rc<T>, ctx: &Ctx) -> Got<Rc<V>> {
        Ok(match &**term {
            T::Var(index) => look(&ctx.types, *index)?,
            T::App(f, a) => match &*infer(f, ctx)? {
                V::Pi(domain, env, cod) => { check(a, domain, ctx)?; eval(cod, &bind(eval(a, &ctx.env)?, env))? }
                _ => return Err("not a function"),
            },
            T::Pi(a, b) | T::Sigma(a, b) => {
                check(a, &Rc::new(V::Type), ctx)?;
                let (_, inside) = extended(ctx, eval(a, &ctx.env)?);
                check(b, &Rc::new(V::Type), &inside)?;
                Rc::new(V::Type)
            }
            T::Fst(p) => match &*infer(p, ctx)? { V::Sigma(first, _, _) => first.clone(), _ => return Err("not a pair") },
            T::Snd(p) => match &*infer(p, ctx)? {
                V::Sigma(_, env, body) => eval(body, &bind(first(&eval(p, &ctx.env)?)?, env))?,
                _ => return Err("not a pair"),
            },
            T::Nat | T::Type => Rc::new(V::Type),
            T::Num(_) => Rc::new(V::Nat),
            T::Ann(t, ty) => { check(ty, &Rc::new(V::Type), ctx)?; let ty = eval(ty, &ctx.env)?; check(t, &ty, ctx)?; ty }
            T::Lam(_) | T::Pair(..) | T::Hole(_) => return Err("no type found"),
        })
    }
}

// ---------------------------------------------------------- what is shown
fn shown<X>(got: &Got<X>) -> String {
    match got { Ok(_) => "yes".into(), Err(stop) => format!("{stop:?}") }
}

fn demos() {
    let engine = Engine::new((language::rules(), language::size::rules()));
    let empty = engine.intern(Empty);
    let top = engine.make(Context { env: empty, types: empty, depth: 0 });
    let zero = engine.intern(Level(0));
    let mut loader = Loader::new(&engine);
    let value = |piece: Piece| engine.ask::<Value>((piece, empty)).map(|value| value.0);
    println!("-- types that depend on values");
    let any_type = loader.load(&r(T::Sigma(r(T::Type), r(T::Var(0)))));      // a type, and a value of it
    let any_type = value(any_type).unwrap();
    let good = loader.load(&r(T::Pair(r(T::Nat), r(T::Num(3)))));
    let bad = loader.load(&r(T::Pair(r(T::Nat), r(T::Type))));
    println!("(Nat, 3)    : (A: Type, A)  -> {}", shown(&engine.ask::<Checked>((good, any_type, top))));
    println!("(Nat, Type) : (A: Type, A)  -> {}", shown(&engine.ask::<Checked>((bad, any_type, top))));
    let nat_to_nat = r(T::Pi(r(T::Nat), r(T::Nat)));
    let identity = r(T::Ann(r(T::Lam(r(T::Var(0)))), nat_to_nat.clone()));
    let call = loader.load(&r(T::App(identity.clone(), r(T::Num(5)))));
    let nat = value(loader.load(&r(T::Nat))).unwrap();
    println!("(fn x. x)(5) : Nat          -> {}", shown(&engine.ask::<Checked>((call, nat, top))));
    let (before, again) = (engine.ran.get(), engine.ask::<Checked>((call, nat, top)));
    println!("asked again                 -> {}, {} rules run", shown(&again), engine.ran.get() - before);
    println!("its value                   -> a number: {}", engine.get::<numbers::VNum>(value(call).unwrap()).map_or("no".into(), |n| n.0.to_string()));

    println!("-- a question waits on an unknown, and goes on when it is solved");
    let hole = r(T::Hole(1));
    let waits = loader.load(&r(T::App(hole.clone(), r(T::Num(1)))));           // ?f(1)
    let unknown = value(loader.load(&hole)).unwrap();
    let one = value(loader.load(&r(T::Num(1)))).unwrap();
    println!("the value of ?f(1)          -> {}", shown(&value(waits)));
    let function = value(loader.load(&r(T::Lam(r(T::Var(0)))))).unwrap();
    let left = engine.settle(vec![
        ("?f(1) is 1", Box::new(|ask: Ask| ask.the::<Same>((ask.the::<Value>((waits, empty))?.0, one, zero)).and_then(|same| if same == Same::Yes { Ok(()) } else { Err(Stop::Wrong("not the same")) }))),
        ("?f is fn x. x", Box::new(|ask: Ask| ask.the::<Same>((unknown, function, zero)).map(|_| ()))),
    ]);
    println!("two goals settled           -> {} left; the value of ?f(1) -> {}", left.len(), shown(&value(waits)));
    let never = loader.load(&r(T::App(r(T::Hole(2)), r(T::Num(1)))));
    let left = engine.settle(vec![("?g(1) has a value", Box::new(|ask: Ask| ask.the::<Value>((never, empty)).map(|_| ())))]);
    println!("a goal nothing solves       -> {left:?}");

    println!("-- what a comparison that fails solved is taken back");
    let a = r(T::Hole(3));
    let tried = value(loader.load(&r(T::Pair(a.clone(), r(T::Num(1)))))).unwrap();   // (?a, 1)
    let other = value(loader.load(&r(T::Pair(r(T::Num(7)), r(T::Num(2)))))).unwrap(); // (7, 2)
    let a = value(loader.load(&a)).unwrap();
    println!("(?a, 1) same as (7, 2)      -> {:?}; ?a solved: {}", engine.ask::<Same>((tried, other, zero)), engine.forced(a) != a);
    let fits = value(loader.load(&r(T::Pair(r(T::Num(7)), r(T::Num(1)))))).unwrap();  // (7, 1)
    println!("(?a, 1) same as (7, 1)      -> {:?}; ?a solved: {}", engine.ask::<Same>((tried, fits, zero)), engine.forced(a) != a);

    println!("-- an analysis added beside, which names no construct");
    println!("the size of (fn x. x)(5)    -> {:?}", engine.ask::<size::Size>(call));

    println!("-- a lambda checked against a type not known yet waits");
    let lambda = loader.load(&r(T::Lam(r(T::Var(0)))));
    let later = value(loader.load(&r(T::Hole(4)))).unwrap();
    println!("fn x. x : ?t                -> {}", shown(&engine.ask::<Checked>((lambda, later, top))));
    let arrow = value(loader.load(&nat_to_nat)).unwrap();
    engine.ask::<Same>((later, arrow, zero)).unwrap();
    println!("once ?t is Nat -> Nat       -> {}", shown(&engine.ask::<Checked>((lambda, later, top))));
}

// rules that do not make an engine: refused where it is built
mod faulty {
    use crate::engine::*;
    use crate::language::{Level, Same};
    pub struct VBool(pub bool);
    impl Kind for VBool { const NAME: &'static str = "VBool"; const CLASS: Class = Class::Value; }
    pub struct VText;
    impl Kind for VText { const NAME: &'static str = "VText"; const CLASS: Class = Class::Value; }
    fn text_any(_: &VText, _: &Known, _: &Level) -> Same { Same::No }
    fn any_bool(_: &Known, _: &VBool, _: &Level) -> Same { Same::No }
    fn same_text(_: &VText, _: &VText, _: &Level) -> Same { Same::Yes }
    pub fn rules() -> Set { set((text_any, any_bool, same_text)) }
    #[derive(Clone, Debug)] pub struct Loop;
    impl Answer for Loop { const NAME: &'static str = "Loop"; }
    fn loops(text: &At<VText>, ask: Ask) -> Got<Loop> { ask.the(text.piece) }
    pub fn looping() -> Set { set((loops, same_text)) }
}

fn faults() {
    println!("-- rules that do not make an engine are refused where it is built");
    std::panic::set_hook(Box::new(|_| {}));
    let built = std::panic::catch_unwind(|| { Engine::new((language::rules(), faulty::rules())); });
    let _ = std::panic::take_hook();
    let message = built.err().and_then(|panic| panic.downcast_ref::<String>().cloned()).unwrap_or_default();
    for line in message.lines() { println!("{line}"); }
    println!("-- a question asked inside its own answer");
    let engine = Engine::new((language::variables::rules(), language::holes::rules(), faulty::looping(), language::functions::rules(), language::pairs::rules(), language::numbers::rules(), language::universe::rules(), language::stated::rules()));
    let text = engine.make(faulty::VText);
    println!("Loop of a text              -> {:?}", engine.ask::<faulty::Loop>(text));
}

// ---------------------------------------------------------- how fast
fn tree(depth: u32, next: &mut u64) -> (Rc<T>, Rc<T>) {
    if depth == 0 {
        *next += 1;
        let identity = r(T::Ann(r(T::Lam(r(T::Var(0)))), r(T::Pi(r(T::Nat), r(T::Nat)))));
        return (r(T::App(identity, r(T::Num(*next)))), r(T::Nat));
    }
    let (left, left_type) = tree(depth - 1, next);
    let (right, right_type) = tree(depth - 1, next);
    (r(T::Pair(left, right)), r(T::Sigma(left_type, right_type)))
}
fn shared(depth: u32) -> (Rc<T>, Rc<T>) {
    if depth == 0 { return tree(0, &mut 0); }
    let (below, below_type) = shared(depth - 1);
    (r(T::Pair(below.clone(), below)), r(T::Sigma(below_type.clone(), below_type)))
}
fn doubling(depth: u32) -> Rc<T> {
    let mut f = r(T::Lam(r(T::Var(0))));
    for _ in 0..depth { f = r(T::Lam(r(T::App(f.clone(), r(T::App(f, r(T::Var(0)))))))); }
    r(T::App(f, r(T::Num(0))))
}
fn best(times: u32, mut run: impl FnMut() -> bool) -> f64 {
    (0..times).map(|_| { let start = Instant::now(); assert!(run()); start.elapsed().as_secs_f64() }).fold(f64::MAX, f64::min)
}

fn speed() {
    println!("-- speed against the same checker written directly (the best of 3 runs)");
    let top = direct::Ctx { env: None, types: None, depth: 0 };
    let rules = |program: &dyn Fn(&Engine, &mut Loader) -> bool| {
        let mut asked = 0;
        let time = best(3, || {
            let engine = Engine::new(language::rules());
            let mut loader = Loader::new(&engine);
            let start = Instant::now();
            let ok = program(&engine, &mut loader);
            let _ = start;
            asked = engine.asked.get();
            ok
        });
        (time, asked)
    };
    let checked = |term: &Rc<T>, type_: &Rc<T>| {
        let (term, type_) = (term.clone(), type_.clone());
        move |engine: &Engine, loader: &mut Loader| {
            let empty = engine.intern(Empty);
            let context = engine.make(Context { env: empty, types: empty, depth: 0 });
            let (term, type_) = (loader.load(&term), loader.load(&type_));
            let type_ = engine.ask::<Value>((type_, empty)).unwrap().0;
            engine.ask::<Checked>((term, type_, context)).is_ok()
        }
    };
    let (term, type_) = tree(16, &mut 0);
    let direct_time = best(3, || direct::check(&term, &direct::eval(&type_, &None).unwrap(), &top).is_ok());
    let (rules_time, asked) = rules(&checked(&term, &type_));
    println!("65,536 calls in a tree, nothing shared: direct {:.0} ms, rules {:.0} ms ({:.1}x), {} questions, {:.0} ns each", direct_time * 1e3, rules_time * 1e3, rules_time / direct_time, asked, rules_time * 1e9 / asked as f64);
    let term = doubling(18);
    let direct_time = best(3, || direct::eval(&term, &None).is_ok());
    let (rules_time, asked) = rules(&|engine, loader| { let empty = engine.intern(Empty); let term = loader.load(&term); engine.ask::<Value>((term, empty)).is_ok() });
    println!("one computation repeated 262,144 times: direct {:.0} ms, rules {:.3} ms, {} questions", direct_time * 1e3, rules_time * 1e3, asked);
    let (term, type_) = shared(20);
    let direct_time = best(3, || direct::check(&term, &direct::eval(&type_, &None).unwrap(), &top).is_ok());
    let (rules_time, asked) = rules(&checked(&term, &type_));
    println!("one part written once and used 1,048,576 times: direct {:.0} ms, rules {:.3} ms, {} questions", direct_time * 1e3, rules_time * 1e3, asked);
}

fn main() {
    std::thread::Builder::new().stack_size(1 << 30).spawn(|| { demos(); faults(); speed(); }).unwrap().join().unwrap();
}
