//! A small language with dependent types, written as rules alone: no
//! rule names another, and each construct is a block of plain functions.

use crate::engine::*;

macro_rules! kinds {
    ($class:ident: $($name:ident),*) => { $(impl Kind for $name { const NAME: &'static str = stringify!($name); const CLASS: Class = Class::$class; })* };
}

// ------------------------------------------------ what may be asked
/// The value of a term in an environment.
#[derive(Clone)] pub struct Value(pub Piece);
impl Answer for Value { const NAME: &'static str = "Value"; const COVERS: &'static [Cover] = &[Cover::Each(Class::Term)]; }
/// A function value given an argument.
#[derive(Clone)] pub struct Applied(pub Piece);
impl Answer for Applied { const NAME: &'static str = "Applied"; }
/// The first and the second of a pair value.
#[derive(Clone)] pub struct First(pub Piece);
impl Answer for First { const NAME: &'static str = "First"; }
#[derive(Clone)] pub struct Second(pub Piece);
impl Answer for Second { const NAME: &'static str = "Second"; }
/// Whether two values are the same, under a number of variables.
#[derive(Clone, Copy, PartialEq, Debug)] pub enum Same { Yes, No }
impl Answer for Same {
    const NAME: &'static str = "Same";
    const TRIED: bool = true;
    const COVERS: &'static [Cover] = &[Cover::Pair(Class::Value)];
    fn holds(&self) -> bool { *self == Same::Yes }
}
/// A term has a type in a context.
#[derive(Clone, Debug)] pub struct Checked;
impl Answer for Checked { const NAME: &'static str = "Checked"; }
/// The type of a term in a context.
#[derive(Clone)] pub struct Inferred(pub Piece);
impl Answer for Inferred { const NAME: &'static str = "Inferred"; }
/// The type of a call, by the type of what is called.
#[derive(Clone)] pub struct Called(pub Piece);
impl Answer for Called { const NAME: &'static str = "Called"; }
/// The type of the first and of the second of a term, by the type of the term.
#[derive(Clone)] pub struct FirstType(pub Piece);
impl Answer for FirstType { const NAME: &'static str = "FirstType"; }
#[derive(Clone)] pub struct SecondType(pub Piece);
impl Answer for SecondType { const NAME: &'static str = "SecondType"; }

/// How many of the variables around a term it reads: none where it is
/// closed, and then its value is the same in every environment.
#[derive(Clone, Copy)] pub struct Free(pub u32);
impl Answer for Free { const NAME: &'static str = "Free"; const COVERS: &'static [Cover] = &[Cover::Each(Class::Term)]; }
fn free(ask: Ask, terms: &[Piece], bound: u32) -> Got<u32> {
    let mut most = 0;
    for term in terms {
        most = most.max(ask.the::<Free>(*term)?.0.saturating_sub(bound));
    }
    Ok(most)
}
/// The environment a term is valued in: none where it reads none.
fn needed(ask: Ask, term: Piece, bound: u32, env: Piece) -> Got<Piece> {
    Ok(if free(ask, &[term], bound)? == 0 { ask.intern(Empty) } else { env })
}

// ------------------------------------------------ binding: shared pieces
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Empty;
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Bound { pub value: Piece, pub rest: Piece }
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Level(pub u32);
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Context { pub env: Piece, pub types: Piece, pub depth: u32 }
/// A variable no term binds a value to, by the number of binders around it.
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Rigid(pub u32);
/// What waits on a variable: the variable and what was done to it.
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Neutral { pub head: Piece, pub spine: Piece }
#[derive(Clone, PartialEq, Eq, Hash)] pub struct Spine { pub last: Piece, pub before: Piece }
kinds!(Other: Empty, Bound, Level, Context, Rigid, Spine);
kinds!(Value: Neutral);

pub fn variable(ask: Ask, level: u32) -> Piece {
    ask.intern(Neutral { head: ask.intern(Rigid(level)), spine: ask.intern(Empty) })
}
fn extended(ask: Ask, context: &Context, type_: Piece) -> (Piece, Piece) {
    let variable = variable(ask, context.depth);
    let inside = ask.intern(Context {
        env: ask.intern(Bound { value: variable, rest: context.env }),
        types: ask.intern(Bound { value: type_, rest: context.types }),
        depth: context.depth + 1,
    });
    (variable, inside)
}
fn all(ask: Ask, pairs: &[(Piece, Piece)], level: Piece) -> Got<Same> {
    for (left, right) in pairs {
        if ask.the::<Same>((*left, *right, level))? == Same::No {
            return Ok(Same::No);
        }
    }
    Ok(Same::Yes)
}

pub mod variables {
    use super::*;
    pub struct Var(pub u32);
    kinds!(Term: Var);
    fn value(var: &Var, env: &Bound, ask: Ask) -> Got<Value> {
        let (mut env, mut index) = (env, var.0);
        while index > 0 {
            env = ask.get::<Bound>(env.rest).ok_or(Stop::Wrong("a variable no binder binds"))?;
            index -= 1;
        }
        Ok(Value(env.value))
    }
    fn infer(var: &Var, context: &Context, ask: Ask) -> Got<Inferred> {
        let mut types = ask.get::<Bound>(context.types).ok_or(Stop::Wrong("a variable no binder binds"))?;
        for _ in 0..var.0 {
            types = ask.get::<Bound>(types.rest).ok_or(Stop::Wrong("a variable no binder binds"))?;
        }
        Ok(Inferred(types.value))
    }
    fn free_var(var: &Var) -> Free { Free(var.0 + 1) }
    fn same_rigid(left: &Rigid, right: &Rigid, _: &Level) -> Same { if left.0 == right.0 { Same::Yes } else { Same::No } }
    fn same_neutral(left: &Neutral, right: &Neutral, level: &At<Level>, ask: Ask) -> Got<Same> {
        all(ask, &[(left.head, right.head), (left.spine, right.spine)], level.piece)
    }
    fn same_spine(left: &Spine, right: &Spine, level: &At<Level>, ask: Ask) -> Got<Same> {
        all(ask, &[(left.last, right.last), (left.before, right.before)], level.piece)
    }
    fn same_empty(_: &Empty, _: &Empty, _: &Level) -> Same { Same::Yes }
    /// Two known pieces no rule compares are of two kinds: not the same.
    fn apart(_: &Known, _: &Known, _: &Level) -> Same { Same::No }
    pub fn rules() -> Set { set((value, infer, free_var, same_rigid, same_neutral, same_spine, same_empty, apart)) }
}

pub mod functions {
    use super::*;
    pub struct Lam(pub Piece);
    pub struct App(pub Piece, pub Piece);
    pub struct Pi(pub Piece, pub Piece);
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct VLam { pub env: Piece, pub body: Piece }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct VPi { pub domain: Piece, pub env: Piece, pub body: Piece }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Applies(pub Piece);
    kinds!(Term: Lam, App, Pi);
    kinds!(Value: VLam, VPi);
    kinds!(Other: Applies);

    fn free_lam(lam: &Lam, ask: Ask) -> Got<Free> { Ok(Free(free(ask, &[lam.0], 1)?)) }
    fn free_app(app: &App, ask: Ask) -> Got<Free> { Ok(Free(free(ask, &[app.0, app.1], 0)?)) }
    fn free_pi(pi: &Pi, ask: Ask) -> Got<Free> { Ok(Free(free(ask, &[pi.0], 0)?.max(free(ask, &[pi.1], 1)?))) }
    fn value_of_lam(lam: &Lam, env: &Piece, ask: Ask) -> Got<Value> { Ok(Value(ask.intern(VLam { env: needed(ask, lam.0, 1, *env)?, body: lam.0 }))) }
    fn value_of_pi(pi: &Pi, env: &Piece, ask: Ask) -> Got<Value> {
        let domain = ask.the::<Value>((pi.0, *env))?.0;
        Ok(Value(ask.intern(VPi { domain, env: needed(ask, pi.1, 1, *env)?, body: pi.1 })))
    }
    fn value_of_app(app: &App, env: &Piece, ask: Ask) -> Got<Value> {
        let function = ask.the::<Value>((app.0, *env))?.0;
        let argument = ask.the::<Value>((app.1, *env))?.0;
        Ok(Value(ask.the::<Applied>((function, argument))?.0))
    }
    fn body(ask: Ask, env: Piece, body: Piece, given: Piece) -> Got<Piece> {
        let env = needed(ask, body, 0, ask.intern(Bound { value: given, rest: env }))?;
        Ok(ask.the::<Value>((body, env))?.0)
    }
    // a use meets a making: the function is given its argument
    fn apply_lam(function: &VLam, argument: &Piece, ask: Ask) -> Got<Applied> { Ok(Applied(body(ask, function.env, function.body, *argument)?)) }
    // a use meets what waits: it waits too
    fn apply_neutral(function: &Neutral, argument: &Piece, ask: Ask) -> Applied {
        let spine = ask.intern(Spine { last: ask.intern(Applies(*argument)), before: function.spine });
        Applied(ask.intern(Neutral { head: function.head, spine }))
    }
    fn same_applies(left: &Applies, right: &Applies, level: &At<Level>, ask: Ask) -> Got<Same> { ask.the((left.0, right.0, level.piece)) }
    fn under(ask: Ask, level: &Level) -> (Piece, Piece) { (variable(ask, level.0), ask.intern(Level(level.0 + 1))) }
    fn same_lam(left: &VLam, right: &VLam, level: &Level, ask: Ask) -> Got<Same> {
        let (variable, inside) = under(ask, level);
        ask.the((body(ask, left.env, left.body, variable)?, body(ask, right.env, right.body, variable)?, inside))
    }
    // a function is the same as what waits where, given one variable, both are
    fn same_lam_neutral(left: &VLam, right: &At<Neutral>, level: &Level, ask: Ask) -> Got<Same> {
        let (variable, inside) = under(ask, level);
        ask.the((body(ask, left.env, left.body, variable)?, ask.the::<Applied>((right.piece, variable))?.0, inside))
    }
    fn same_neutral_lam(left: &At<Neutral>, right: &VLam, level: &Level, ask: Ask) -> Got<Same> {
        let (variable, inside) = under(ask, level);
        ask.the((ask.the::<Applied>((left.piece, variable))?.0, body(ask, right.env, right.body, variable)?, inside))
    }
    fn same_pi(left: &VPi, right: &VPi, level: &At<Level>, ask: Ask) -> Got<Same> {
        if ask.the::<Same>((left.domain, right.domain, level.piece))? == Same::No {
            return Ok(Same::No);
        }
        let (variable, inside) = under(ask, level);
        ask.the((body(ask, left.env, left.body, variable)?, body(ask, right.env, right.body, variable)?, inside))
    }
    fn check_lam(lam: &Lam, wanted: &VPi, context: &Context, ask: Ask) -> Got<Checked> {
        let (variable, inside) = extended(ask, context, wanted.domain);
        ask.the((lam.0, body(ask, wanted.env, wanted.body, variable)?, inside))
    }
    fn infer_pi(pi: &Pi, context: &At<Context>, ask: Ask) -> Got<Inferred> {
        let universe = ask.intern(crate::language::universe::VType);
        ask.the::<Checked>((pi.0, universe, context.piece))?;
        let domain = ask.the::<Value>((pi.0, context.env))?.0;
        let (_, inside) = extended(ask, context, domain);
        ask.the::<Checked>((pi.1, universe, inside))?;
        Ok(Inferred(universe))
    }
    fn infer_app(app: &App, context: &At<Context>, ask: Ask) -> Got<Inferred> {
        let function = ask.the::<Inferred>((app.0, context.piece))?.0;
        Ok(Inferred(ask.the::<Called>((function, app.1, context.piece))?.0))
    }
    // what is called is of a function type: no rule looks whether it is
    fn called(function: &VPi, argument: &Piece, context: &At<Context>, ask: Ask) -> Got<Called> {
        ask.the::<Checked>((*argument, function.domain, context.piece))?;
        let given = ask.the::<Value>((*argument, context.env))?.0;
        Ok(Called(body(ask, function.env, function.body, given)?))
    }
    pub fn rules() -> Set {
        set((
            set((free_lam, free_app, free_pi, value_of_lam, value_of_pi, value_of_app, apply_lam, apply_neutral)),
            set((same_applies, same_lam, same_lam_neutral, same_neutral_lam, same_pi)),
            set((check_lam, infer_pi, infer_app, called)),
        ))
    }
}

pub mod pairs {
    use super::*;
    pub struct Sigma(pub Piece, pub Piece);
    pub struct Pair(pub Piece, pub Piece);
    pub struct Fst(pub Piece);
    pub struct Snd(pub Piece);
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct VSigma { pub first: Piece, pub env: Piece, pub body: Piece }
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct VPair(pub Piece, pub Piece);
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Firsts;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct Seconds;
    kinds!(Term: Sigma, Pair, Fst, Snd);
    kinds!(Value: VSigma, VPair);
    kinds!(Other: Firsts, Seconds);

    fn free_sigma(sigma: &Sigma, ask: Ask) -> Got<Free> { Ok(Free(free(ask, &[sigma.0], 0)?.max(free(ask, &[sigma.1], 1)?))) }
    fn free_pair(pair: &Pair, ask: Ask) -> Got<Free> { Ok(Free(free(ask, &[pair.0, pair.1], 0)?)) }
    fn free_fst(fst: &Fst, ask: Ask) -> Got<Free> { Ok(Free(free(ask, &[fst.0], 0)?)) }
    fn free_snd(snd: &Snd, ask: Ask) -> Got<Free> { Ok(Free(free(ask, &[snd.0], 0)?)) }
    fn value_of_sigma(sigma: &Sigma, env: &Piece, ask: Ask) -> Got<Value> {
        let first = ask.the::<Value>((sigma.0, *env))?.0;
        Ok(Value(ask.intern(VSigma { first, env: needed(ask, sigma.1, 1, *env)?, body: sigma.1 })))
    }
    fn value_of_pair(pair: &Pair, env: &Piece, ask: Ask) -> Got<Value> {
        Ok(Value(ask.intern(VPair(ask.the::<Value>((pair.0, *env))?.0, ask.the::<Value>((pair.1, *env))?.0))))
    }
    fn value_of_fst(fst: &Fst, env: &Piece, ask: Ask) -> Got<Value> { Ok(Value(ask.the::<First>(ask.the::<Value>((fst.0, *env))?.0)?.0)) }
    fn value_of_snd(snd: &Snd, env: &Piece, ask: Ask) -> Got<Value> { Ok(Value(ask.the::<Second>(ask.the::<Value>((snd.0, *env))?.0)?.0)) }
    fn first_of_pair(pair: &VPair) -> First { First(pair.0) }
    fn second_of_pair(pair: &VPair) -> Second { Second(pair.1) }
    fn waits(ask: Ask, of: &Neutral, last: Piece) -> Piece {
        ask.intern(Neutral { head: of.head, spine: ask.intern(Spine { last, before: of.spine }) })
    }
    fn first_of_neutral(of: &Neutral, ask: Ask) -> First { First(waits(ask, of, ask.intern(Firsts))) }
    fn second_of_neutral(of: &Neutral, ask: Ask) -> Second { Second(waits(ask, of, ask.intern(Seconds))) }
    fn same_firsts(_: &Firsts, _: &Firsts, _: &Level) -> Same { Same::Yes }
    fn same_seconds(_: &Seconds, _: &Seconds, _: &Level) -> Same { Same::Yes }
    fn same_pair(left: &VPair, right: &VPair, level: &At<Level>, ask: Ask) -> Got<Same> {
        all(ask, &[(left.0, right.0), (left.1, right.1)], level.piece)
    }
    fn body(ask: Ask, sigma: &VSigma, given: Piece) -> Got<Piece> {
        let env = needed(ask, sigma.body, 0, ask.intern(Bound { value: given, rest: sigma.env }))?;
        Ok(ask.the::<Value>((sigma.body, env))?.0)
    }
    fn same_sigma(left: &VSigma, right: &VSigma, level: &At<Level>, ask: Ask) -> Got<Same> {
        if ask.the::<Same>((left.first, right.first, level.piece))? == Same::No {
            return Ok(Same::No);
        }
        let variable = variable(ask, level.0);
        ask.the((body(ask, left, variable)?, body(ask, right, variable)?, ask.intern(Level(level.0 + 1))))
    }
    // the type of the second depends on the value of the first
    fn check_pair(pair: &Pair, wanted: &VSigma, context: &At<Context>, ask: Ask) -> Got<Checked> {
        ask.the::<Checked>((pair.0, wanted.first, context.piece))?;
        let first = ask.the::<Value>((pair.0, context.env))?.0;
        ask.the((pair.1, body(ask, wanted, first)?, context.piece))
    }
    fn infer_sigma(sigma: &Sigma, context: &At<Context>, ask: Ask) -> Got<Inferred> {
        let universe = ask.intern(crate::language::universe::VType);
        ask.the::<Checked>((sigma.0, universe, context.piece))?;
        let first = ask.the::<Value>((sigma.0, context.env))?.0;
        let (_, inside) = extended(ask, context, first);
        ask.the::<Checked>((sigma.1, universe, inside))?;
        Ok(Inferred(universe))
    }
    fn infer_fst(fst: &Fst, context: &At<Context>, ask: Ask) -> Got<Inferred> {
        let of = ask.the::<Inferred>((fst.0, context.piece))?.0;
        Ok(Inferred(ask.the::<FirstType>(of)?.0))
    }
    fn infer_snd(snd: &Snd, context: &At<Context>, ask: Ask) -> Got<Inferred> {
        let of = ask.the::<Inferred>((snd.0, context.piece))?.0;
        Ok(Inferred(ask.the::<SecondType>((of, snd.0, context.piece))?.0))
    }
    fn first_type(of: &VSigma) -> FirstType { FirstType(of.first) }
    fn second_type(of: &VSigma, pair: &Piece, context: &Context, ask: Ask) -> Got<SecondType> {
        let first = ask.the::<First>(ask.the::<Value>((*pair, context.env))?.0)?.0;
        Ok(SecondType(body(ask, of, first)?))
    }
    pub fn rules() -> Set {
        set((
            set((free_sigma, free_pair, free_fst, free_snd)),
            set((value_of_sigma, value_of_pair, value_of_fst, value_of_snd)),
            set((first_of_pair, second_of_pair, first_of_neutral, second_of_neutral)),
            set((same_firsts, same_seconds, same_pair, same_sigma)),
            set((check_pair, infer_sigma, infer_fst, infer_snd, first_type, second_type)),
        ))
    }
}

pub mod numbers {
    use super::*;
    pub struct NatT;
    pub struct Num(pub u64);
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct VNat;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct VNum(pub u64);
    kinds!(Term: NatT, Num);
    kinds!(Value: VNat, VNum);
    fn free_nat(_: &NatT) -> Free { Free(0) }
    fn free_num(_: &Num) -> Free { Free(0) }
    fn value_of_nat(_: &NatT, _: &Piece, ask: Ask) -> Value { Value(ask.intern(VNat)) }
    fn value_of_num(num: &Num, _: &Piece, ask: Ask) -> Value { Value(ask.intern(VNum(num.0))) }
    fn same_nat(_: &VNat, _: &VNat, _: &Level) -> Same { Same::Yes }
    fn same_num(left: &VNum, right: &VNum, _: &Level) -> Same { if left.0 == right.0 { Same::Yes } else { Same::No } }
    fn infer_nat(_: &NatT, _: &Context, ask: Ask) -> Inferred { Inferred(ask.intern(crate::language::universe::VType)) }
    fn infer_num(_: &Num, _: &Context, ask: Ask) -> Inferred { Inferred(ask.intern(VNat)) }
    pub fn rules() -> Set { set((free_nat, free_num, value_of_nat, value_of_num, same_nat, same_num, infer_nat, infer_num)) }
}

pub mod universe {
    use super::*;
    pub struct TypeT;
    #[derive(Clone, PartialEq, Eq, Hash)] pub struct VType;
    kinds!(Term: TypeT);
    kinds!(Value: VType);
    fn free(_: &TypeT) -> Free { Free(0) }
    fn value(_: &TypeT, _: &Piece, ask: Ask) -> Value { Value(ask.intern(VType)) }
    fn same(_: &VType, _: &VType, _: &Level) -> Same { Same::Yes }
    fn infer(_: &TypeT, _: &Context, ask: Ask) -> Inferred { Inferred(ask.intern(VType)) }
    pub fn rules() -> Set { set((free, value, same, infer)) }
}

pub mod stated {
    use super::*;
    /// A term with the type it is stated to have.
    pub struct Ann(pub Piece, pub Piece);
    kinds!(Term: Ann);
    fn free_ann(ann: &Ann, ask: Ask) -> Got<Free> { Ok(Free(free(ask, &[ann.0, ann.1], 0)?)) }
    fn value(ann: &Ann, env: &Piece, ask: Ask) -> Got<Value> { ask.the((ann.0, *env)) }
    fn infer(ann: &Ann, context: &At<Context>, ask: Ask) -> Got<Inferred> {
        ask.the::<Checked>((ann.1, ask.intern(crate::language::universe::VType), context.piece))?;
        let type_ = ask.the::<Value>((ann.1, context.env))?.0;
        ask.the::<Checked>((ann.0, type_, context.piece))?;
        Ok(Inferred(type_))
    }
    /// A term no rule checks against the type expected: its type is
    /// found, and is the type expected.
    fn check_by_its_type(term: &Piece, wanted: &Known, context: &At<Context>, ask: Ask) -> Got<Checked> {
        let found = ask.the::<Inferred>((*term, context.piece))?.0;
        match ask.the::<Same>((found, wanted.0, ask.intern(Level(context.depth))))? {
            Same::Yes => Ok(Checked),
            Same::No => Err(Stop::Wrong("the type found is not the type expected")),
        }
    }
    pub fn rules() -> Set { set((free_ann, value, infer, check_by_its_type)) }
}

pub mod holes {
    use super::*;
    /// A `_` of the source: the unknown it stands for.
    pub struct Hole(pub Piece);
    kinds!(Term: Hole);
    fn free(_: &Hole) -> Free { Free(0) }
    fn value(hole: &Hole, _: &Piece) -> Value { Value(hole.0) }
    fn check(_: &Hole, _: &Known, _: &Context) -> Checked { Checked }
    fn solve_left(unknown: &Unknown, other: &Piece, _: &Level, ask: Ask) -> Same {
        if ask.get::<Unknown>(*other).is_none_or(|other| other.0 != unknown.0) {
            ask.solve(unknown, *other);
        }
        Same::Yes
    }
    fn solve_right(other: &Known, unknown: &Unknown, _: &Level, ask: Ask) -> Same {
        ask.solve(unknown, other.0);
        Same::Yes
    }
    pub fn rules() -> Set { set((free, value, check, solve_left, solve_right)) }
}

/// An analysis, added beside the constructs and naming none of them
/// but by the parts each says it has.
pub mod size {
    use super::*;
    use super::functions::{App, Lam, Pi};
    use super::pairs::{Fst, Pair, Sigma, Snd};
    use super::stated::Ann;
    #[derive(Clone)] pub struct Parts(pub Vec<Piece>);
    impl Answer for Parts { const NAME: &'static str = "Parts"; const COVERS: &'static [Cover] = &[Cover::Each(Class::Term)]; }
    #[derive(Clone, Debug)] pub struct Size(pub u64);
    impl Answer for Size { const NAME: &'static str = "Size"; }
    fn of_lam(lam: &Lam) -> Parts { Parts(vec![lam.0]) }
    fn of_app(app: &App) -> Parts { Parts(vec![app.0, app.1]) }
    fn of_pi(pi: &Pi) -> Parts { Parts(vec![pi.0, pi.1]) }
    fn of_sigma(sigma: &Sigma) -> Parts { Parts(vec![sigma.0, sigma.1]) }
    fn of_pair(pair: &Pair) -> Parts { Parts(vec![pair.0, pair.1]) }
    fn of_fst(fst: &Fst) -> Parts { Parts(vec![fst.0]) }
    fn of_snd(snd: &Snd) -> Parts { Parts(vec![snd.0]) }
    fn of_ann(ann: &Ann) -> Parts { Parts(vec![ann.0, ann.1]) }
    fn of_others(_: &Known) -> Parts { Parts(Vec::new()) }
    fn size(term: &Known, ask: Ask) -> Got<Size> {
        let mut size = 1;
        for part in ask.the::<Parts>(term.0)?.0 {
            size += ask.the::<Size>(part)?.0;
        }
        Ok(Size(size))
    }
    pub fn rules() -> Set { set((set((of_lam, of_app, of_pi, of_sigma, of_pair, of_fst, of_snd, of_ann)), set((of_others, size)))) }
}

pub fn rules() -> Set {
    set((variables::rules(), functions::rules(), pairs::rules(), numbers::rules(), universe::rules(), stated::rules(), holes::rules()))
}
