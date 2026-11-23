//! The language of `direct.rs` as rules of the engine: functions, calls
//! and natural numbers, of one sort. `Infer` asks a term's type and value,
//! `Check` a term's value against a type.
//!
//! Each question carries its context (the types and values of the
//! variables open), as `direct.rs` carries it, in place of naming the
//! variables it uses: a context is one interned list, so a question is a
//! few words.
//!
//! Terms, values, environments and contexts are interned, each in a table
//! of its own, local to the thread.

use std::cell::RefCell;

use luminus_rules::{Kept, Question, Refusal, Value, ValueId, ask, refusal, waits};
use luminus_structures::{Id, Interner};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TermNode {
    Variable(u32),
    Function(Term, Term),
    FunctionType(Term, Term),
    Call(Term, Term),
    Natural,
    Zero,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Term(Id<TermNode>);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum ValueNode {
    Free(u32),
    Call(Val, Val),
    Function(Env, Term),
    FunctionType(Val, Env, Term),
    Natural,
    Zero,
    Sort,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Val(Id<ValueNode>);

/// The values of the variables open, the innermost first.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Env(Option<Id<EnvNode>>);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct EnvNode {
    value: Val,
    rest: Env,
}

/// The variables open: each one's type and value, and the environment of
/// their values.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Context(Option<Id<ContextNode>>);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct ContextNode {
    kind: Val,
    rest: Context,
    env: Env,
    depth: u32,
}

#[derive(Default)]
struct Tables {
    terms: Interner<TermNode>,
    values: Interner<ValueNode>,
    envs: Interner<EnvNode>,
    contexts: Interner<ContextNode>,
    typed: Interner<(Val, Val)>,
    infers: Interner<Infer>,
    checks: Interner<Check>,
}

thread_local! {
    static TABLES: RefCell<Tables> = RefCell::new(Tables::default());
}

fn with<T>(run: impl FnOnce(&mut Tables) -> T) -> T {
    TABLES.with_borrow_mut(run)
}

pub fn term(node: TermNode) -> Term {
    Term(with(|tables| tables.terms.intern(node)))
}

fn node(term: Term) -> TermNode {
    with(|tables| *tables.terms.get(term.0))
}

fn val(node: ValueNode) -> Val {
    Val(with(|tables| tables.values.intern(node)))
}

fn value_node(value: Val) -> ValueNode {
    with(|tables| *tables.values.get(value.0))
}

fn bound(value: Val, rest: Env) -> Env {
    Env(Some(with(|tables| {
        tables.envs.intern(EnvNode { value, rest })
    })))
}

fn lookup(env: Env, index: u32) -> Val {
    let mut at = env;
    for _ in 0..index {
        at = with(|tables| tables.envs.get(at.0.expect("a variable that is open")).rest);
    }
    with(|tables| {
        tables
            .envs
            .get(at.0.expect("a variable that is open"))
            .value
    })
}

pub fn evaluate(term: Term, env: Env) -> Val {
    match node(term) {
        TermNode::Variable(index) => lookup(env, index),
        TermNode::Function(_, body) => val(ValueNode::Function(env, body)),
        TermNode::FunctionType(parameter, result) => val(ValueNode::FunctionType(
            evaluate(parameter, env),
            env,
            result,
        )),
        TermNode::Call(function, argument) => {
            applied(evaluate(function, env), evaluate(argument, env))
        }
        TermNode::Natural => val(ValueNode::Natural),
        TermNode::Zero => val(ValueNode::Zero),
    }
}

fn given(env: Env, body: Term, argument: Val) -> Val {
    evaluate(body, bound(argument, env))
}

fn applied(function: Val, argument: Val) -> Val {
    match value_node(function) {
        ValueNode::Function(env, body) => given(env, body, argument),
        _ => val(ValueNode::Call(function, argument)),
    }
}

fn same(left: Val, right: Val, depth: u32) -> bool {
    if left == right {
        return true;
    }
    let open = |env, body| given(env, body, val(ValueNode::Free(depth)));
    match (value_node(left), value_node(right)) {
        (ValueNode::Call(left, on_left), ValueNode::Call(right, on_right)) => {
            same(left, right, depth) && same(on_left, on_right, depth)
        }
        (ValueNode::Function(env_left, left), ValueNode::Function(env_right, right)) => {
            same(open(env_left, left), open(env_right, right), depth + 1)
        }
        (
            ValueNode::FunctionType(left, env_left, to_left),
            ValueNode::FunctionType(right, env_right, to_right),
        ) => {
            same(left, right, depth)
                && same(
                    open(env_left, to_left),
                    open(env_right, to_right),
                    depth + 1,
                )
        }
        _ => false,
    }
}

fn depth(context: Context) -> u32 {
    context
        .0
        .map_or(0, |id| with(|tables| tables.contexts.get(id).depth))
}

fn env_of(context: Context) -> Env {
    context
        .0
        .map_or(Env(None), |id| with(|tables| tables.contexts.get(id).env))
}

fn kind_at(context: Context, index: u32) -> Val {
    let mut at = context;
    for _ in 0..index {
        at = with(|tables| {
            tables
                .contexts
                .get(at.0.expect("a variable that is open"))
                .rest
        });
    }
    with(|tables| {
        tables
            .contexts
            .get(at.0.expect("a variable that is open"))
            .kind
    })
}

/// The context with one variable more, of type `kind`, and the variable.
fn extended(context: Context, kind: Val) -> (Context, Val) {
    let depth = depth(context);
    let variable = val(ValueNode::Free(depth));
    let env = bound(variable, env_of(context));
    (
        Context(Some(with(|tables| {
            tables.contexts.intern(ContextNode {
                kind,
                rest: context,
                env,
                depth: depth + 1,
            })
        }))),
        variable,
    )
}

pub fn empty() -> Context {
    Context(None)
}

pub fn natural() -> Val {
    val(ValueNode::Natural)
}

fn sort() -> Val {
    val(ValueNode::Sort)
}

// ------------------------------------------------------------ questions

/// A type and a value, as one answer.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Typed(Id<(Val, Val)>);

fn typed(kind: Val, value: Val) -> Typed {
    Typed(with(|tables| tables.typed.intern((kind, value))))
}

fn parts(typed: Typed) -> (Val, Val) {
    with(|tables| *tables.typed.get(typed.0))
}

impl Value for Typed {
    fn id(self) -> ValueId {
        (self.0.index() as u64).id()
    }
    fn of(id: ValueId) -> Typed {
        Typed(Id::from_index(u64::of(id) as usize))
    }
}

impl Value for Val {
    fn id(self) -> ValueId {
        (self.0.index() as u64).id()
    }
    fn of(id: ValueId) -> Val {
        Val(Id::from_index(u64::of(id) as usize))
    }
}

/// The type and the value of a term.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Infer {
    term: Term,
    context: Context,
}

/// The value of a term, against a type.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Check {
    pub term: Term,
    pub context: Context,
    pub expected: Val,
}

impl Value for Infer {
    fn id(self) -> ValueId {
        (with(|tables| tables.infers.intern(self)).index() as u64).id()
    }
    fn of(id: ValueId) -> Infer {
        with(|tables| *tables.infers.get(Id::from_index(u64::of(id) as usize)))
    }
}

impl Value for Check {
    fn id(self) -> ValueId {
        (with(|tables| tables.checks.intern(self)).index() as u64).id()
    }
    fn of(id: ValueId) -> Check {
        with(|tables| *tables.checks.get(Id::from_index(u64::of(id) as usize)))
    }
}

impl Question for Infer {
    type Answer = Typed;
    fn join(self, first: Typed, second: Typed) -> Option<Typed> {
        (first == second).then_some(first)
    }
}

impl Question for Check {
    type Answer = Val;
    fn join(self, first: Val, second: Val) -> Option<Val> {
        (first == second).then_some(first)
    }
}

const NOT_A_FUNCTION: u32 = 1;
const ANOTHER_TYPE: u32 = 2;
const A_FUNCTION_UNEXPECTED: u32 = 3;
const ANOTHER_PARAMETER: u32 = 4;

#[waits]
pub fn infer(question: Infer, _: &Kept) -> Result<Typed, Refusal> {
    let context = question.context;
    match node(question.term) {
        TermNode::Variable(index) => Ok(typed(
            kind_at(context, index),
            lookup(env_of(context), index),
        )),
        TermNode::Call(function, argument) => {
            let (function_type, function) = parts(
                ask(Infer {
                    term: function,
                    context,
                })
                .await?,
            );
            let ValueNode::FunctionType(parameter, env, result) = value_node(function_type) else {
                return Err(refusal(NOT_A_FUNCTION));
            };
            let argument = ask(Check {
                term: argument,
                context,
                expected: parameter,
            })
            .await?;
            Ok(typed(
                given(env, result, argument),
                applied(function, argument),
            ))
        }
        TermNode::FunctionType(parameter, result) => {
            let parameter_value = ask(Check {
                term: parameter,
                context,
                expected: sort(),
            })
            .await?;
            let (inner, _) = extended(context, parameter_value);
            ask(Check {
                term: result,
                context: inner,
                expected: sort(),
            })
            .await?;
            Ok(typed(
                sort(),
                val(ValueNode::FunctionType(
                    parameter_value,
                    env_of(context),
                    result,
                )),
            ))
        }
        TermNode::Natural => Ok(typed(sort(), natural())),
        TermNode::Zero => Ok(typed(natural(), val(ValueNode::Zero))),
        TermNode::Function(..) => Err(refusal(A_FUNCTION_UNEXPECTED)),
    }
}

#[waits]
pub fn check(question: Check, _: &Kept) -> Result<Val, Refusal> {
    let Check {
        term,
        context,
        expected,
    } = question;
    if let (TermNode::Function(parameter, body), ValueNode::FunctionType(wanted, env, result)) =
        (node(term), value_node(expected))
    {
        ask(Infer {
            term: parameter,
            context,
        })
        .await?;
        let parameter = evaluate(parameter, env_of(context));
        if !same(wanted, parameter, depth(context)) {
            return Err(refusal(ANOTHER_PARAMETER));
        }
        let (inner, variable) = extended(context, parameter);
        ask(Check {
            term: body,
            context: inner,
            expected: given(env, result, variable),
        })
        .await?;
        return Ok(val(ValueNode::Function(env_of(context), body)));
    }
    let (found, value) = parts(ask(Infer { term, context }).await?);
    if same(found, expected, depth(context)) {
        Ok(value)
    } else {
        Err(refusal(ANOTHER_TYPE))
    }
}

/// How many values were made: what interning costs is paid once each.
pub fn values_made() -> usize {
    with(|tables| tables.values.len())
}

pub fn types_of_empty(term_of_type: Term) -> Val {
    evaluate(term_of_type, Env(None))
}
