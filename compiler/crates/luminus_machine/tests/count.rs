//! The count of uses as rules: a value bound `once` is used exactly once,
//! one bound `many` any number of times.
//!
//! The compiler logs each use while it types and replays the log of a
//! member once at its end. Here what each part used travels up in its
//! answer (README, "The memory over the machine": what a part does is
//! handed back, not told): `Infer` answers a term's type and how many
//! times it uses each variable open, and a rule adds the uses of its
//! parts. Where a function binds its variable, its rule reads how many
//! times the body used it: once for `once`. So the count is one walk, in
//! the order of the source, done as the typing is; and an answer kept by
//! the memory keeps its uses with it.
//!
//! Time: O(the variables a term uses) for each waits, to add its parts'.

#![feature(coroutines, coroutine_clone)]

use std::cell::RefCell;

use luminus_machine::{Ending, Machine};
use luminus_rules::{Kept, Question, Refusal, Rules, Value, ValueId, ask, asked, refusal, waits};
use luminus_structures::{Id, Interner};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Term {
    Variable(u32),
    /// A function: whether its variable is used once, its type, its body.
    Function(bool, KindId, TermId),
    Call(TermId, TermId),
    Zero,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Kind {
    Natural,
    Arrow(KindId, KindId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct TermId(Id<Term>);
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct KindId(Id<Kind>);

/// The variables open: each one's type, the innermost first, by level.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Context(Id<Vec<KindId>>);

/// How many times a term uses each variable it uses, by level, in order.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Uses(Id<Vec<(u32, u32)>>);

/// A type, and the uses.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Typed(Id<(KindId, Uses)>);

#[derive(Default)]
struct Tables {
    terms: Interner<Term>,
    kinds: Interner<Kind>,
    contexts: Interner<Vec<KindId>>,
    uses: Interner<Vec<(u32, u32)>>,
    typed: Interner<(KindId, Uses)>,
    infers: Interner<Infer>,
}

thread_local! {
    static TABLES: RefCell<Tables> = RefCell::new(Tables::default());
}

fn with<T>(run: impl FnOnce(&mut Tables) -> T) -> T {
    TABLES.with_borrow_mut(run)
}

fn term(node: Term) -> TermId {
    TermId(with(|tables| tables.terms.intern(node)))
}
fn node(term: TermId) -> Term {
    with(|tables| *tables.terms.get(term.0))
}
fn kind(node: Kind) -> KindId {
    KindId(with(|tables| tables.kinds.intern(node)))
}
fn kind_node(kind: KindId) -> Kind {
    with(|tables| *tables.kinds.get(kind.0))
}
fn context(kinds: Vec<KindId>) -> Context {
    Context(with(|tables| tables.contexts.intern(kinds)))
}
fn kinds(context: Context) -> Vec<KindId> {
    with(|tables| tables.contexts.get(context.0).clone())
}
fn uses(list: Vec<(u32, u32)>) -> Uses {
    Uses(with(|tables| tables.uses.intern(list)))
}
fn uses_list(uses: Uses) -> Vec<(u32, u32)> {
    with(|tables| tables.uses.get(uses.0).clone())
}
fn typed(kind: KindId, uses: Uses) -> Typed {
    Typed(with(|tables| tables.typed.intern((kind, uses))))
}
fn parts(typed: Typed) -> (KindId, Uses) {
    with(|tables| *tables.typed.get(typed.0))
}

/// The uses of two parts, added.
fn added(left: Uses, right: Uses) -> Uses {
    let (left, right) = (uses_list(left), uses_list(right));
    let mut sum: Vec<(u32, u32)> = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < left.len() || j < right.len() {
        match (left.get(i), right.get(j)) {
            (Some(a), Some(b)) if a.0 == b.0 => {
                sum.push((a.0, a.1 + b.1));
                i += 1;
                j += 1;
            }
            (Some(a), Some(b)) if a.0 < b.0 => {
                sum.push(*a);
                i += 1;
            }
            (Some(_), Some(b)) | (None, Some(b)) => {
                sum.push(*b);
                j += 1;
            }
            (Some(a), None) => {
                sum.push(*a);
                i += 1;
            }
            (None, None) => unreachable!(),
        }
    }
    uses(sum)
}

impl Value for Typed {
    fn id(self) -> ValueId {
        (self.0.index() as u64).id()
    }
    fn of(id: ValueId) -> Typed {
        Typed(Id::from_index(u64::of(id) as usize))
    }
}

/// The type of a term, and its uses, among the variables open.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Infer {
    term: TermId,
    context: Context,
}

impl Value for Infer {
    fn id(self) -> ValueId {
        (with(|tables| tables.infers.intern(self)).index() as u64).id()
    }
    fn of(id: ValueId) -> Infer {
        with(|tables| *tables.infers.get(Id::from_index(u64::of(id) as usize)))
    }
}

impl Question for Infer {
    type Answer = Typed;
    fn join(self, first: Typed, second: Typed) -> Option<Typed> {
        (first == second).then_some(first)
    }
}

const NOT_A_FUNCTION: u32 = 1;
const ANOTHER_TYPE: u32 = 2;
const NOT_USED_ONCE: u32 = 3;

#[waits]
fn infer(question: Infer, _: &Kept) -> Result<Typed, Refusal> {
    let depth = kinds(question.context).len() as u32;
    match node(question.term) {
        Term::Variable(index) => Ok(typed(
            kinds(question.context)[(depth - 1 - index) as usize],
            uses(vec![(depth - 1 - index, 1)]),
        )),
        Term::Zero => Ok(typed(kind(Kind::Natural), uses(Vec::new()))),
        Term::Call(function, argument) => {
            let (function_kind, function_uses) = parts(
                ask(Infer {
                    term: function,
                    context: question.context,
                })
                .await?,
            );
            let Kind::Arrow(parameter, result) = kind_node(function_kind) else {
                return Err(refusal(NOT_A_FUNCTION));
            };
            let (argument_kind, argument_uses) = parts(
                ask(Infer {
                    term: argument,
                    context: question.context,
                })
                .await?,
            );
            if argument_kind != parameter {
                return Err(refusal(ANOTHER_TYPE));
            }
            Ok(typed(result, added(function_uses, argument_uses)))
        }
        Term::Function(once, parameter, body) => {
            let inner = {
                let mut inner = kinds(question.context);
                inner.push(parameter);
                context(inner)
            };
            let (result, body_uses) = parts(
                ask(Infer {
                    term: body,
                    context: inner,
                })
                .await?,
            );
            let mut outer = uses_list(body_uses);
            let used = match outer.last() {
                Some((level, count)) if *level == depth => {
                    let count = *count;
                    outer.pop();
                    count
                }
                _ => 0,
            };
            if once && used != 1 {
                return Err(refusal(NOT_USED_ONCE));
            }
            Ok(typed(kind(Kind::Arrow(parameter, result)), uses(outer)))
        }
    }
}

fn natural() -> KindId {
    kind(Kind::Natural)
}
fn arrow(from: KindId, to: KindId) -> KindId {
    kind(Kind::Arrow(from, to))
}
fn variable(index: u32) -> TermId {
    term(Term::Variable(index))
}
fn call(function: TermId, argument: TermId) -> TermId {
    term(Term::Call(function, argument))
}
fn function(once: bool, parameter: KindId, body: TermId) -> TermId {
    term(Term::Function(once, parameter, body))
}

/// The verdict on a closed term: its type, or why it was refused.
fn verdict(of: TermId, remembers: bool) -> (Result<KindId, Refusal>, u64) {
    let question = Infer {
        term: of,
        context: context(Vec::new()),
    };
    let world = Kept::new();
    let mut machine = Machine::conduct(
        luminus_rules::Nothing.answer(infer),
        &world,
        &[asked(question)],
    );
    machine.remembers(remembers);
    assert_eq!(
        machine.run_checking(1_000_000, Machine::audit),
        Ok(Ending::Done)
    );
    let answer = machine
        .verdict(asked(question))
        .expect("a closed term is answered");
    (
        answer.map(|typed| parts(<Typed as Value>::of(typed)).0),
        machine.answers_taken(),
    )
}

#[test]
fn a_value_bound_once_is_used_exactly_once() {
    let twice = arrow(natural(), arrow(natural(), natural()));
    // fn (once x: Natural) => x
    let identity = function(true, natural(), variable(0));
    assert_eq!(verdict(identity, false).0, Ok(arrow(natural(), natural())));
    // fn (many f: Natural -> Natural -> Natural) => fn (once x: Natural) => f x x
    let both = function(
        false,
        twice,
        function(
            true,
            natural(),
            call(call(variable(1), variable(0)), variable(0)),
        ),
    );
    assert_eq!(
        verdict(both, false).0,
        Err(refusal(NOT_USED_ONCE)),
        "x used twice"
    );
    // fn (once x: Natural) => zero
    let dropped = function(true, natural(), term(Term::Zero));
    assert_eq!(
        verdict(dropped, false).0,
        Err(refusal(NOT_USED_ONCE)),
        "x never used"
    );
    // fn (many x: Natural) => fn (many f: ...) => f x x
    let many = function(
        false,
        natural(),
        function(
            false,
            twice,
            call(call(variable(0), variable(1)), variable(1)),
        ),
    );
    assert!(
        verdict(many, false).0.is_ok(),
        "a value bound many is used any number of times"
    );
}

/// A part used in many places is typed once with the answers kept, and
/// its uses come with it: the count is the same.
#[test]
fn a_part_used_many_times_is_counted_alike_with_answers_kept() {
    let twice = arrow(natural(), arrow(natural(), natural()));
    let mut shared = variable(0);
    for _ in 0..12 {
        shared = call(call(variable(1), shared), shared);
    }
    // fn (many f: ...) => fn (once x: Natural) => f (f ... x x) (...): x used 2^12 times
    let program = function(false, twice, function(true, natural(), shared));
    let (without, _) = verdict(program, false);
    let (with, taken) = verdict(program, true);
    assert_eq!(without, Err(refusal(NOT_USED_ONCE)));
    assert_eq!(with, without);
    assert!(
        taken >= 12,
        "each floor of the shared part is taken again, {taken} taken"
    );
    let many = function(false, twice, function(false, natural(), shared));
    assert_eq!(verdict(many, true).0, verdict(many, false).0);
}
