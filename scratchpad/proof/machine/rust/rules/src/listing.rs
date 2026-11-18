//! A language: its rules and facts, listed by type (`Nothing`,
//! `RuleOf`, `FactOf`), so a language is one type and the engine's calls
//! into it are resolved when it is compiled.
//!
//! Each rule keeps its frames in a table of its own coroutine type, so a
//! frame is stored at its own size. A frame is known by the rule's place
//! in the listing and its index in that table (`FrameRef`).
//!
//! Time: a call finds its entry by walking the listing, O(its entries);
//! the walk is resolved at compile time into comparisons of type ids.

use std::any::TypeId;
use std::ops::CoroutineState;
use std::pin::Pin;

use structures::{Id, Slots};

use crate::declared::{Declared, Fact, Question};
use crate::values::{Answer, Value, ValueId};
use crate::verbs::{Asked, Reply, Rule, Verb};

/// What a rule did when resumed.
pub type Step = CoroutineState<Verb, Answer>;

/// A frame: the rule's place in the listing, and its index in the rule's
/// table.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FrameRef {
    rule: u32,
    index: u32,
}

pub trait Rules {
    /// Every rule's table of frames.
    type Frames: Default;
    /// How many rules the listing holds.
    const RULES: u32;
    /// The questions it has a rule of.
    const QUESTIONS: &'static Questions;

    fn declared(&self, question: Asked) -> Option<Declared>;
    fn join(&self, question: Asked, first: ValueId, second: ValueId) -> Option<ValueId>;
    fn admits(&self, question: Asked, answer: ValueId) -> bool;
    /// The rule of the question, started; `None` where no rule names it.
    fn start(&self, frames: &mut Self::Frames, question: Asked) -> Option<FrameRef>;
    fn resume(&self, frames: &mut Self::Frames, frame: FrameRef, reply: Reply) -> Step;
    /// Another frame, as the frame is now.
    fn copy(&self, frames: &mut Self::Frames, frame: FrameRef) -> FrameRef;
    fn remove(&self, frames: &mut Self::Frames, frame: FrameRef);

    /// A block's fact of kind `fact`, told `old` and then `new`.
    fn improve(&self, fact: TypeId, form: ValueId, old: ValueId, new: ValueId) -> Option<ValueId>;
    fn is_final(&self, fact: TypeId, form: ValueId, value: ValueId) -> bool;
    fn holds_a_hole(&self, fact: TypeId, value: ValueId) -> bool;

    /// The language with one more rule, of the question it takes.
    fn rule<Q: Question, R: Rule<Q::Answer>, F: Fn(Q) -> R>(
        self,
        function: F,
    ) -> RuleOf<Q, F, R, Self>
    where
        Self: Sized,
    {
        RuleOf {
            function,
            rest: self,
            question: std::marker::PhantomData,
        }
    }

    /// The language with one more kind of fact.
    fn fact<F: Fact>(self) -> FactOf<F, Self>
    where
        Self: Sized,
    {
        FactOf {
            rest: self,
            fact: std::marker::PhantomData,
        }
    }
}

/// No rule and no fact.
pub struct Nothing;

impl Rules for Nothing {
    type Frames = ();
    const RULES: u32 = 0;
    const QUESTIONS: &'static Questions = &Questions::End;

    fn declared(&self, _: Asked) -> Option<Declared> {
        None
    }
    fn join(&self, _: Asked, _: ValueId, _: ValueId) -> Option<ValueId> {
        None
    }
    fn admits(&self, _: Asked, _: ValueId) -> bool {
        true
    }
    fn start(&self, _: &mut (), _: Asked) -> Option<FrameRef> {
        None
    }
    fn resume(&self, _: &mut (), frame: FrameRef, _: Reply) -> Step {
        unreachable!("no rule has frame {frame:?}")
    }
    fn copy(&self, _: &mut (), frame: FrameRef) -> FrameRef {
        unreachable!("no rule has frame {frame:?}")
    }
    fn remove(&self, _: &mut (), frame: FrameRef) {
        unreachable!("no rule has frame {frame:?}")
    }
    fn improve(&self, _: TypeId, _: ValueId, _: ValueId, _: ValueId) -> Option<ValueId> {
        None
    }
    fn is_final(&self, _: TypeId, _: ValueId, _: ValueId) -> bool {
        false
    }
    fn holds_a_hole(&self, _: TypeId, _: ValueId) -> bool {
        false
    }
}

/// A rule of the question `Q`, before the rest of the listing.
///
/// Two rules of one question are refused when the language is compiled:
///
/// ```compile_fail,E0080
/// #![feature(coroutines, coroutine_clone, coroutine_trait)]
/// use rules::{Question, Refusal, Rules, Value, ValueId, asked, rule};
/// #[derive(Clone, Copy, PartialEq, Eq, Hash)]
/// struct Size(u32);
/// impl Value for Size {
///     fn id(self) -> ValueId { ValueId(self.0 as u64) }
///     fn of(id: ValueId) -> Size { Size(id.0 as u32) }
/// }
/// impl Question for Size {
///     type Answer = u32;
///     fn join(self, a: u32, b: u32) -> Option<u32> { (a == b).then_some(a) }
/// }
/// #[rule]
/// fn one(_: Size) -> Result<u32, Refusal> { Ok(1) }
/// #[rule]
/// fn two(_: Size) -> Result<u32, Refusal> { Ok(2) }
/// let language = rules::Nothing.rule(one).rule(two);
/// let mut frames = Default::default();
/// language.start(&mut frames, asked(Size(0)));
/// ```
pub struct RuleOf<Q, F, R, Rest> {
    function: F,
    rest: Rest,
    question: std::marker::PhantomData<fn(Q) -> R>,
}

impl<Q: Question, F: Fn(Q) -> R, R: Rule<Q::Answer>, Rest: Rules> RuleOf<Q, F, R, Rest> {
    /// Refused when the language is compiled: two rules of one question.
    const SOUND: () = {
        if names(Rest::QUESTIONS, std::any::type_name::<Q>()) {
            let mut message = Message::new();
            message.put("two rules answer `");
            message.put(std::any::type_name::<Q>());
            message.put("`");
            panic!("{}", message.text());
        }
    };

    fn mine(question: Asked) -> bool {
        question.question == TypeId::of::<Q>()
    }

    fn frame(index: Id<R>) -> FrameRef {
        FrameRef {
            rule: Rest::RULES,
            index: index.index() as u32,
        }
    }
}

/// The questions a listing has a rule of, by name, the latest first.
pub enum Questions {
    End,
    Then(&'static str, &'static Questions),
}

const fn same(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

const fn names(mut questions: &Questions, name: &str) -> bool {
    loop {
        match questions {
            Questions::End => return false,
            Questions::Then(first, rest) => {
                if same(first, name) {
                    return true;
                }
                questions = rest;
            }
        }
    }
}

/// A message put together in a constant, for a refusal at compile time.
struct Message {
    bytes: [u8; 512],
    length: usize,
}

impl Message {
    const fn new() -> Message {
        Message {
            bytes: [0; 512],
            length: 0,
        }
    }

    const fn put(&mut self, text: &str) {
        let text = text.as_bytes();
        let mut i = 0;
        while i < text.len() && self.length < self.bytes.len() {
            self.bytes[self.length] = text[i];
            self.length += 1;
            i += 1;
        }
    }

    const fn text(&self) -> &str {
        let (bytes, _) = self.bytes.split_at(self.length);
        match std::str::from_utf8(bytes) {
            Ok(text) => text,
            Err(_) => "two rules answer one question",
        }
    }
}

impl<Q: Question, F: Fn(Q) -> R, R: Rule<Q::Answer>, Rest: Rules> Rules for RuleOf<Q, F, R, Rest> {
    type Frames = (Slots<R>, Rest::Frames);
    const RULES: u32 = Rest::RULES + 1;
    const QUESTIONS: &'static Questions =
        &Questions::Then(std::any::type_name::<Q>(), Rest::QUESTIONS);

    fn declared(&self, question: Asked) -> Option<Declared> {
        if !Self::mine(question) {
            return self.rest.declared(question);
        }
        let asked = Q::of(question.value);
        Some(Declared {
            law: asked.law(),
            stage: asked.stage(),
            assumption: asked.assumption().map(Value::id),
        })
    }

    fn join(&self, question: Asked, first: ValueId, second: ValueId) -> Option<ValueId> {
        if !Self::mine(question) {
            return self.rest.join(question, first, second);
        }
        Q::of(question.value)
            .join(Q::Answer::of(first), Q::Answer::of(second))
            .map(Value::id)
    }

    fn admits(&self, question: Asked, answer: ValueId) -> bool {
        if !Self::mine(question) {
            return self.rest.admits(question, answer);
        }
        Q::of(question.value).admits(Q::Answer::of(answer))
    }

    fn start(&self, frames: &mut Self::Frames, question: Asked) -> Option<FrameRef> {
        let () = Self::SOUND;
        if !Self::mine(question) {
            return self.rest.start(&mut frames.1, question);
        }
        let rule = (self.function)(Q::of(question.value));
        Some(Self::frame(frames.0.insert(rule)))
    }

    fn resume(&self, frames: &mut Self::Frames, frame: FrameRef, reply: Reply) -> Step {
        if frame.rule != Rest::RULES {
            return self.rest.resume(&mut frames.1, frame, reply);
        }
        let rule = frames
            .0
            .get_mut(Id::new(frame.index as usize))
            .expect("a live frame");
        match Pin::new(rule).resume(reply) {
            CoroutineState::Yielded(verb) => CoroutineState::Yielded(verb),
            CoroutineState::Complete(answer) => CoroutineState::Complete(answer.map(Value::id)),
        }
    }

    fn copy(&self, frames: &mut Self::Frames, frame: FrameRef) -> FrameRef {
        if frame.rule != Rest::RULES {
            return self.rest.copy(&mut frames.1, frame);
        }
        let rule = frames
            .0
            .get(Id::new(frame.index as usize))
            .expect("a live frame")
            .clone();
        Self::frame(frames.0.insert(rule))
    }

    fn remove(&self, frames: &mut Self::Frames, frame: FrameRef) {
        if frame.rule != Rest::RULES {
            return self.rest.remove(&mut frames.1, frame);
        }
        frames.0.remove(Id::new(frame.index as usize));
    }

    fn improve(&self, fact: TypeId, form: ValueId, old: ValueId, new: ValueId) -> Option<ValueId> {
        self.rest.improve(fact, form, old, new)
    }
    fn is_final(&self, fact: TypeId, form: ValueId, value: ValueId) -> bool {
        self.rest.is_final(fact, form, value)
    }
    fn holds_a_hole(&self, fact: TypeId, value: ValueId) -> bool {
        self.rest.holds_a_hole(fact, value)
    }
}

/// A kind of fact `F`, before the rest of the listing.
pub struct FactOf<F, Rest> {
    rest: Rest,
    fact: std::marker::PhantomData<fn() -> F>,
}

impl<F: Fact, Rest: Rules> FactOf<F, Rest> {
    fn mine(fact: TypeId) -> bool {
        fact == TypeId::of::<F>()
    }
}

impl<F: Fact, Rest: Rules> Rules for FactOf<F, Rest> {
    type Frames = Rest::Frames;
    const RULES: u32 = Rest::RULES;
    const QUESTIONS: &'static Questions = Rest::QUESTIONS;

    fn declared(&self, question: Asked) -> Option<Declared> {
        self.rest.declared(question)
    }
    fn join(&self, question: Asked, first: ValueId, second: ValueId) -> Option<ValueId> {
        self.rest.join(question, first, second)
    }
    fn admits(&self, question: Asked, answer: ValueId) -> bool {
        self.rest.admits(question, answer)
    }
    fn start(&self, frames: &mut Self::Frames, question: Asked) -> Option<FrameRef> {
        self.rest.start(frames, question)
    }
    fn resume(&self, frames: &mut Self::Frames, frame: FrameRef, reply: Reply) -> Step {
        self.rest.resume(frames, frame, reply)
    }
    fn copy(&self, frames: &mut Self::Frames, frame: FrameRef) -> FrameRef {
        self.rest.copy(frames, frame)
    }
    fn remove(&self, frames: &mut Self::Frames, frame: FrameRef) {
        self.rest.remove(frames, frame)
    }

    fn improve(&self, fact: TypeId, form: ValueId, old: ValueId, new: ValueId) -> Option<ValueId> {
        if !Self::mine(fact) {
            return self.rest.improve(fact, form, old, new);
        }
        F::of(form)
            .join(F::Holds::of(old), F::Holds::of(new))
            .map(Value::id)
    }
    fn is_final(&self, fact: TypeId, form: ValueId, value: ValueId) -> bool {
        if !Self::mine(fact) {
            return self.rest.is_final(fact, form, value);
        }
        F::of(form).is_final(F::Holds::of(value))
    }
    fn holds_a_hole(&self, fact: TypeId, value: ValueId) -> bool {
        if !Self::mine(fact) {
            return self.rest.holds_a_hole(fact, value);
        }
        F::Holds::of(value).holds_a_hole()
    }
}
