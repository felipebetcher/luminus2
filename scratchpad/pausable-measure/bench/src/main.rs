//! What a call costs where a computation is a coroutine whose calls push
//! frames on a byte stack, against a plain recursive function.
//!
//! The computation evaluates a tree of terms: numbers, variables,
//! functions, applications, sums and reads of answers. A read whose answer
//! is not there stops the computation. `evaluate` and `apply` call each
//! other; `answered` is the read, a leaf that may pause.
//!
//! The shapes:
//!
//! - `plain`: recursive functions; a stop unwinds by `?` and the run is
//!   taken again from its start once the answer is there (replay).
//! - `every`: every call of a function that may pause pushes the callee's
//!   coroutine on the frame stack and yields to the driver, which resumes
//!   the top frame; a frame that ends leaves its result in a slot, and the
//!   driver resumes the frame below.
//! - `every_direct`: every call pushes the callee's frame, and the caller
//!   resumes it at once, by a static call; only where it yields does the
//!   caller yield, and the driver takes it from there.
//! - `recursive`: only the calls that close a cycle (`apply` to
//!   `evaluate`, `evaluate` to `evaluate`) push a frame and yield; the
//!   others nest the callee's coroutine in the caller's state.
//! - `recursive_direct`: as `recursive`, the pushed frames resumed at once.
//!
//! `bench SHAPE [stops]` runs one shape and prints its counts.

#![feature(coroutines, coroutine_trait, coroutine_clone, stmt_expr_attributes)]
#![allow(unsafe_op_in_unsafe_fn, clippy::missing_safety_doc)]

use std::alloc::{Layout, alloc, dealloc};
use std::hint::black_box;
use std::marker::PhantomData;
use std::mem::{MaybeUninit, size_of, size_of_val};
use std::ops::{Coroutine, CoroutineState};
use std::pin::Pin;

// The terms and the store.

#[derive(Clone, Copy, Debug)]
enum Form {
    Number(u64),
    Variable(u32),
    Function { body: u32 },
    Application { function: u32, argument: u32 },
    Add { left: u32, right: u32 },
    Read { question: u32 },
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Node {
    Number(u64),
    Closure { body: u32, environment: u32 },
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Wrong {
    Bound,
    Malformed,
    /// The plain shape only: a read found no answer.
    Stopped(u32),
}

struct Context {
    terms: Vec<Form>,
    values: Vec<Node>,
    /// Environment 0 is empty; each other is a value and its parent.
    environments: Vec<(u32, u32)>,
    answers: Vec<Option<u64>>,
    steps: u64,
    stack: FrameStack,
    /// How many frames are being resumed at once, natively nested.
    direct: u32,
}

impl Context {
    fn step(&mut self) -> Result<(), Wrong> {
        self.steps = self.steps.checked_sub(1).ok_or(Wrong::Bound)?;
        Ok(())
    }

    fn value(&mut self, node: Node) -> u32 {
        self.values.push(node);
        (self.values.len() - 1) as u32
    }

    fn push_environment(&mut self, environment: u32, value: u32) -> u32 {
        self.environments.push((value, environment));
        (self.environments.len() - 1) as u32
    }

    fn lookup(&self, environment: u32, index: u32) -> Option<u32> {
        let mut at = environment;
        for _ in 0..index {
            if at == 0 {
                return None;
            }
            at = self.environments[at as usize].1;
        }
        (at != 0).then(|| self.environments[at as usize].0)
    }

    fn add(&mut self, left: u32, right: u32) -> Result<u32, Wrong> {
        match (self.values[left as usize], self.values[right as usize]) {
            (Node::Number(a), Node::Number(b)) => Ok(self.value(Node::Number(a.wrapping_add(b)))),
            _ => Err(Wrong::Malformed),
        }
    }
}

// The plain shape.

mod plain {
    use super::*;

    pub fn evaluate(context: &mut Context, environment: u32, term: u32) -> Result<u32, Wrong> {
        context.step()?;
        Ok(match context.terms[term as usize] {
            Form::Number(number) => context.value(Node::Number(number)),
            Form::Variable(index) => context.lookup(environment, index).ok_or(Wrong::Malformed)?,
            Form::Function { body } => context.value(Node::Closure { body, environment }),
            Form::Application { function, argument } => {
                let function = evaluate(context, environment, function)?;
                let argument = evaluate(context, environment, argument)?;
                apply(context, function, argument)?
            }
            Form::Add { left, right } => {
                let left = evaluate(context, environment, left)?;
                let right = evaluate(context, environment, right)?;
                context.add(left, right)?
            }
            Form::Read { question } => {
                let answer = answered(context, question)?;
                context.value(Node::Number(answer))
            }
        })
    }

    pub fn apply(context: &mut Context, function: u32, argument: u32) -> Result<u32, Wrong> {
        context.step()?;
        match context.values[function as usize] {
            Node::Closure { body, environment } => {
                let environment = context.push_environment(environment, argument);
                evaluate(context, environment, body)
            }
            Node::Number(_) => Err(Wrong::Malformed),
        }
    }

    pub fn answered(context: &mut Context, question: u32) -> Result<u64, Wrong> {
        context.answers[question as usize].ok_or(Wrong::Stopped(question))
    }
}

// The frame stack.

/// What a frame says to whoever resumed it.
#[derive(Clone, Copy, Debug)]
enum Signal {
    /// A frame was pushed above: resume the top.
    Pushed,
    /// The frame ended; its result is in the slot.
    Done,
    /// The frame waits for the answer of a question.
    Ask(u32),
}

/// The resume argument: where the computation's context is.
#[derive(Clone, Copy)]
struct Resume(*mut Context);

impl Resume {
    #[inline(always)]
    #[allow(clippy::mut_from_ref)]
    fn context(self) -> &'static mut Context {
        unsafe { &mut *self.0 }
    }
}

const ALIGN: usize = 16;

/// After the state of each frame: how to resume it and its size.
#[repr(C, align(16))]
#[derive(Clone, Copy)]
struct Header {
    resume: unsafe fn(*mut u8, *mut Context) -> Signal,
    size: usize,
}

/// A contiguous byte stack of frames, each a coroutine's state then its
/// header; frames hold no pointer into it, so it can be copied as bytes.
struct FrameStack {
    base: *mut u8,
    top: usize,
    capacity: usize,
    /// Where an ended frame leaves its result for the frame below.
    result: [MaybeUninit<u64>; 4],
    /// The most bytes in use.
    high: usize,
}

impl FrameStack {
    fn new(capacity: usize) -> FrameStack {
        let base = unsafe { alloc(Layout::from_size_align(capacity, ALIGN).unwrap()) };
        FrameStack { base, top: 0, capacity, result: [MaybeUninit::uninit(); 4], high: 0 }
    }

    /// Pushes `coroutine`; gives where its state is and a marker of its
    /// result's type.
    #[inline(always)]
    unsafe fn push<C>(&mut self, coroutine: C) -> (*mut C, PhantomData<C::Return>)
    where
        C: Coroutine<Resume, Yield = Signal> + Copy,
    {
        let size = (size_of::<C>() + ALIGN - 1) & !(ALIGN - 1);
        let needed = size + size_of::<Header>();
        // A limit only refuses.
        assert!(self.top + needed <= self.capacity, "the frame stack is full");
        let at = self.base.add(self.top) as *mut C;
        at.write(coroutine);
        (self.base.add(self.top + size) as *mut Header)
            .write(Header { resume: resume_frame::<C>, size });
        self.top += needed;
        if self.top > self.high {
            self.high = self.top;
        }
        (at, PhantomData)
    }

    #[inline(always)]
    unsafe fn header(&self) -> Header {
        *(self.base.add(self.top - size_of::<Header>()) as *const Header)
    }

    #[inline(always)]
    unsafe fn pop(&mut self) {
        let header = self.header();
        self.top -= header.size + size_of::<Header>();
    }

    #[inline(always)]
    unsafe fn put_result<T>(&mut self, value: T) {
        const { assert!(size_of::<T>() <= 32) };
        (self.result.as_mut_ptr() as *mut T).write(value);
    }

    #[inline(always)]
    unsafe fn take_result<T>(&mut self, _: PhantomData<T>) -> T {
        (self.result.as_ptr() as *const T).read()
    }
}

impl Drop for FrameStack {
    fn drop(&mut self) {
        unsafe { dealloc(self.base, Layout::from_size_align(self.capacity, ALIGN).unwrap()) }
    }
}

/// Resumes the frame at `state`, of type `C`; where it ends, its result
/// goes to the slot.
unsafe fn resume_frame<C>(state: *mut u8, context: *mut Context) -> Signal
where
    C: Coroutine<Resume, Yield = Signal>,
{
    match Pin::new_unchecked(&mut *(state as *mut C)).resume(Resume(context)) {
        CoroutineState::Yielded(signal) => signal,
        CoroutineState::Complete(value) => {
            (*context).stack.put_result(value);
            Signal::Done
        }
    }
}

/// Runs the frames above `floor` until the one at `floor` ends (`None`)
/// or a frame asks (`Some`).
unsafe fn drive(context: *mut Context, floor: usize) -> Option<u32> {
    loop {
        let stack = &(*context).stack;
        let header = stack.header();
        let state = stack.base.add(stack.top - size_of::<Header>() - header.size);
        match (header.resume)(state, context) {
            Signal::Pushed => {}
            Signal::Done => {
                (*context).stack.pop();
                if (*context).stack.top == floor {
                    return None;
                }
            }
            Signal::Ask(question) => return Some(question),
        }
    }
}

/// How deep frames may be resumed at once before a push yields to the
/// driver: bounds the native stack.
const DIRECT: u32 = 256;

/// A call through the stack: push, yield, read the slot.
macro_rules! stacked {
    ($resume:ident, $call:expr) => {{
        let (_, marker) = unsafe { $resume.context().stack.push($call) };
        $resume = yield Signal::Pushed;
        unsafe { $resume.context().stack.take_result(marker) }
    }};
}

/// A call through the stack resumed at once: push, resume by a static
/// call, pop where it ended; where it yielded, yield, and read the slot.
macro_rules! direct {
    ($resume:ident, $call:expr) => {{
        let context = $resume.context();
        let (at, marker) = unsafe { context.stack.push($call) };
        if context.direct < DIRECT {
            context.direct += 1;
            let state = unsafe { Pin::new_unchecked(&mut *at) }.resume($resume);
            let context = $resume.context();
            context.direct -= 1;
            match state {
                CoroutineState::Complete(value) => {
                    unsafe { context.stack.pop() };
                    value
                }
                CoroutineState::Yielded(signal) => {
                    $resume = yield signal;
                    unsafe { $resume.context().stack.take_result(marker) }
                }
            }
        } else {
            $resume = yield Signal::Pushed;
            unsafe { $resume.context().stack.take_result(marker) }
        }
    }};
}

/// A call nested in the caller's state: its yields passed on.
macro_rules! nested {
    ($resume:ident, $call:expr) => {{
        let mut child = $call;
        loop {
            match Pin::new(&mut child).resume($resume) {
                CoroutineState::Yielded(signal) => $resume = yield signal,
                CoroutineState::Complete(value) => break value,
            }
        }
    }};
}

/// The read of an answer, as a coroutine: it yields the question until
/// the answer is there.
fn answered(question: u32) -> impl Coroutine<Resume, Yield = Signal, Return = Result<u64, Wrong>> + Copy {
    #[coroutine]
    move |mut resume: Resume| loop {
        if let Some(answer) = resume.context().answers[question as usize] {
            return Ok(answer);
        }
        resume = yield Signal::Ask(question);
    }
}

/// `evaluate` and `apply` in one shape: `$recursive` is how a call that
/// closes a cycle is made, `$other` how any other call is.
macro_rules! shape {
    ($module:ident, $recursive:ident, $other:ident) => {
        mod $module {
            use super::*;

            pub fn evaluate(
                environment: u32,
                term: u32,
            ) -> impl Coroutine<Resume, Yield = Signal, Return = Result<u32, Wrong>> + Copy {
                #[coroutine]
                move |mut resume: Resume| {
                    resume.context().step()?;
                    Ok(match resume.context().terms[term as usize] {
                        Form::Number(number) => resume.context().value(Node::Number(number)),
                        Form::Variable(index) => {
                            resume.context().lookup(environment, index).ok_or(Wrong::Malformed)?
                        }
                        Form::Function { body } => {
                            resume.context().value(Node::Closure { body, environment })
                        }
                        Form::Application { function, argument } => {
                            let function = $recursive!(resume, evaluate(environment, function))?;
                            let argument = $recursive!(resume, evaluate(environment, argument))?;
                            $other!(resume, apply(function, argument))?
                        }
                        Form::Add { left, right } => {
                            let left = $recursive!(resume, evaluate(environment, left))?;
                            let right = $recursive!(resume, evaluate(environment, right))?;
                            resume.context().add(left, right)?
                        }
                        Form::Read { question } => {
                            let answer = $other!(resume, answered(question))?;
                            resume.context().value(Node::Number(answer))
                        }
                    })
                }
            }

            pub fn apply(
                function: u32,
                argument: u32,
            ) -> impl Coroutine<Resume, Yield = Signal, Return = Result<u32, Wrong>> + Copy {
                #[coroutine]
                move |mut resume: Resume| {
                    resume.context().step()?;
                    match resume.context().values[function as usize] {
                        Node::Closure { body, environment } => {
                            let environment =
                                resume.context().push_environment(environment, argument);
                            $recursive!(resume, evaluate(environment, body))
                        }
                        Node::Number(_) => Err(Wrong::Malformed),
                    }
                }
            }
        }
    };
}

shape!(every, stacked, stacked);
shape!(every_direct, direct, direct);
shape!(recursive, stacked, nested);
shape!(recursive_direct, direct, nested);

// The run.

/// A tree of sums `depth` deep, whose leaves are numbers, reads, and
/// functions applied; its root.
fn tree(terms: &mut Vec<Form>, depth: u32, seed: &mut u64, questions: u32) -> u32 {
    let add = |terms: &mut Vec<Form>, form: Form| {
        terms.push(form);
        (terms.len() - 1) as u32
    };
    if depth == 0 {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let pick = (*seed >> 33) % 10;
        return match pick {
            0..=3 => add(terms, Form::Number(pick)),
            4..=5 => add(terms, Form::Read { question: ((*seed >> 40) as u32) % questions }),
            _ => {
                // (fun x => (fun y => x + y) 2) 1
                let x = add(terms, Form::Variable(1));
                let y = add(terms, Form::Variable(0));
                let sum = add(terms, Form::Add { left: x, right: y });
                let inner = add(terms, Form::Function { body: sum });
                let two = add(terms, Form::Number(2));
                let body = add(terms, Form::Application { function: inner, argument: two });
                let outer = add(terms, Form::Function { body });
                let one = add(terms, Form::Number(1));
                add(terms, Form::Application { function: outer, argument: one })
            }
        };
    }
    let left = tree(terms, depth - 1, seed, questions);
    let right = tree(terms, depth - 1, seed, questions);
    add(terms, Form::Add { left, right })
}

/// Instructions and cycles of this thread (macOS `thread_selfcounts`).
fn counts() -> (u64, u64) {
    unsafe extern "C" {
        fn syscall(number: i32, ...) -> i32;
    }
    let mut counts = [0_u64; 2];
    unsafe { syscall(186, 1_i32, counts.as_mut_ptr(), 16_usize) };
    (counts[0], counts[1])
}

const QUESTIONS: u32 = 64;
const DEPTH: u32 = 14;
const RUNS: u32 = 200;
/// The answers missing at the start of each run where it stops.
const MISSING: u32 = 4;

fn main() {
    let arguments: Vec<String> = std::env::args().collect();
    let shape = arguments.get(1).map_or("plain", String::as_str).to_owned();
    let stops = arguments.iter().any(|argument| argument == "stops");
    let mut terms = Vec::new();
    let root = tree(&mut terms, DEPTH, &mut 7, QUESTIONS);
    let mut context = Context {
        terms,
        values: Vec::with_capacity(1 << 20),
        environments: vec![(0, 0)],
        answers: vec![None; QUESTIONS as usize],
        steps: u64::MAX,
        stack: FrameStack::new(1 << 24),
        direct: 0,
    };
    let answers: Vec<Option<u64>> = (0..QUESTIONS).map(|q| Some(u64::from(q) * 3)).collect();
    // Calls, counted on the plain shape by the steps: one per `evaluate`
    // and per `apply`; the reads are counted apart.
    context.answers.clone_from(&answers);
    let before = context.steps;
    let expected = plain::evaluate(&mut context, 0, root).unwrap();
    let expected = context.values[expected as usize];
    let calls = before - context.steps;
    let reads = context.terms.iter().filter(|form| matches!(form, Form::Read { .. })).count();
    // Each application in the tree is evaluated once, so `apply` is
    // called once for each.
    let applies =
        context.terms.iter().filter(|form| matches!(form, Form::Application { .. })).count() as u64;
    let mut asked = 0_u64;
    let start = (counts(), std::time::Instant::now());
    for run in 0..RUNS {
        context.values.clear();
        context.environments.truncate(1);
        context.answers.clone_from(&answers);
        if stops {
            for missing in 0..MISSING {
                context.answers[((run * 7 + missing * 13) % QUESTIONS) as usize] = None;
            }
        }
        let value = match shape.as_str() {
            "plain" => loop {
                match plain::evaluate(&mut context, 0, root) {
                    Err(Wrong::Stopped(question)) => {
                        asked += 1;
                        context.answers[question as usize] = answers[question as usize];
                        context.values.clear();
                        context.environments.truncate(1);
                    }
                    result => break result.unwrap(),
                }
            },
            _ => {
                let pointer: *mut Context = &raw mut context;
                unsafe {
                    let marker = match shape.as_str() {
                        "every" => (*pointer).stack.push(every::evaluate(0, root)).1,
                        "every_direct" => (*pointer).stack.push(every_direct::evaluate(0, root)).1,
                        "recursive" => (*pointer).stack.push(recursive::evaluate(0, root)).1,
                        "recursive_direct" => {
                            (*pointer).stack.push(recursive_direct::evaluate(0, root)).1
                        }
                        other => panic!("no shape {other}"),
                    };
                    while let Some(question) = drive(pointer, 0) {
                        asked += 1;
                        (&mut (*pointer).answers)[question as usize] = answers[question as usize];
                    }
                    (*pointer).stack.take_result(marker).unwrap()
                }
            }
        };
        assert_eq!(context.values[black_box(value) as usize], expected);
    }
    let (end, elapsed) = (counts(), start.1.elapsed());
    let all = (calls + reads as u64) * u64::from(RUNS);
    let instructions = end.0 - start.0.0;
    let cycles = end.1 - start.0.1;
    println!(
        "shape={shape}\tstops={stops}\tcalls_per_run={}\tevaluate={}\tapply={applies}\tread={reads}\truns={RUNS}\tasked={asked}\t\
         instructions={instructions}\tcycles={cycles}\tnanoseconds={}\t\
         instructions_per_call={:.2}\tcycles_per_call={:.2}\tnanoseconds_per_call={:.2}\t\
         frame_bytes_evaluate={}\tframe_bytes_apply={}\tstack_high={}",
        calls + reads as u64,
        calls - applies,
        elapsed.as_nanos(),
        instructions as f64 / all as f64,
        cycles as f64 / all as f64,
        elapsed.as_nanos() as f64 / all as f64,
        frame_bytes(&shape).0,
        frame_bytes(&shape).1,
        context.stack.high,
    );
}

/// The bytes of the states of `evaluate` and `apply` in a shape.
fn frame_bytes(shape: &str) -> (usize, usize) {
    match shape {
        "every" => (size_of_val(&every::evaluate(0, 0)), size_of_val(&every::apply(0, 0))),
        "every_direct" => {
            (size_of_val(&every_direct::evaluate(0, 0)), size_of_val(&every_direct::apply(0, 0)))
        }
        "recursive" => {
            (size_of_val(&recursive::evaluate(0, 0)), size_of_val(&recursive::apply(0, 0)))
        }
        "recursive_direct" => (
            size_of_val(&recursive_direct::evaluate(0, 0)),
            size_of_val(&recursive_direct::apply(0, 0)),
        ),
        _ => (0, 0),
    }
}
