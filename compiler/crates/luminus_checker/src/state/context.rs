//! The parts in work around the walk, as one stack of frames.
//!
//! A frame is pushed where a part begins and popped where it ends, so
//! the frames of every kind nest as the parts do, and a pop names the
//! kind it expects at the top: a part that forgot its frame is found at
//! the next pop, not where a stack of another kind is read out of step.
//!
//! **Kinds.** Each kind of frame is a type that is `Framed`. A frame is
//! named by its place in the stack, which stays its own while it is in
//! work, whatever is pushed above it.
//!
//! **Cost.** Each frame keeps the place of the frame of its kind that it
//! hides, and the context the innermost of each kind, as the scope keeps
//! names (`state/elaboration.rs`): pushing, popping and the innermost of a kind
//! are O(1), and the frames of a kind, innermost first, cost one step
//! each, whatever the frames of other kinds between them.

use crate::tokens::CallInWork;
use crate::walk::environment::EnvironmentInWork;
use crate::walk::front::Front;
use crate::walk::local::TypeLabel;
use crate::walk::loops::{FunctionBody, InWork, Recursive};
use crate::walk::measure::Fuel;
use crate::walk::writes::Ends;

/// A statement of a block whose value is walked, by a number of its own
/// (`walk/expression.rs`, `statements_made`).
pub(crate) struct OpenStatement(pub(crate) u32);

pub(crate) enum Frame<'s> {
    /// Where a part that gives a new value is bound (`walk/front.rs`).
    Front(Front<'s>),
    Statement(OpenStatement),
    /// A part whose ends give what it writes (`walk/writes.rs`).
    Ends(Ends<'s>),
    Loop(InWork<'s>),
    /// A function written in a body that calls itself (`walk/loops.rs`).
    Recursive(Recursive<'s>),
    /// The fuel of a join point whose body is in work (`walk/measure.rs`).
    Fuel(Fuel),
    /// A call whose arguments are walked (`tokens/`).
    Call(CallInWork),
    /// A `type` with a label, whose constructors are written: the label
    /// names it in its body (`walk/local.rs`).
    Type(TypeLabel<'s>),
    /// The body of a function or a lambda written in a body: no jump
    /// crosses it (`walk/loops.rs`).
    Body(FunctionBody),
    /// A lambda whose environment is in work (`walk/environment.rs`).
    Environment(EnvironmentInWork),
}

const KINDS: usize = 10;

/// A kind of frame.
pub(crate) trait Framed<'s>: Sized + 's {
    const KIND: usize;
    fn of<'a>(frame: &'a Frame<'s>) -> Option<&'a Self>;
    fn of_mut<'a>(frame: &'a mut Frame<'s>) -> Option<&'a mut Self>;
    fn framed(self) -> Frame<'s>;
    fn unframed(frame: Frame<'s>) -> Option<Self>;
}

macro_rules! framed {
    ($($kind:literal $variant:ident($type:ty),)*) => {
        impl Frame<'_> {
            fn kind(&self) -> usize {
                match self {
                    $(Frame::$variant(_) => $kind,)*
                }
            }
        }

        $(impl<'s> Framed<'s> for $type {
            const KIND: usize = $kind;

            fn of<'a>(frame: &'a Frame<'s>) -> Option<&'a Self> {
                match frame {
                    Frame::$variant(it) => Some(it),
                    _ => None,
                }
            }

            fn of_mut<'a>(frame: &'a mut Frame<'s>) -> Option<&'a mut Self> {
                match frame {
                    Frame::$variant(it) => Some(it),
                    _ => None,
                }
            }

            fn framed(self) -> Frame<'s> {
                Frame::$variant(self)
            }

            fn unframed(frame: Frame<'s>) -> Option<Self> {
                match frame {
                    Frame::$variant(it) => Some(it),
                    _ => None,
                }
            }
        })*
    };
}

framed! {
    0 Front(Front<'s>),
    1 Statement(OpenStatement),
    2 Ends(Ends<'s>),
    3 Loop(InWork<'s>),
    4 Recursive(Recursive<'s>),
    5 Fuel(Fuel),
    6 Call(CallInWork),
    7 Type(TypeLabel<'s>),
    8 Body(FunctionBody),
    9 Environment(EnvironmentInWork),
}

struct Entry<'s> {
    frame: Frame<'s>,
    /// The frame of its kind it hides.
    hidden: Option<usize>,
}

#[derive(Default)]
pub(crate) struct Context<'s> {
    frames: Vec<Entry<'s>>,
    innermost: [Option<usize>; KINDS],
}

impl<'s> Context<'s> {
    /// Pushes a frame; its place.
    pub(crate) fn push<T: Framed<'s>>(&mut self, frame: T) -> usize {
        let at = self.frames.len();
        let hidden = self.innermost[T::KIND].replace(at);
        self.frames.push(Entry {
            frame: frame.framed(),
            hidden,
        });
        at
    }

    /// Pops the frame at the top, which is of the kind `T`.
    ///
    /// # Panics
    ///
    /// Where the top is of another kind: the parts did not nest.
    pub(crate) fn pop<T: Framed<'s>>(&mut self) -> T {
        let entry = self.frames.pop().expect("a frame is in work");
        let kind = entry.frame.kind();
        self.innermost[kind] = entry.hidden;
        T::unframed(entry.frame).expect("the frame popped is the innermost")
    }

    /// The frame at a place, which is of the kind `T`.
    pub(crate) fn get<T: Framed<'s>>(&self, at: usize) -> &T {
        T::of(&self.frames[at].frame).expect("a frame of its kind")
    }

    pub(crate) fn get_mut<T: Framed<'s>>(&mut self, at: usize) -> &mut T {
        T::of_mut(&mut self.frames[at].frame).expect("a frame of its kind")
    }

    /// The innermost frame of the kind `T`, with its place.
    pub(crate) fn innermost<T: Framed<'s>>(&self) -> Option<(usize, &T)> {
        let at = self.innermost[T::KIND]?;
        Some((at, self.get(at)))
    }

    pub(crate) fn last<T: Framed<'s>>(&self) -> Option<&T> {
        self.innermost().map(|(_, frame)| frame)
    }

    pub(crate) fn last_mut<T: Framed<'s>>(&mut self) -> Option<&mut T> {
        let at = self.innermost[T::KIND]?;
        Some(self.get_mut(at))
    }

    /// Whether a frame of the kind `T` is in work.
    pub(crate) fn any<T: Framed<'s>>(&self) -> bool {
        self.innermost[T::KIND].is_some()
    }

    /// The places of the frames of the kind `T`, innermost first.
    pub(crate) fn places<T: Framed<'s>>(&self) -> impl Iterator<Item = usize> + '_ {
        std::iter::successors(self.innermost[T::KIND], |&at| self.frames[at].hidden)
    }

    /// The frames of the kind `T`, innermost first, with their places.
    pub(crate) fn iter<T: Framed<'s>>(&self) -> impl Iterator<Item = (usize, &T)> + '_ {
        self.places::<T>().map(|at| (at, self.get(at)))
    }
}
