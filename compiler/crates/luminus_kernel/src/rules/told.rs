//! What the engine tells of a call while its rule types it: that it
//! begins, each argument given, that it was made, and that it was typed.
//! The rule of a call tells of each moment once, and names no analysis.
//! What an analysis does at a moment is a rule of the analysis, in its
//! file, which the table lists (`extension.rs`, `listens`).
//!
//! An analysis keeps what it found of a call in the call itself, as a
//! fact of a type of its own: whoever can name the type reads it, and
//! only the analysis that owns the type makes one. So the count of uses
//! reads the verdict the analysis of actions found, and neither is
//! handed the state of the other.
//!
//! Time: a moment is O(the analyses that listen to it), and a fact is
//! found in O(the facts of the call), which are as many as the analyses
//! that keep one.

use std::any::{Any, TypeId};

use luminus_terms::{Class, Kind};

use crate::rules::typing::Telescope;
use crate::rules::value::Value;

/// A moment of a call, as the table lists who listens to it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Told {
    CallBegins,
    ArgumentGiven,
    CallMade,
    CallTyped,
}

impl Told {
    pub(crate) const COUNT: usize = 4;
}

/// A moment of a call, with what is known at it.
pub(crate) enum Moment<'m, U> {
    /// The function is known, and no argument was given yet.
    CallBegins { telescope: &'m Telescope },
    /// An argument was given to the binder at `position`, of a mark and
    /// a type.
    ArgumentGiven {
        position: usize,
        mark: Option<Class>,
        type_: Value<U>,
        value: Value<U>,
    },
    /// Every argument was given. `holds` says whether the argument at a
    /// position holds what must end.
    CallMade {
        telescope: &'m Telescope,
        holds: &'m dyn Fn(u32) -> bool,
    },
    /// The type of the call was found.
    CallTyped { telescope: &'m Telescope },
}

impl<U> Moment<'_, U> {
    /// Which moment it is.
    pub(crate) fn told(&self) -> Told {
        match self {
            Moment::CallBegins { .. } => Told::CallBegins,
            Moment::ArgumentGiven { .. } => Told::ArgumentGiven,
            Moment::CallMade { .. } => Told::CallMade,
            Moment::CallTyped { .. } => Told::CallTyped,
        }
    }
}

/// A call while its rule types it: what every analysis may read of it,
/// and what each found.
pub(crate) struct Calling<U, P> {
    place: P,
    function: Value<U>,
    function_type: Value<U>,
    kind: Kind,
    in_cycle: Option<usize>,
    facts: Vec<(TypeId, Box<dyn Any>)>,
}

impl<U: Copy, P: Copy> Calling<U, P> {
    /// A call of `function`, of a function type of `kind`, that stands
    /// at `place`; `in_cycle` is the mention of the member in work it
    /// calls, where it calls one.
    pub(crate) fn new(
        place: P,
        (function, function_type): (Value<U>, Value<U>),
        kind: Kind,
        in_cycle: Option<usize>,
    ) -> Self {
        Self {
            place,
            function,
            function_type,
            kind,
            in_cycle,
            facts: Vec::new(),
        }
    }

    pub(crate) fn place(&self) -> P {
        self.place
    }

    pub(crate) fn function(&self) -> Value<U> {
        self.function
    }

    pub(crate) fn function_type(&self) -> Value<U> {
        self.function_type
    }

    pub(crate) fn kind(&self) -> Kind {
        self.kind
    }

    pub(crate) fn in_cycle(&self) -> Option<usize> {
        self.in_cycle
    }

    /// Keeps a fact of the call, in place of the one of its type.
    pub(crate) fn say<F: 'static>(&mut self, fact: F) {
        let key = TypeId::of::<F>();
        match self.facts.iter_mut().find(|(of, _)| *of == key) {
            Some((_, kept)) => *kept = Box::new(fact),
            None => self.facts.push((key, Box::new(fact))),
        }
    }

    /// The fact of a type, where one was said.
    pub(crate) fn fact<F: 'static>(&self) -> Option<&F> {
        let key = TypeId::of::<F>();
        self.facts
            .iter()
            .find(|(of, _)| *of == key)
            .and_then(|(_, kept)| kept.downcast_ref())
    }

    /// The fact of a type, to write, where one was said.
    pub(crate) fn fact_mut<F: 'static>(&mut self) -> Option<&mut F> {
        let key = TypeId::of::<F>();
        self.facts
            .iter_mut()
            .find(|(of, _)| *of == key)
            .and_then(|(_, kept)| kept.downcast_mut())
    }
}
