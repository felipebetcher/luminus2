//! The questions every feature answers of a term: what type it has
//! (`Infer`), and whether it has the type asked (`Check`). Each is a word,
//! the handle of its `Asked` in the world with the form of its term
//! beside it: the form is the question's subject, so the rules of a form
//! are the rules for that subject, and a feature answers only its own
//! forms.
//!
//! A form no feature answers yet is refused with what it is
//! (`Wrong::Unread`), and a form that answers `Infer` alone is checked by
//! inferring its type and fitting it to the one asked.

use std::any::TypeId;

use luminus_rules::{Feature, Kind, Question, Value, ValueId};
use luminus_structures::Handle;
use luminus_terms::Tag;

use crate::World;
use crate::world::{Asked, Typed};

/// What type a term has.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Infer(pub(crate) Handle<Asked>, pub(crate) Tag);

/// Whether a term has the type asked.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Check(pub(crate) Handle<Asked>, pub(crate) Tag);

fn word(id: Handle<Asked>, tag: Tag) -> ValueId {
    (id, tag as u32).id()
}

fn read(id: ValueId) -> (Handle<Asked>, Tag) {
    let (asked, tag) = <(Handle<Asked>, u32)>::of(id);
    (asked, Tag::ALL[tag as usize])
}

impl Value for Infer {
    fn id(self) -> ValueId {
        word(self.0, self.1)
    }
    fn of(id: ValueId) -> Infer {
        let (asked, tag) = read(id);
        Infer(asked, tag)
    }
}

impl Value for Check {
    fn id(self) -> ValueId {
        word(self.0, self.1)
    }
    fn of(id: ValueId) -> Check {
        let (asked, tag) = read(id);
        Check(asked, tag)
    }
}

/// The feature every other builds on: the questions of a term.
pub struct Typing;
impl Feature for Typing {}

impl Question for Infer {
    type Answer = Typed;
    type Owner = Typing;
    fn subject(self) -> Option<TypeId> {
        Some(form_kind(self.1))
    }
    fn join(self, first: Typed, second: Typed) -> Option<Typed> {
        (first == second).then_some(first)
    }
}

impl Question for Check {
    type Answer = Typed;
    type Owner = Typing;
    fn subject(self) -> Option<TypeId> {
        Some(form_kind(self.1))
    }
    fn join(self, first: Typed, second: Typed) -> Option<Typed> {
        (first == second).then_some(first)
    }
}

impl World<'_> {
    pub fn infer(&self, asked: Asked) -> Infer {
        Infer(self.asked.intern(asked), self.tag(asked.source, asked.term))
    }

    pub fn check(&self, asked: Asked) -> Check {
        Check(self.asked.intern(asked), self.tag(asked.source, asked.term))
    }

    /// What `Infer` asks.
    pub fn inferring(&self, question: Infer) -> Asked {
        self.asked(question.0)
    }

    /// What `Check` asks.
    pub fn checking(&self, question: Check) -> Asked {
        self.asked(question.0)
    }

    pub(crate) fn asked(&self, id: Handle<Asked>) -> Asked {
        *self.asked.get(id)
    }
}

/// Declares the kind of the terms of each form, with the feature that
/// owns it.
macro_rules! forms {
    ($($tag:ident => $kind:ident of $owner:ty),* $(,)?) => {
        $(
            #[doc = concat!("The terms of the form `", stringify!($tag), "`.")]
            pub struct $kind;
            impl Kind for $kind {
                type Owner = $owner;
            }
        )*

        /// The kind of the terms of a form.
        fn form_kind(tag: Tag) -> TypeId {
            match tag {
                $(Tag::$tag => TypeId::of::<$kind>(),)*
            }
        }
    };
}

forms! {
    Variable => VariableForm of crate::features::variables::Variables,
    Mention => MentionForm of crate::features::mentions::Mentions,
    Sort => SortForm of crate::features::sorts::Sorts,
    Unknown => UnknownForm of Typing,
    Application => ApplicationForm of crate::features::functions::Functions,
    FunctionType => FunctionTypeForm of crate::features::functions::Functions,
    Function => FunctionForm of crate::features::functions::Functions,
    Branch => BranchForm of Typing,
    Match => MatchForm of crate::features::matches::Matches,
    Sequence => SequenceForm of crate::features::sequences::Sequences,
    TupleType => TupleTypeForm of crate::features::tuples::Tuples,
    Tuple => TupleForm of crate::features::tuples::Tuples,
    Projection => ProjectionForm of crate::features::tuples::Tuples,
    Cast => CastForm of crate::features::casts::Casts,
    Ap => ApForm of crate::features::casts::Casts,
    Number => NumberForm of crate::features::numbers::Numbers,
    List => ListForm of crate::features::numbers::Numbers,
    Offset => OffsetForm of crate::features::numbers::Numbers,
    Decided => DecidedForm of crate::features::decided::Decided,
    Array => ArrayForm of crate::features::memory::Memory,
    Sized => SizedForm of crate::features::memory::Memory,
    Field => FieldForm of crate::features::memory::Memory,
    Cut => CutForm of crate::features::memory::cut::Cut,
    Mend => MendForm of crate::features::memory::cut::Cut,
}
