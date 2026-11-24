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
use crate::features::uses::Uses;
use crate::world::{Asked, Standing, Typed};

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

/// A question of typing: whether a term has the type asked, or what type
/// it has.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TypingQuestion {
    Check(Check),
    Infer(Infer),
}

impl TypingQuestion {
    pub(crate) fn asked(self) -> Handle<Asked> {
        match self {
            TypingQuestion::Check(Check(asked, _)) | TypingQuestion::Infer(Infer(asked, _)) => {
                asked
            }
        }
    }

    fn tag(self) -> Tag {
        match self {
            TypingQuestion::Check(Check(_, tag)) | TypingQuestion::Infer(Infer(_, tag)) => tag,
        }
    }
}

impl From<Check> for TypingQuestion {
    fn from(question: Check) -> TypingQuestion {
        TypingQuestion::Check(question)
    }
}

impl From<Infer> for TypingQuestion {
    fn from(question: Infer) -> TypingQuestion {
        TypingQuestion::Infer(question)
    }
}

/// What a typing used where it stands (`features/uses.rs`): the replay of
/// the log its answer keeps (`features/answers.rs`, `count`). Its subject
/// is the form of the term typed, so the count of a term that is a hole is
/// the elaborator's.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Count(pub(crate) TypingQuestion, pub(crate) Standing);

impl Count {
    pub fn typing(self) -> TypingQuestion {
        self.0
    }

    pub fn standing(self) -> Standing {
        self.1
    }
}

impl Value for Count {
    fn id(self) -> ValueId {
        let (typing, standing) = (self.0, self.1);
        let checks = matches!(typing, TypingQuestion::Check(_));
        let standing = match standing {
            Standing::Runs => 0,
            Standing::Tracked => 1,
            Standing::Erased => 2,
        };
        let code = typing.tag() as u32 | u32::from(checks) << 8 | standing << 9;
        (typing.asked(), code).id()
    }
    fn of(id: ValueId) -> Count {
        let (asked, code) = <(Handle<Asked>, u32)>::of(id);
        let tag = Tag::ALL[(code & 0xff) as usize];
        let typing = match code >> 8 & 1 {
            1 => TypingQuestion::Check(Check(asked, tag)),
            _ => TypingQuestion::Infer(Infer(asked, tag)),
        };
        let standing = match code >> 9 {
            0 => Standing::Runs,
            1 => Standing::Tracked,
            _ => Standing::Erased,
        };
        Count(typing, standing)
    }
}

impl Question for Count {
    type Answer = Uses;
    type Owner = Typing;
    fn subject(self) -> Option<TypeId> {
        Some(form_kind(self.0.tag()))
    }
    fn join(self, first: Uses, second: Uses) -> Option<Uses> {
        (first == second).then_some(first)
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

    /// The count of what `typing` used, where it stands at `standing`.
    pub fn count(&self, typing: TypingQuestion, standing: Standing) -> Count {
        Count(typing, standing)
    }

    /// What a question of typing asks.
    pub fn typing_asked(&self, question: TypingQuestion) -> Asked {
        self.asked(question.asked())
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
