//! A part of the state of a check that an attempt takes back: it marks
//! where it stands, and an attempt that ends keeps what changed since
//! the mark or takes it back (`back`). Each part keeps its own trail and
//! its own count of the marks open on it, and its `back` is given that
//! part alone, so the order in which two parts come back cannot matter:
//! where one part's take-back reads another, the two are one part.
//!
//! **A part added cannot be forgotten.** A state made of parts is written
//! once, by `parts!`, which makes its mark and names every field in its
//! `mark`, `keep` and `back`: a field is a part by its type, so one added
//! is marked with the others. A state that marks its fields by hand
//! destructures itself, so a field added does not build until it says
//! how it comes back.
//!
//! The marks nest: the last one made is the first one ended, and each is
//! moved into the one call that ends it. The rules end every mark in a
//! bracket (`luminus_rules_typing`, `attempt`), so none is left open.
//!
//! The design is the trail of a Prolog machine (Warren, 1983), one for
//! each table: an attempt backtracks only to the states before it
//! (Conchon and Filliâtre, "Semi-persistent data structures", 2007), so
//! a trail is all it needs. rustc keeps one shared undo log for every
//! table (`rustc_infer`, `snapshot`), which here would give each view of
//! a check a type of log and remove no order the parts need.
//!
//! Time: each part states its own; a state of parts marks and ends in
//! O(its fields) beside them. Space: none of its own.

/// A part of the state that an attempt takes back.
pub trait Part {
    /// Where the part stood at a mark, moved into the call that ends it.
    type Mark;

    /// Marks where the part stands, to keep or take back. Marks nest.
    fn mark(&mut self) -> Self::Mark;

    /// Keeps what changed since the mark.
    fn keep(&mut self, mark: Self::Mark);

    /// Takes back what changed since the mark.
    fn back(&mut self, mark: Self::Mark);
}

/// A part that may be absent: marked where present. A mark ends the part
/// it was made on; one made where it was absent ends nothing.
impl<P: Part> Part for Option<P> {
    type Mark = Option<P::Mark>;

    fn mark(&mut self) -> Self::Mark {
        self.as_mut().map(Part::mark)
    }

    fn keep(&mut self, mark: Self::Mark) {
        if let (Some(part), Some(mark)) = (self.as_mut(), mark) {
            part.keep(mark);
        }
    }

    fn back(&mut self, mark: Self::Mark) {
        if let (Some(part), Some(mark)) = (self.as_mut(), mark) {
            part.back(mark);
        }
    }
}

impl<P: Part + ?Sized> Part for Box<P> {
    type Mark = P::Mark;

    fn mark(&mut self) -> Self::Mark {
        (**self).mark()
    }

    fn keep(&mut self, mark: Self::Mark) {
        (**self).keep(mark);
    }

    fn back(&mut self, mark: Self::Mark) {
        (**self).back(mark);
    }
}

/// A state whose every field is a part, and its mark, from one list: the
/// state is marked, kept and taken back field by field, so a field added
/// is marked with the others.
///
/// ```
/// use luminus_structures::{Part, TrailedMap};
///
/// luminus_structures::parts! {
///     /// The memos.
///     pub struct Memos, pub MemosMark {
///         /// What was found.
///         found: TrailedMap<u32, u32>,
///     }
/// }
///
/// let mut memos = Memos { found: TrailedMap::new() };
/// let mark = memos.mark();
/// memos.found.insert(1, 2);
/// memos.back(mark);
/// assert!(memos.found.get(&1).is_none());
/// ```
///
/// A field that says nothing of how it comes back does not build:
///
/// ```compile_fail,E0277
/// luminus_structures::parts! {
///     pub struct Memos, pub MemosMark {
///         found: Vec<u32>,
///     }
/// }
/// ```
#[macro_export]
macro_rules! parts {
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident, $mark_vis:vis $mark:ident {
            $($(#[$doc:meta])* $field_vis:vis $field:ident: $type:ty,)*
        }
    ) => {
        $(#[$meta])*
        $vis struct $name {
            $($(#[$doc])* $field_vis $field: $type,)*
        }

        /// Where each part stood at a mark.
        #[must_use]
        $mark_vis struct $mark {
            $($field: <$type as $crate::Part>::Mark,)*
        }

        impl $crate::Part for $name {
            type Mark = $mark;

            fn mark(&mut self) -> $mark {
                let Self { $($field,)* } = self;
                $mark {
                    $($field: $crate::Part::mark($field),)*
                }
            }

            fn keep(&mut self, mark: $mark) {
                let Self { $($field,)* } = self;
                $($crate::Part::keep($field, mark.$field);)*
            }

            fn back(&mut self, mark: $mark) {
                let Self { $($field,)* } = self;
                $($crate::Part::back($field, mark.$field);)*
            }
        }
    };
}
