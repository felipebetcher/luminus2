//! The variables of a term and the binders they name.
//!
//! A variable is held as how many binders stand between it and its
//! binder, counted from the innermost (de Bruijn's indices, "Lambda
//! calculus notation with nameless dummies", 1972), so a term means the
//! same wherever it stands and equal terms are one node. A place where a
//! term is written or read stands under binders; a binder is named from
//! anywhere inside it by the binders outside it (de Bruijn's levels).
//! Only this crate reads those counts: whoever reads a term asks the
//! functions here what a variable names, and hands back what they gave.
//! So how a variable is held can change here and nowhere else.
//!
//! - `Index` is a variable as a term holds it.
//! - `Depth` is the binders that stand around a place.
//! - `BinderLevel` is one binder, by the binders outside it.
//! - `Inside` is where a walk of a term stands: the binders of the term
//!   opened around a part, and the solutions of unknowns read on the
//!   way, so that a variable of the part is read as the binder outside
//!   the term it names, or as none.
//! - `Opened` is the binders a reader of a term opened, each with what
//!   the reader keeps of it, under the binders around the term.
//!
//! Time: each function is O(1) but `Opened::hide`, O(the binders it
//! hides). Space: none but what `Opened` keeps.

/// A variable of a term: the binder it names, counted from the innermost
/// binder around it.
/// Ordered so that a list of variables has one order, and no more.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Index(pub(crate) u32);

/// The binders that stand around a place where a term is written or
/// read: a term made there may name each of them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Depth(pub(crate) u32);

/// A binder, by the binders that stood outside it when it was opened:
/// the same binder from any place inside it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct BinderLevel(pub(crate) u32);

/// What a variable names among some binders that stand innermost around
/// it (`Index::among`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Among {
    /// One of them, by its position counted from the outermost of them.
    Binder(u32),
    /// A binder outside them, named as a variable is there.
    Outside(Index),
}

impl Index {
    /// The binder that a variable stands right inside of.
    pub const INNERMOST: Self = Self(0);

    /// The same binder, named from a place under `binders` more binders.
    #[must_use]
    pub fn under(self, binders: u32) -> Self {
        Self(self.0 + binders)
    }

    /// What the variable names among the `count` binders innermost
    /// around it: the parameters of a lemma read in its statement, the
    /// names of a frame of an environment, the binders a printer opened.
    #[must_use]
    pub fn among(self, count: u32) -> Among {
        match self.0.checked_sub(count) {
            None => Among::Binder(count - 1 - self.0),
            Some(outside) => Among::Outside(Self(outside)),
        }
    }
}

impl Depth {
    /// A place under no binder.
    pub const OUTERMOST: Self = Self(0);

    /// A place under `binders` more binders than this one.
    #[must_use]
    pub fn deeper(self, binders: u32) -> Self {
        Self(self.0 + binders)
    }

    /// Whether a place at this depth sees every binder a place at
    /// `other` sees: it stands there or inside it.
    #[must_use]
    pub fn encloses(self, other: Self) -> bool {
        other.0 <= self.0
    }

    /// Whether a place at this depth stands inside a binder.
    #[must_use]
    pub fn sees(self, binder: BinderLevel) -> bool {
        binder.0 < self.0
    }

    /// The binder a binder opened at a place at this depth is.
    #[must_use]
    pub fn next_binder(self) -> BinderLevel {
        BinderLevel(self.0)
    }

    /// The binder opened last around a place at this depth; none under
    /// no binder.
    #[must_use]
    pub fn innermost(self) -> Option<BinderLevel> {
        self.0.checked_sub(1).map(BinderLevel)
    }

    /// The binder a variable read at this depth names; none for one that
    /// names a binder no place at this depth stands in.
    #[must_use]
    pub fn binder_of(self, variable: Index) -> Option<BinderLevel> {
        self.0.checked_sub(variable.0 + 1).map(BinderLevel)
    }

    /// The variable that names a binder from this depth; none where the
    /// binder does not stand around it.
    #[must_use]
    pub fn variable_of(self, binder: BinderLevel) -> Option<Index> {
        self.0.checked_sub(binder.0 + 1).map(Index)
    }

    /// The binders around a place at this depth, the outermost first.
    pub fn binders(self) -> impl DoubleEndedIterator<Item = BinderLevel> + ExactSizeIterator {
        (0..self.0).map(BinderLevel)
    }

    /// How many binders stand between `outer` and this depth, where this
    /// one encloses it.
    #[must_use]
    pub fn binders_since(self, outer: Self) -> Option<u32> {
        self.0.checked_sub(outer.0)
    }
}

impl BinderLevel {
    /// Where the binder stands among `count` binders opened one inside
    /// another at `outside`, counted from the first; none where it is not
    /// one of them.
    #[must_use]
    pub fn position_in(self, outside: Depth, count: u32) -> Option<u32> {
        self.0
            .checked_sub(outside.0)
            .filter(|position| *position < count)
    }

    /// The depth of a place right outside this binder, where it opened.
    #[must_use]
    pub fn outside(self) -> Depth {
        Depth(self.0)
    }

    /// The depth of a place right inside this binder.
    #[must_use]
    pub fn inside(self) -> Depth {
        Depth(self.0 + 1)
    }
}

/// Where a walk of a term stands: which variables of the part it reads
/// name a binder outside the term walked, and which. A part under
/// binders of the term sees those first; the solution of an unknown is
/// read under the binders its mention stands under, less those opened
/// since the unknown was made. Each step composes two shifts, each a
/// cut-off and an offset, into one (`outside`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Inside {
    /// The variables below this name a binder inside the term walked.
    bound: u32,
    /// What a variable at or above `bound` names outside the term, past
    /// `bound`.
    offset: u32,
}

impl Inside {
    /// The term walked itself.
    pub const ROOT: Self = Self {
        bound: 0,
        offset: 0,
    };

    /// A part under `binders` binders of its own.
    #[must_use]
    pub fn under(self, binders: u32) -> Self {
        Self {
            bound: self.bound + binders,
            offset: self.offset,
        }
    }

    /// The solution of an unknown mentioned here, `under` binders
    /// opened since the unknown was made (`Form::Unknown`).
    #[must_use]
    pub fn solution(self, under: u32) -> Self {
        match self.bound.checked_sub(under) {
            Some(bound) => Self {
                bound,
                offset: self.offset,
            },
            None => Self {
                bound: 0,
                offset: self.offset + under - self.bound,
            },
        }
    }

    /// The variable outside the term walked that a variable of the part
    /// names; none for one a binder of the term binds.
    #[must_use]
    pub fn outside(self, variable: Index) -> Option<Index> {
        variable
            .0
            .checked_sub(self.bound)
            .map(|past| Index(past + self.offset))
    }

    /// Whether a part that sees `range` (`Read::free_range`) names any
    /// binder outside the term walked.
    #[must_use]
    pub fn reaches_outside(self, range: Depth) -> bool {
        range.0 > self.bound
    }
}

/// The binders a reader of a term opened, each with what the reader keeps
/// of it, under the binders around the term. A reader that reads the
/// solution of an unknown hides the binders opened since the unknown was
/// made, and shows them again after (`hide`, `show`).
pub struct Opened<T> {
    opened: Vec<T>,
    outside: Depth,
    hidden: Vec<(Vec<T>, u32)>,
}

/// What a variable names to a reader (`Opened::named`).
pub enum Named<'a, T> {
    /// A binder the reader opened, with what it keeps of it.
    Opened(&'a T),
    /// A binder around the term.
    Outside(BinderLevel),
    /// No binder: the term does not stand where the reader reads it.
    Unbound,
}

impl<T> Opened<T> {
    /// A reader of a term that stands at `outside`, which opened nothing
    /// yet.
    #[must_use]
    pub fn new(outside: Depth) -> Self {
        Self {
            opened: Vec::new(),
            outside,
            hidden: Vec::new(),
        }
    }

    /// Opens a binder, innermost.
    pub fn open(&mut self, kept: T) {
        self.opened.push(kept);
    }

    /// Closes the `count` binders opened last.
    pub fn close(&mut self, count: usize) {
        let keep = self.opened.len().saturating_sub(count);
        self.opened.truncate(keep);
    }

    /// How many binders the reader opened.
    #[must_use]
    pub fn count(&self) -> usize {
        self.opened.len()
    }

    /// The binder a variable names.
    #[must_use]
    pub fn named(&self, variable: Index) -> Named<'_, T> {
        let count = u32::try_from(self.opened.len()).expect("too many binders");
        match variable.among(count) {
            Among::Binder(position) => Named::Opened(&self.opened[position as usize]),
            Among::Outside(outside) => self
                .outside
                .binder_of(outside)
                .map_or(Named::Unbound, Named::Outside),
        }
    }

    /// Hides the binders an unknown mentioned `under` binders deep does
    /// not see: the reader then reads its solution.
    pub fn hide(&mut self, under: u32) {
        let from_opened = (under as usize).min(self.opened.len());
        let opened = self.opened.split_off(self.opened.len() - from_opened);
        let from_outside = (under - from_opened as u32).min(self.outside.0);
        self.outside.0 -= from_outside;
        self.hidden.push((opened, from_outside));
    }

    /// Shows again the binders `hide` hid last.
    pub fn show(&mut self) {
        if let Some((opened, outside)) = self.hidden.pop() {
            self.opened.extend(opened);
            self.outside.0 += outside;
        }
    }
}
