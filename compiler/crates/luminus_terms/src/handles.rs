//! The handles of a store: a term, a branch, a site, a member, an
//! import, an unknown and the number of a constructor, each a number of
//! its store or of its block.
//!
//! tidy(costless): types: the handles of a store, each read in O(1)
//! tidy(raw_constructor_number): the handles of a term, among them the number of a constructor
//! of a `type`

use crate::store::Node;
use luminus_structures::Id;

/// A term of one store: a builder or the block frozen from it. It is a
/// structure and where its sites start among the sites of its store
/// (`store.rs`): a builder writes each site in its node, so the start is
/// zero there, and so it is for a structure that has no site. Two terms
/// of one store are equal exactly when they are one structure with the
/// same names and the same sites.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Term(pub(crate) Id<Node>, pub(crate) u32);

/// A branch of a case, or its motive: the names it binds and a body
/// under them. It is no term, and stands only in a case. It holds where
/// its sites start, as a term does.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Branch(pub(crate) Id<Node>, pub(crate) u32);

/// Where the sites of the children of a node start: the start of the
/// node, and for each child, in the order `store.rs` gives the children
/// of its form, an offset from it or an absolute start. Empty for a node
/// with no site below it, whose children start at zero.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Offsets<'t> {
    pub(crate) base: u32,
    pub(crate) words: &'t [u32],
}

/// The bit of an offset that says it is an absolute start.
// tidy(constant): a mark: a start of the sites that is absolute, not relative
pub(crate) const ABSOLUTE: u32 = 1 << 31;

impl<'t> Offsets<'t> {
    pub(crate) const NONE: Self = Self {
        base: 0,
        words: &[],
    };

    /// Where the sites of the child of an ordinal start. O(1).
    pub(crate) fn of(self, ordinal: usize) -> u32 {
        match self.words.get(ordinal) {
            None => 0,
            Some(&word) if word & ABSOLUTE != 0 => word & !ABSOLUTE,
            Some(&word) => self.base + word,
        }
    }

    /// The offsets from an ordinal on, for a part of the children.
    pub(crate) fn from(self, ordinal: usize) -> Self {
        Self {
            base: self.base,
            words: self.words.get(ordinal..).unwrap_or(&[]),
        }
    }

    pub(crate) fn term(self, word: u32, ordinal: usize) -> Term {
        Term(
            Id::from_word(word).expect("a child is a term"),
            self.of(ordinal),
        )
    }

    /// The term of a word, none for the word of none.
    pub(crate) fn term_at(self, word: u32, ordinal: usize) -> Option<Term> {
        Id::from_word(word).map(|term| Term(term, self.of(ordinal)))
    }

    pub(crate) fn branch(self, word: u32, ordinal: usize) -> Option<Branch> {
        Id::from_word(word).map(|branch| Branch(branch, self.of(ordinal)))
    }
}

/// What a `Site` indexes.
#[derive(Debug)]
pub(crate) struct SiteMark;

/// The site of a mention or of a sort, a number of its block. Reading a
/// block at a site of another block makes the path of the two.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Site(pub(crate) Id<SiteMark>);

impl Site {
    /// Its place among the sites of its block, counted from zero.
    #[must_use]
    pub fn index(self) -> usize {
        self.0.index()
    }
}

/// A member of a block, by its position among the members.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Member(pub(crate) u32);

impl Member {
    #[must_use]
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// A slot of the table of imports of a block.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Import(pub(crate) u32);

impl Import {
    #[must_use]
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// What a mention names: a member of its own block, which stands at the
/// block's levels, or a member of another block.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Target {
    Own(Member),
    Imported(Import),
}

/// An unknown of a builder. A frozen block holds none.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Unknown(pub(crate) u32);

impl Unknown {
    /// Its place among the unknowns of its builder, in the order made.
    #[must_use]
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// The unknown of a frozen block: there is none.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Never {}

/// The place of a constructor among those of its `type`, counted from
/// zero in the order the `type` declares them. It has no public field
/// and no literal pattern, so no rule names a constructor by a bare
/// number: one is read from what a declaration, a `match` or a value
/// says, made by the table of the library's types read by their place
/// (`luminus_values`, `enumerations.rs`), or is the one constructor of a
/// type of one (`ONLY`). Its number is read and made only where a term,
/// a value and that table are defined (`luminus_tidy`,
/// `raw_constructor_number`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ConstructorNumber(pub(crate) u32);

impl ConstructorNumber {
    /// The one constructor of a type that has one: a record, a tuple
    /// type, an instance, a class of a quotient.
    pub const ONLY: Self = Self(0);

    /// The constructor of a number, counted from zero. Only a module
    /// marked `raw_constructor_number` calls it.
    #[must_use]
    #[inline]
    pub const fn of_raw(number: u32) -> Self {
        Self(number)
    }

    /// The number of the constructor, counted from zero. Only a module
    /// marked `raw_constructor_number` calls it.
    #[must_use]
    #[inline]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// The constructor a closed `Natural` names, its words least first:
    /// the `kept` of a shell is `.Some(n)` where a write started the
    /// constructor `n`, from 0 (`language/memory.md`, The shell). None
    /// past what a word holds.
    #[must_use]
    pub fn of_natural(words: &[u32]) -> Option<Self> {
        match words {
            [] => Some(Self(0)),
            &[word] => Some(Self(word)),
            _ => None,
        }
    }

    /// The closed `Natural` that names the constructor in the `kept` of
    /// a shell, its words least first (`of_natural`).
    #[must_use]
    pub fn natural(self) -> Vec<u32> {
        match self.0 {
            0 => Vec::new(),
            word => vec![word],
        }
    }

    /// Each constructor of a type of `count` of them, in order.
    pub fn each(count: usize) -> impl DoubleEndedIterator<Item = Self> + ExactSizeIterator {
        let count = u32::try_from(count).expect("a type has fewer constructors than a word holds");
        (0..count).map(Self)
    }

    /// The item of this constructor in a list of one for each
    /// constructor of its type, in order; none past the last.
    #[must_use]
    #[inline]
    pub fn item<T>(self, items: &[T]) -> Option<&T> {
        items.get(self.0 as usize)
    }
}

/// A constructor printed where it has no name: its number.
impl std::fmt::Display for ConstructorNumber {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(formatter)
    }
}
