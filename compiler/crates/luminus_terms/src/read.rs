//! Where terms are read: a builder or a frozen block (`Read`), what a
//! block states of a site beside its terms, and the imports of a block
//! (`Imports`).
//!
//! tidy(costless): traits: where terms are read, each read states its cost

use crate::declaration::{Acts, Declaration, Stated, Termination, Written};
use crate::form::{BranchForm, Form};
use crate::handles::{Branch, Import, Member, Site, Term};
use crate::inferable::Inferable;
use crate::known::Known;
use luminus_structures::Name;

/// What a block states of a site beside its terms. A mention of another
/// block notes its import at its site, and so does a value a proposer
/// offers, which no term writes (`TermBuilder::mention_read_at`); a site
/// read under a mention of another block is a path.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OfSite {
    /// The site of this block it stands under and the site of the block
    /// mentioned there, for a site that is a path.
    pub path: Option<(Site, Site)>,
    /// The slot of the imports the mention at the site names; none where
    /// no mention of another block is noted there.
    pub mentioned: Option<Import>,
}

/// Where terms are read: a builder or a frozen block.
pub trait Read {
    /// What an unknown is here.
    type Unknown: Copy + Eq + Ord + std::hash::Hash + std::fmt::Debug;

    fn form(&self, term: Term) -> Form<'_, Self::Unknown>;

    fn branch_form(&self, branch: Branch) -> BranchForm<'_>;

    /// The text of a name of a binder or of a branch.
    fn text(&self, name: Name) -> &str;

    /// The binders around a term it can see: up to the binder its
    /// outermost free variable names, and none for a closed term. O(1).
    fn free_range(&self, term: Term) -> crate::Depth;

    /// Whether a term names no binder around it. O(1).
    fn is_closed(&self, term: Term) -> bool {
        self.free_range(term) == crate::Depth::OUTERMOST
    }

    /// The form of a term without its parts: a read that tells no two
    /// terms of one form apart. O(1).
    fn tag(&self, term: Term) -> crate::store::Tag;

    /// The value an unknown was given, a term under the binders it was
    /// made under; none while it is open. A frozen block holds none.
    fn solution(&self, unknown: Self::Unknown) -> Option<Term>;

    /// The class of a term, read by its form (`inferable.rs`): the term
    /// as one whose type the rules find, or given back where they only
    /// check it. O(the statements of the sequences down its results).
    ///
    /// # Errors
    ///
    /// The term, where it only checks.
    fn inferable(&self, term: Term) -> Result<Inferable, Term> {
        crate::inferable::inferable(self, term)
    }

    /// What a member is, once it is declared.
    fn declaration(&self, member: Member) -> Option<Declaration>;

    /// The constructors of a former, in their order.
    fn constructors(&self, former: Member) -> &[Member];

    /// The height of a definition: one more than the greatest height of the
    /// definitions of other blocks its body mentions. Conversion unfolds
    /// the higher of two definitions first.
    fn height(&self, member: Member) -> u32;

    /// What the block states of a member beside its terms. A builder
    /// answers what was stated so far.
    fn stated(&self, member: Member) -> Option<&Stated>;

    /// Whether a definition is stated to be an action; none where
    /// whoever writes the block has not decided it yet. A frozen block
    /// states it of every definition.
    fn acts(&self, member: Member) -> Option<Acts> {
        Some(self.stated(member).map_or(Acts::No, |stated| stated.acts))
    }

    /// How a definition is stated to end. A builder answers none until
    /// the cycle of the definition is closed.
    fn termination(&self, member: Member) -> Option<&Termination> {
        self.stated(member)
            .and_then(|stated| stated.termination.as_ref())
    }

    /// Where a member was written.
    fn written(&self, member: Member) -> Option<Written>;

    /// Whether a member is stated to give a proof at any arguments: a
    /// definition or a declared member whose result is a proposition, or
    /// a constructor of one. Such a definition never unfolds, and two
    /// values it gives convert (`language/theory.md`, Conversion and
    /// equality).
    fn gives_proof(&self, member: Member) -> bool {
        self.stated(member).is_some_and(|stated| stated.gives_proof)
    }

    /// The `n` of `budget(n)` a member is stated to be checked within:
    /// 1 where none is stated.
    fn budget(&self, member: Member) -> u64 {
        self.stated(member)
            .and_then(|stated| stated.budget)
            .map_or(1, std::num::NonZeroU64::get)
    }

    /// Whether a definition is stated to unfold only where its arguments
    /// are closed (`language/theory.md`, Conversion and equality).
    fn only_when_closed(&self, member: Member) -> bool {
        self.stated(member)
            .is_some_and(|stated| stated.only_when_closed)
    }

    /// Whether a declared member is stated to give, at any arguments, a
    /// result that names no value: a call of it is never computed by the
    /// equation of its result (`luminus_rules_conversion`, `equation.rs`).
    /// False where nothing is stated, and a call is then asked.
    fn names_no_value(&self, member: Member) -> bool {
        self.stated(member)
            .is_some_and(|stated| stated.names_no_value)
    }

    /// The name of the language a member is stated to be.
    fn known(&self, member: Member) -> Option<Known> {
        self.stated(member).and_then(|stated| stated.known)
    }

    /// What the block states of a site beside its terms, whole: a reader
    /// that writes the site again takes every part at once.
    fn of_site(&self, site: Site) -> OfSite;

    /// The `max` a defined site stands at (`levels.rs`). A builder defines
    /// none.
    fn defined(&self, site: Site) -> Option<&[crate::levels::Atom]>;
}

/// A reader read through a reference reads as the reader.
impl<R: Read + ?Sized> Read for &R {
    type Unknown = R::Unknown;

    fn solution(&self, unknown: Self::Unknown) -> Option<Term> {
        (**self).solution(unknown)
    }

    fn form(&self, term: Term) -> Form<'_, Self::Unknown> {
        (**self).form(term)
    }

    fn branch_form(&self, branch: Branch) -> BranchForm<'_> {
        (**self).branch_form(branch)
    }

    fn text(&self, name: Name) -> &str {
        (**self).text(name)
    }

    fn free_range(&self, term: Term) -> crate::Depth {
        (**self).free_range(term)
    }

    fn tag(&self, term: Term) -> crate::store::Tag {
        (**self).tag(term)
    }

    fn declaration(&self, member: Member) -> Option<Declaration> {
        (**self).declaration(member)
    }

    fn constructors(&self, former: Member) -> &[Member] {
        (**self).constructors(former)
    }

    fn height(&self, member: Member) -> u32 {
        (**self).height(member)
    }

    fn stated(&self, member: Member) -> Option<&Stated> {
        (**self).stated(member)
    }

    fn acts(&self, member: Member) -> Option<Acts> {
        (**self).acts(member)
    }

    fn termination(&self, member: Member) -> Option<&Termination> {
        (**self).termination(member)
    }

    fn written(&self, member: Member) -> Option<Written> {
        (**self).written(member)
    }

    fn gives_proof(&self, member: Member) -> bool {
        (**self).gives_proof(member)
    }

    fn budget(&self, member: Member) -> u64 {
        (**self).budget(member)
    }

    fn only_when_closed(&self, member: Member) -> bool {
        (**self).only_when_closed(member)
    }

    fn names_no_value(&self, member: Member) -> bool {
        (**self).names_no_value(member)
    }

    fn known(&self, member: Member) -> Option<Known> {
        (**self).known(member)
    }

    fn of_site(&self, site: Site) -> OfSite {
        (**self).of_site(site)
    }

    fn defined(&self, site: Site) -> Option<&[crate::levels::Atom]> {
        (**self).defined(site)
    }
}

/// Where the slots of a block's imports are read for as long as the
/// blocks it imports are held (`'s`): a block shared that long, or a
/// builder, whose one table holds each block so. O(1) a slot.
pub trait Imports<'s> {
    /// The block and the member a slot of the imports names.
    fn imported(&self, import: crate::Import) -> (&'s std::sync::Arc<crate::Block>, Member);
}
