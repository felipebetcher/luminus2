//! The terms of a source, read as one (`scratchpad/kernel-on-machine/design.md`,
//! The store of terms that grows): a block's, the block in work or one
//! it imports, or those of the store of terms that grows, which the
//! block's store of values holds (`Store::written`). There is one `Form` for every
//! source, whose unknown is a cell of the engine: a block holds none, by
//! type, and a term of the store that grows mentions a hole as one.
//!
//! What a term names, its members, its imports and its sites, is read in
//! the block whose members it names: its own, and for a term of the
//! store that grows, the block in work.
//!
//! Time: O(1) for each read.

use luminus_rules::Cell;
use luminus_terms::{
    Acts, Block, Branch, BranchForm, Declaration, Form, GrowingTerms, Import, Known, Member,
    Read as _, Site, Tag, Term, Termination, Written,
};

use crate::World;
use crate::values::Source;

/// The terms of a source, and the block whose members they name.
#[derive(Clone, Copy)]
pub(crate) struct SourceTerms<'w> {
    terms: Terms<'w>,
    members: &'w Block,
}

#[derive(Clone, Copy)]
enum Terms<'w> {
    Block(&'w Block),
    Growing(&'w GrowingTerms<Cell>),
}

impl<'b> World<'b> {
    /// The terms of a source.
    pub(crate) fn source(&self, source: Source) -> SourceTerms<'_> {
        let (terms, members) = match source {
            Source::Work => (Terms::Block(self.block), self.block),
            Source::Imported(held) => {
                let block = &**self.store.held(held);
                (Terms::Block(block), block)
            }
            Source::Written => (Terms::Growing(&self.store.written), self.block),
        };
        SourceTerms { terms, members }
    }
}

impl<'w> SourceTerms<'w> {
    pub(crate) fn form(self, term: Term) -> Form<'w, Cell> {
        match self.terms {
            Terms::Block(block) => block.form(term).with_unknown(|never| match never {}),
            Terms::Growing(growing) => growing.form(term),
        }
    }

    pub(crate) fn branch_form(self, branch: Branch) -> BranchForm<'w> {
        match self.terms {
            Terms::Block(block) => block.branch_form(branch),
            Terms::Growing(growing) => growing.branch_form(branch),
        }
    }

    pub(crate) fn free_range(self, term: Term) -> u32 {
        match self.terms {
            Terms::Block(block) => block.free_range(term),
            Terms::Growing(growing) => growing.free_range(term),
        }
    }

    /// The text of a name a binder of the source holds.
    pub(crate) fn text(self, name: luminus_terms::Name) -> &'w str {
        match self.terms {
            Terms::Block(block) => block.text(name),
            Terms::Growing(growing) => growing.text(name),
        }
    }

    pub(crate) fn tag(self, term: Term) -> Tag {
        match self.terms {
            Terms::Block(block) => block.tag(term),
            Terms::Growing(growing) => growing.tag(term),
        }
    }

    /// The block whose members the terms name.
    pub(crate) fn members(self) -> &'w Block {
        self.members
    }

    pub(crate) fn declaration(self, member: Member) -> Option<Declaration> {
        self.members.declaration(member)
    }

    pub(crate) fn constructors(self, former: Member) -> &'w [Member] {
        self.members.constructors(former)
    }

    pub(crate) fn acts(self, member: Member) -> Acts {
        self.members.acts(member)
    }

    pub(crate) fn termination(self, member: Member) -> Option<&'w Termination> {
        self.members.termination(member)
    }

    pub(crate) fn written(self, member: Member) -> Option<Written> {
        self.members.written(member)
    }

    pub(crate) fn gives_proof(self, member: Member) -> bool {
        self.members.gives_proof(member)
    }

    pub(crate) fn known(self, member: Member) -> Option<Known> {
        self.members.known(member)
    }

    pub(crate) fn defined(self, site: Site) -> Option<&'w [luminus_terms::Atom]> {
        self.members.defined(site)
    }

    pub(crate) fn imported(self, import: Import) -> (&'w std::sync::Arc<Block>, Member) {
        self.members.imported(import)
    }
}
