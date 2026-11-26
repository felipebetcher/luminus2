//! The terms of a source, read as one (`scratchpad/kernel-on-machine/design.md`,
//! The store of terms that grows): a block's, the block in work or one
//! it imports, or those of the store of terms that grows, which the
//! block's store of values holds (`Store::written`). There is one `Form` for every
//! source, whose unknown is a cell of the engine: a block holds none, by
//! type, and a term of the store that grows mentions a hole as one.
//!
//! What a term names, its members, its imports and its sites, is read in
//! the block whose members it names: its own, and for a term of the
//! store that grows, the block in work. While the elaborator writes the
//! block in work, the store that grows numbers its imports and its sites
//! as its terms are written, so the block in work's are read there
//! (`World::work`).
//!
//! A declaration is read through the one read of a declaration
//! (`member_facts.rs`), which reads the table here
//! (`SourceTerms::table_declaration`) where it does not wait: the block in
//! work's is the world's, with the source its terms are in, and an
//! imported block's is its own. The block in work is held as a `Frozen`
//! block, which gives all it states but its declarations.
//!
//! Time: O(1) for each read.

use luminus_rules::Hole;
use luminus_structures::Filled;
use luminus_terms::{
    Acts, Block, Branch, BranchForm, Declaration, Form, GrowingTerms, Import, Known, Member,
    Read as _, Site, Tag, Term, Termination, Written,
};

use crate::World;
use crate::values::Source;

/// A frozen block, read for what it gives beside its declarations: its
/// members, sites, clocks, imports and levels. Its declarations are read
/// by `SourceTerms::table_declaration` alone, so that the block in work,
/// whose declarations may not be the block's, is read one way. The field
/// is private to this module, which is the one place a frozen block's
/// declaration is read.
#[derive(Clone, Copy)]
pub(crate) struct Frozen<'w> {
    block: &'w Block,
    /// The store that holds the block's sites and imports, where the
    /// block is the frame of the block in work the elaborator writes.
    growing: Option<&'w GrowingTerms<Hole>>,
}

/// The frozen block in work as a local store (`TheBlock`).
impl luminus_structures::LocalStore for Frozen<'_> {
    fn compare(
        &self,
        kind: std::any::TypeId,
        first: u64,
        second: u64,
        contents: &luminus_structures::Contents<'_>,
    ) -> std::cmp::Ordering {
        luminus_structures::LocalStore::compare(self.block, kind, first, second, contents)
    }
}

/// The store that grows, named by data of the core that hold its terms
/// and no source (`#[store]`): the core writes all its terms there, so the
/// name takes no bits.
#[derive(
    Clone, Copy, PartialEq, Eq, Hash, Debug, luminus_rules::Datum, luminus_rules::ContentOrder,
)]
pub struct GrownTerms;

impl luminus_structures::NamesLocalStore for GrownTerms {
    fn store<'a>(
        &self,
        contents: &luminus_structures::Contents<'a>,
    ) -> &'a dyn luminus_structures::LocalStore {
        contents.local::<Grown>()
    }
}

/// The name of the frozen block in work among a world's local stores.
pub struct TheBlock;

/// The name of the store of terms that grows among a world's local stores.
pub struct TheGrowing;

/// The block in work as a source names it (`Source::Work`): its terms in
/// the frozen block, its sites where `World::work` reads them, in the
/// store that grows where the world elaborates.
#[derive(Clone, Copy)]
pub struct InWork {
    pub(crate) elaborating: bool,
}

/// The store of terms that grows as a source names it (`Source::Written`):
/// its terms there, the sites they write where the block in work's are.
#[derive(Clone, Copy)]
pub struct Grown {
    pub(crate) elaborating: bool,
}

/// Where the block in work's sites are, by the world's role.
fn work_sites<'a>(
    elaborating: bool,
    contents: &luminus_structures::Contents<'a>,
) -> &'a dyn luminus_structures::LocalStore {
    match elaborating {
        true => contents.local::<TheGrowing>(),
        false => contents.local::<TheBlock>(),
    }
}

impl luminus_structures::LocalStore for InWork {
    fn compare(
        &self,
        kind: std::any::TypeId,
        first: u64,
        second: u64,
        contents: &luminus_structures::Contents<'_>,
    ) -> std::cmp::Ordering {
        let store = match kind == std::any::TypeId::of::<Site>() {
            true => work_sites(self.elaborating, contents),
            false => contents.local::<TheBlock>(),
        };
        store.compare(kind, first, second, contents)
    }
}

impl luminus_structures::LocalStore for Grown {
    fn compare(
        &self,
        kind: std::any::TypeId,
        first: u64,
        second: u64,
        contents: &luminus_structures::Contents<'_>,
    ) -> std::cmp::Ordering {
        let store = match kind == std::any::TypeId::of::<Site>() {
            true => work_sites(self.elaborating, contents),
            false => contents.local::<TheGrowing>(),
        };
        store.compare(kind, first, second, contents)
    }
}

impl<'w> Frozen<'w> {
    pub(crate) fn of(block: &'w Block) -> Frozen<'w> {
        Frozen {
            block,
            growing: None,
        }
    }

    pub(crate) fn members(self) -> impl Iterator<Item = Member> + use<> {
        self.block.members()
    }

    pub(crate) fn imported(self, import: Import) -> (&'w std::sync::Arc<Block>, Member) {
        match self.growing {
            Some(growing) => growing.imported(import),
            None => self.block.imported(import),
        }
    }

    pub(crate) fn path_site(self, parent: Site, inner: Site) -> Option<Site> {
        match self.growing {
            Some(growing) => growing.path_site(parent, inner),
            None => self.block.path_site(parent, inner),
        }
    }

    pub(crate) fn rules(self) -> &'w [Term] {
        self.block.rules()
    }

    pub(crate) fn levels(self) -> &'w luminus_terms::Levels {
        self.block.levels()
    }

    pub(crate) fn has_levels(self) -> bool {
        self.block.has_levels()
    }

    pub(crate) fn imports(self) -> impl Iterator<Item = &'w std::sync::Arc<Block>> {
        self.block.imports()
    }

    /// How many sites a path of the block may stand under: the sites of
    /// a frozen block. A path of the store that grows names a site made
    /// before it, so none stands under itself, and nothing bounds it.
    pub(crate) fn sites(self) -> u32 {
        match self.growing {
            Some(_) => u32::MAX,
            None => self.block.sites(),
        }
    }

    pub(crate) fn form(self, term: Term) -> Form<'w, <Block as luminus_terms::Read>::Unknown> {
        self.block.form(term)
    }

    pub(crate) fn termination(self, member: Member) -> Option<&'w Termination> {
        self.block.termination(member)
    }

    pub(crate) fn written(self, member: Member) -> Option<Written> {
        self.block.written(member)
    }

    pub fn constructors(self, former: Member) -> &'w [Member] {
        use luminus_terms::Read as _;
        self.block.constructors(former)
    }

    pub(crate) fn gives_proof(self, member: Member) -> bool {
        self.block.gives_proof(member)
    }

    pub(crate) fn known(self, member: Member) -> Option<Known> {
        self.block.known(member)
    }

    /// What the block states of a site beside its terms.
    pub(crate) fn of_site(self, site: Site) -> luminus_terms::OfSite {
        match self.growing {
            Some(growing) => growing.of_site(site),
            None => self.block.of_site(site),
        }
    }

    /// The node of the source a site of the block was written at, where
    /// the elaborator wrote it there.
    pub(crate) fn site_place(self, site: Site) -> Option<luminus_terms::SourcePlace> {
        match self.growing?.site_made(site) {
            luminus_terms::SiteMade::Written(place, _) => Some(place),
            _ => None,
        }
    }

    /// Whether `other` is the block itself.
    pub(crate) fn is(self, other: Frozen<'_>) -> bool {
        std::ptr::eq(self.block, other.block)
    }
}

/// The terms of a source, and the block whose members they name.
#[derive(Clone, Copy)]
pub struct SourceTerms<'w> {
    terms: Terms<'w>,
    members: &'w Block,
    /// The block whose members the terms name, with its sites.
    frozen: Frozen<'w>,
    /// The source of `members`: the block in work or an imported block.
    members_source: Source,
    /// The declarations of the block in work.
    work: &'w Filled<Member, (Declaration, Source)>,
}

#[derive(Clone, Copy)]
enum Terms<'w> {
    Block(&'w Block),
    Growing(&'w GrowingTerms<Hole>),
}

impl<'b> World<'b> {
    /// The block in work, with its sites and imports: those of the store
    /// that grows where the elaborator writes it.
    pub(crate) fn work(&self) -> Frozen<'_> {
        Frozen {
            block: self.block.block,
            growing: self.elaborating().then_some(&self.store.written),
        }
    }

    /// The terms of a source.
    pub fn source(&self, source: Source) -> SourceTerms<'_> {
        let (terms, frozen) = match source {
            Source::Work => (Terms::Block(self.block.block), self.work()),
            Source::Imported(held) => {
                let block = &**self.store.held(held);
                (Terms::Block(block), Frozen::of(block))
            }
            Source::Written => (Terms::Growing(&self.store.written), self.work()),
        };
        SourceTerms {
            terms,
            members: frozen.block,
            frozen,
            members_source: source.members(),
            work: &self.declarations,
        }
    }
}

impl<'w> SourceTerms<'w> {
    pub fn form(self, term: Term) -> Form<'w, Hole> {
        match self.terms {
            Terms::Block(block) => block.form(term).with_unknown(|never| match never {}),
            Terms::Growing(growing) => growing.form(term),
        }
    }

    pub fn branch_form(self, branch: Branch) -> BranchForm<'w> {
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
    pub fn text(self, name: luminus_terms::Name) -> &'w str {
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
    pub(crate) fn members(self) -> Frozen<'w> {
        self.frozen
    }

    /// The declaration of a member of the block whose members the terms
    /// name, with the source its terms are in, as the table holds it: the
    /// block in work's is the world's, filled from a block whose terms are
    /// all written; an imported block's is the block's own. Only the one
    /// read of a declaration reads it (`member_facts.rs`).
    pub(crate) fn table_declaration(self, member: Member) -> Option<(Declaration, Source)> {
        match self.members_source {
            Source::Imported(_) => Some((self.members.declaration(member)?, self.members_source)),
            Source::Work | Source::Written => self.work.get(&member),
        }
    }

    pub fn constructors(self, former: Member) -> &'w [Member] {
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

    /// Whether a definition is stated to unfold only where its arguments
    /// are closed.
    pub(crate) fn only_when_closed(self, member: Member) -> bool {
        use luminus_terms::Read as _;
        self.members.only_when_closed(member)
    }

    pub(crate) fn known(self, member: Member) -> Option<Known> {
        self.members.known(member)
    }

    pub(crate) fn defined(self, site: Site) -> Option<&'w [luminus_terms::Atom]> {
        self.members.defined(site)
    }

    /// The member an import of these terms names: the store that grows
    /// keeps its own.
    pub(crate) fn imported(self, import: Import) -> (&'w std::sync::Arc<Block>, Member) {
        match self.terms {
            Terms::Growing(growing) => growing.imported(import),
            Terms::Block(block) => block.imported(import),
        }
    }
}
