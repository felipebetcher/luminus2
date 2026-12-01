//! A frozen block: the members of one block of the program and their terms,
//! final and shared.
//!
//! A block holds no number of the run. It names a member of another block
//! by a slot of its own table of imports, which holds that block; a name by
//! its own table of names; a site by its own count. So a block and all it
//! mentions are read from any thread with no lock, and nothing in it has to
//! change for it to be written to disk or read in another run.
//!
//! Freezing copies what the declarations reach, children before parents,
//! and numbers terms, imports, names and sites by first appearance, so two
//! builders that wrote the same block freeze to the same words. A mention
//! of an unknown is copied as the solution of the unknown, raised by the
//! binders opened between the two: a term whose free variables are raised
//! is another copy, kept by how far and from which variable on, and a term
//! that sees none of them is copied once.
//!
//! An unknown solved to a function and applied, a function that runs
//! nowhere, is written computed: the body of the function, its binders
//! given the arguments (`Freezer::redex`). A solution is a term under the
//! unknown's own binders, so an unknown that stands for a function of
//! binders it cannot see (a part of a loop's head, a function of the
//! written variables and the opened binder) is solved to a function, and
//! the term written before the solution was known holds it applied. As
//! Lean's `instantiateMVars` beta-reduces an assigned metavariable at the
//! head of an application (`instantiateMVars`, `betaRev`) and Agda applies
//! a meta's solution by substitution (`instantiateFull`), no frozen term
//! holds a function a solution was written as: the rules would judge it
//! as a function the program wrote, and what it captures as a capture.
//! The value is the same, and a function that runs nowhere counts no use
//! of its arguments, so no rule reads another answer. A function the
//! program wrote and applied is written as it is. The arguments are a
//! link of the shift as a raise is (`Step::Substitute`), so a body is
//! copied once for each substitution it is read under.
//!
//! The copy is then shared: each structure once, with the sites beside it
//! (`share.rs`). It is O(terms reached, once for each way one is raised or
//! substituted) in time, and in space the block plus one word for each
//! term of the builder.

use std::fmt;
use std::sync::Arc;

use luminus_structures::{Id, Name};

use crate::builder::TermBuilder;

use crate::form::{Declaration, Import, Kind, Member, Site, Target, Term, Termination, Unknown};
use crate::levels::Levels;
use crate::store::{Entry, Node, StatementKind, Store, Tag, WAITS, pack_kind};
use luminus_structures::Map;

pub struct Block {
    pub(crate) store: Store,
    pub(crate) levels: Levels,
    /// The site of each path, by the site it stands under and the site
    /// read there.
    pub(crate) path_sites: Map<(u32, u32), u32>,
    /// How many sites the terms write. The sites past them are paths the
    /// levels name (`name_path`), which go with the levels: no part of
    /// the words of the block (`written_paths`).
    pub(crate) written: u32,
}

impl Drop for Block {
    /// A block holds the blocks it imports, so a chain of blocks that
    /// were each dropped by the one before would nest once for each
    /// link. The blocks this one was the last to hold are taken apart
    /// in a loop. O(1) for a block that others still hold.
    fn drop(&mut self) {
        let held = |store: &mut Store| -> Vec<Arc<Block>> {
            let imports = std::mem::take(&mut store.imports);
            imports.into_iter().map(|(block, _)| block).collect()
        };
        let mut last = held(&mut self.store);
        while let Some(block) = last.pop() {
            if let Some(mut block) = Arc::into_inner(block) {
                last.extend(held(&mut block.store));
            }
        }
    }
}

impl Block {
    /// The members, in the order they were reserved.
    pub fn members(&self) -> impl Iterator<Item = Member> + use<> {
        (0..self.store.members.len() as u32).map(Member)
    }

    /// The block and the member a slot of the table of imports names.
    #[must_use]
    pub fn imported(&self, import: Import) -> (&Arc<Block>, Member) {
        let (block, member) = &self.store.imports[import.index()];
        (block, *member)
    }

    /// The site that is the path of `inner` under `parent`, where the
    /// block names it. O(1) expected.
    #[must_use]
    pub fn path_site(&self, parent: Site, inner: Site) -> Option<Site> {
        let word = *self.path_sites.get(&(parent.0.word(), inner.0.word()))?;
        Id::from_word(word).map(Site)
    }

    /// The site that is the path of `inner` under `parent`, made where the
    /// block has none. Only whoever proposes the block names a path, before
    /// the block is shared.
    pub fn name_path(&mut self, parent: Site, inner: Site) -> Site {
        if let Some(site) = self.path_site(parent, inner) {
            return site;
        }
        self.store.sites += 1;
        let word = self.store.sites;
        let key = (parent.0.word(), inner.0.word());
        // A new site is past every other, so the paths stay in order.
        self.store.paths.push((word, key.0, key.1));
        self.path_sites.insert(key, word);
        Site(Id::from_word(word).expect("a site is counted from one"))
    }

    /// The rules of computation the check of the block reads, each as
    /// the mention of its lemma, in the order they were stated. The
    /// rules read no other rule.
    #[must_use]
    pub fn rules(&self) -> &[Term] {
        &self.store.rules
    }

    /// What the block states of its levels.
    #[must_use]
    pub fn levels(&self) -> &Levels {
        &self.levels
    }

    /// States the levels of the block: what the check that wrote it
    /// kept, with the ranks a proposer found, which the admission then
    /// checks, before the block is shared (`luminus_rules`,
    /// `admitted.rs`).
    pub fn set_levels(&mut self, levels: Levels) {
        self.levels = levels;
    }

    /// Takes back what the block states of its levels, and the paths
    /// named for it: the rules do before its walk, which states them
    /// again. O(the paths named for the levels).
    pub fn forget_levels(&mut self) {
        self.levels = Levels::default();
        let written = self.written;
        self.store.sites = written;
        let paths = self.written_paths().len();
        self.store.paths.truncate(paths);
        self.path_sites.retain(|_, site| *site <= written);
    }

    /// The paths the terms write, before those the levels name, which
    /// are past every site of the terms. O(log of the paths).
    pub(crate) fn written_paths(&self) -> &[(u32, u32, u32)] {
        let written = self.written;
        let paths = &self.store.paths;
        &paths[..paths.partition_point(|&(site, _, _)| site <= written)]
    }

    /// Whether a mention of a member of the block has a level to read: a
    /// term of a member writes a sort that is no constant, or a mention
    /// that has one (`Levels::has_levels`). A mention of a block with none
    /// writes no site. Read once the block states its levels.
    #[must_use]
    pub fn has_levels(&self) -> bool {
        self.levels.has_levels()
    }

    /// The blocks this one mentions, once for each member mentioned.
    pub fn imports(&self) -> impl Iterator<Item = &Arc<Block>> {
        self.store.imports.iter().map(|(block, _)| block)
    }

    /// How many sites the mentions and the sorts of the block write.
    #[must_use]
    pub fn sites(&self) -> u32 {
        self.store.sites
    }

    #[must_use]
    pub fn name(&self, name: Name) -> &str {
        self.store.names.text(name)
    }

    /// How many structures the block holds: a term and every term that
    /// differs from it only by its sites are one.
    #[must_use]
    pub fn structures(&self) -> usize {
        self.store.nodes.len()
    }
}

/// What a block is written of, whole and owned: two blocks of one shape
/// are the same words, numbered by first appearance as freezing numbers
/// them, and import the same members of the same blocks. A block it
/// imports is named by its address, which the block holds alive. Its
/// levels are not in it: the rules derive them from the words.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Shape {
    words: Vec<u32>,
    names: (String, Vec<u32>),
    imports: Vec<(usize, Member)>,
    members: Vec<Option<Entry>>,
}

impl Block {
    /// The shape of the block. O(its words).
    #[must_use]
    pub fn shape(&self) -> Shape {
        let store = &self.store;
        let mut words = Vec::new();
        let mut table = |values: &[u32]| {
            words.push(values.len() as u32);
            words.extend_from_slice(values);
        };
        let nodes: Vec<u32> = (0..store.nodes.len())
            .flat_map(|index| {
                let node = store.nodes[Id::from_index(index)];
                [node.head, node.payload]
            })
            .collect();
        table(&nodes);
        table(&store.extra);
        table(&[self.written]);
        let paths: Vec<u32> = self
            .written_paths()
            .iter()
            .flat_map(|&(site, parent, inner)| [site, parent, inner])
            .collect();
        table(&paths);
        table(&store.mentioned);
        let rules: Vec<u32> = store
            .rules
            .iter()
            .flat_map(|rule| [rule.0.word(), rule.1])
            .collect();
        table(&rules);
        table(&store.site_words);
        table(&store.offsets);
        table(&store.offset_starts);
        let (text, ends) = store.names.written();
        Shape {
            words,
            names: (text.to_owned(), ends.to_vec()),
            imports: store
                .imports
                .iter()
                .map(|(block, member)| (Arc::as_ptr(block) as usize, *member))
                .collect(),
            members: store.members.clone(),
        }
    }
}

impl Block {
    /// Each structure of the block, its tag and its words: an aid of the
    /// experiment of a second check, which reads where two blocks differ.
    #[must_use]
    pub fn structures_written(&self) -> Vec<String> {
        (0..self.store.nodes.len())
            .map(|index| {
                let node = self.store.nodes[Id::from_index(index)];
                let words = self.store.words(node);
                let length = crate::share::record_length(node, words);
                format!(
                    "{index}: {:?} field {} {:?}",
                    node.tag(),
                    node.field(),
                    &words[..length.min(words.len())]
                )
            })
            .collect()
    }
}

impl Shape {
    /// Where two shapes differ first, said for a reader: the experiment of
    /// a second check reads why the block it froze is not the first.
    /// O(the words).
    #[must_use]
    pub fn first_difference(&self, other: &Self) -> Option<String> {
        if self.words != other.words {
            let at = self
                .words
                .iter()
                .zip(&other.words)
                .position(|(a, b)| a != b)
                .unwrap_or(self.words.len().min(other.words.len()));
            return Some(format!(
                "words at {at} of {} and {}",
                self.words.len(),
                other.words.len()
            ));
        }
        if self.names != other.names {
            return Some("names".to_owned());
        }
        if self.imports != other.imports {
            return Some(format!(
                "imports: {} and {}",
                self.imports.len(),
                other.imports.len()
            ));
        }
        for (at, (one, two)) in self.members.iter().zip(&other.members).enumerate() {
            let (Some(one), Some(two)) = (one, two) else {
                continue;
            };
            if one.written != two.written {
                return Some(format!(
                    "member {at} written {:?} and {:?}",
                    one.written, two.written
                ));
            }
            if one.stated != two.stated {
                return Some(format!(
                    "member {at} stated {:?} and {:?}",
                    one.stated, two.stated
                ));
            }
            if one.declaration != two.declaration {
                return Some(format!(
                    "member {at} declared {:?} and {:?}",
                    one.declaration, two.declaration
                ));
            }
            if one != two {
                return Some(format!("member {at}"));
            }
        }
        (self.members.len() != other.members.len()).then(|| "members".to_owned())
    }
}

impl fmt::Debug for Block {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Block")
            .field("members", &self.store.members.len())
            .field("terms", &self.store.nodes.len())
            .finish()
    }
}

/// Why a builder does not freeze.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FreezeError {
    /// A member was reserved and never declared.
    Undeclared(Member),
    /// A member was declared ahead and never defined.
    Undefined(Member),
    /// A declaration reaches an unknown that has no solution.
    Unsolved(Unknown),
    /// A term of a declaration mentions a binder outside it.
    Open(Member),
    /// The block holds more members or imports, or a term stands under
    /// more binders, than a block holds (`store.rs`, `FIELD_LIMIT`).
    TooLarge,
    /// Members set apart in a block of their own mention a member of the
    /// builder that is not among them.
    Reaches(Member),
}

impl From<crate::store::TooLarge> for FreezeError {
    fn from(_: crate::store::TooLarge) -> Self {
        Self::TooLarge
    }
}

/// A block frozen, and the site of the block each site of the builder is.
type Frozen = (Block, Vec<Option<Site>>);

impl TermBuilder<'_> {
    /// The block of what was declared.
    ///
    /// # Errors
    ///
    /// When a member is not declared or not defined, or a declaration
    /// reaches an unknown with no solution or is not closed.
    pub fn freeze(self) -> Result<Block, FreezeError> {
        self.freeze_with_sites().map(|(block, _)| block)
    }

    /// The block of what was declared and, for each site of the builder by
    /// its index, the site of the block that copies it.
    ///
    /// # Errors
    ///
    /// As `freeze`.
    pub fn freeze_with_sites(self) -> Result<(Block, Vec<Option<Site>>), FreezeError> {
        let placed: Vec<Placed> = (0..self.store.members.len() as u32)
            .map(|index| Placed::Own(Member(index)))
            .collect();
        self.freeze_placed(&placed, Whole::Block)
    }

    /// The block of what was declared, with each group of members that
    /// mentions no other member of the builder set apart first, in the
    /// order given, in a block of its own that `apart`, given the group,
    /// gives back shared:
    /// a later group, and the block, mention it as an import. A group that
    /// mentions another member of the builder stays in the block. The
    /// answer is the block, for each site of the builder the site of the
    /// block that copies it, and for each member of the builder the member
    /// of the block it is, none for one set apart.
    ///
    /// A block states no clock of the builder: the positions its members
    /// were written at are numbered from one in their order, so two
    /// builders that write the same members alike set apart the same words.
    ///
    /// The levels of a group set apart are those of the block in work, one
    /// instance of them: the site of each site of the builder that the
    /// group wrote is, in the block, the path of that site under the
    /// mention of the group's block (`reach_apart`).
    ///
    /// # Errors
    ///
    /// As `freeze`.
    pub fn freeze_apart(
        self,
        groups: &[Vec<Member>],
        mut apart: impl FnMut(&[Member], Block, Vec<Option<Site>>) -> Arc<Block>,
    ) -> Result<Apart, FreezeError> {
        let count = self.store.members.len();
        let mut set_apart: Vec<Option<(Arc<Block>, Member)>> = vec![None; count];
        let mut blocks_apart: Vec<(Arc<Block>, Vec<Option<Site>>)> = Vec::new();
        for group in groups {
            let mut placed: Vec<Placed> = set_apart
                .iter()
                .map(|apart| match apart {
                    Some((block, member)) => Placed::Apart(Arc::clone(block), *member),
                    None => Placed::Outside,
                })
                .collect();
            for (index, member) in group.iter().enumerate() {
                placed[member.index()] = Placed::Own(Member(index as u32));
            }
            match self.freeze_placed(&placed, Whole::Group) {
                Ok((block, sites)) => {
                    let block = apart(group, block, sites.clone());
                    for (index, member) in group.iter().enumerate() {
                        set_apart[member.index()] =
                            Some((Arc::clone(&block), Member(index as u32)));
                    }
                    blocks_apart.push((block, sites));
                }
                Err(FreezeError::Reaches(_)) => {}
                Err(error) => return Err(error),
            }
        }
        let mut members = Vec::with_capacity(count);
        let mut kept = 0;
        let placed: Vec<Placed> = set_apart
            .into_iter()
            .map(|apart| match apart {
                Some((block, member)) => {
                    members.push(None);
                    Placed::Apart(block, member)
                }
                None => {
                    let member = Member(kept);
                    kept += 1;
                    members.push(Some(member));
                    Placed::Own(member)
                }
            })
            .collect();
        let (mut block, mut sites) = self.freeze_placed(&placed, Whole::Block)?;
        let groups: Vec<&Arc<Block>> = blocks_apart.iter().map(|(block, _)| block).collect();
        let reached = reach_apart(&mut block, &mut sites, &groups, |group| {
            Ok(blocks_apart[group].1.clone())
        })?;
        Ok(Apart {
            block,
            sites,
            members,
            reached,
        })
    }

    /// The block a group of members would be set apart in, where those of
    /// each group set apart before are of its block, as `freeze_apart`
    /// writes it, with the site of each site of the builder, and what it
    /// reaches of the groups before (`reach_apart`). A group states none of
    /// the rules the check read: a shape is one object wherever it is
    /// written, and the block that wrote it states what its check read.
    ///
    /// # Errors
    ///
    /// As `freeze`, and `Reaches` where the group mentions a member of the
    /// builder outside it and outside those set apart.
    pub fn freeze_group(
        &self,
        group: &[Member],
        before: &[(&[Member], &Arc<Block>)],
    ) -> Result<(Block, Vec<Option<Site>>, Reached), FreezeError> {
        if self.too_large {
            return Err(FreezeError::TooLarge);
        }
        // The members placed as the freeze of the first `count` groups
        // before, and those of `own`, place them.
        let placed_with = |count: usize, own: &[Member]| {
            let mut placed = vec![Placed::Outside; self.store.members.len()];
            for (members, block) in &before[..count] {
                for (index, member) in members.iter().enumerate() {
                    placed[member.index()] = Placed::Apart(Arc::clone(block), Member(index as u32));
                }
            }
            for (index, member) in own.iter().enumerate() {
                placed[member.index()] = Placed::Own(Member(index as u32));
            }
            placed
        };
        let (mut block, mut sites) =
            self.freeze_placed(&placed_with(before.len(), group), Whole::Group)?;
        let groups: Vec<&Arc<Block>> = before.iter().map(|(_, block)| *block).collect();
        // The sites of a group before, as its freeze numbered them: asked
        // only of the groups this one reaches.
        let reached = reach_apart(&mut block, &mut sites, &groups, |at| {
            let (members, _) = before[at];
            Ok(self
                .freeze_placed(&placed_with(at, members), Whole::Group)?
                .1)
        })?;
        Ok((block, sites, reached))
    }

    /// Freezes the members placed in the block, in the order of the
    /// builder, each mention of a member read through its place.
    fn freeze_placed(&self, placed: &[Placed], whole: Whole) -> Result<Frozen, FreezeError> {
        if self.too_large {
            return Err(FreezeError::TooLarge);
        }
        let mut freezer = Freezer {
            from: &self.store,
            imported: &self.imports,
            solutions: &self.solutions,
            kinds: &self.kinds,
            to: Store::new(),
            terms: vec![0; self.store.nodes.len()],
            raised: Map::default(),
            shifts: std::cell::RefCell::default(),
            imports: vec![None; self.imports.len()],
            names: Vec::new(),
            sites: vec![0; self.store.sites as usize],
            paths: self
                .store
                .paths
                .iter()
                .map(|&(site, parent, inner)| (site, (parent, inner)))
                .collect(),
            heights: Vec::new(),
            placed,
            apart_imports: Map::default(),
            apart_sites: Map::default(),
        };
        // A definition whose cycle nobody closed is closed here, alone,
        // after every position of the builder.
        let mut clock = self.clock();
        for (index, entry) in self.store.members.iter().enumerate() {
            let member = Member(index as u32);
            if !matches!(placed[index], Placed::Own(_)) {
                continue;
            }
            let entry = entry.as_ref().ok_or(FreezeError::Undeclared(member))?;
            let mut root = |term: Term| {
                let copy = freezer.copy(term.0)?;
                if freezer.to.free_range(copy) != 0 {
                    return Err(FreezeError::Open(member));
                }
                Ok(Term(copy, 0))
            };
            let (declaration, height) = match entry.declaration {
                Declaration::Declared { .. } => return Err(FreezeError::Undefined(member)),
                Declaration::Definition { type_, body } => {
                    let (type_, body) = (root(type_)?, root(body)?);
                    let height = freezer.heights[body.0.index()].saturating_add(1);
                    (Declaration::Definition { type_, body }, height)
                }
                Declaration::External {
                    type_,
                    mark,
                    variadic,
                    polarities,
                    depth,
                    on_values,
                } => (
                    Declaration::External {
                        type_: root(type_)?,
                        mark,
                        variadic,
                        polarities,
                        depth,
                        on_values,
                    },
                    0,
                ),
                Declaration::StaticCell { type_, call } => (
                    Declaration::StaticCell {
                        type_: root(type_)?,
                        call: root(call)?,
                    },
                    0,
                ),
                Declaration::Former {
                    type_,
                    parameters,
                    tag,
                } => (
                    Declaration::Former {
                        type_: root(type_)?,
                        parameters,
                        tag,
                    },
                    0,
                ),
                Declaration::Constructor {
                    type_,
                    former,
                    number,
                    name,
                } => (
                    Declaration::Constructor {
                        type_: root(type_)?,
                        former: freezer.own(former)?,
                        number,
                        name: name.and_then(|name| Id::from_word(freezer.name(name.word()))),
                    },
                    0,
                ),
            };
            let mut reached = None;
            let mut stated = entry
                .stated
                .renamed(&mut |target| match freezer.target(target) {
                    Ok(target) => target,
                    Err(error) => {
                        reached = Some(error);
                        target
                    }
                });
            if let Some(error) = reached {
                return Err(error);
            }
            if stated.termination.is_none() && matches!(declaration, Declaration::Definition { .. })
            {
                clock += 1;
                stated.termination = Some(Termination {
                    closed: clock,
                    order: Box::default(),
                    holds: Box::default(),
                });
            }
            let constructors = entry
                .constructors
                .iter()
                .map(|&constructor| freezer.own(constructor))
                .collect::<Result<_, _>>()?;
            freezer.to.members.push(Some(Entry {
                declaration,
                constructors,
                height,
                written: entry.written,
                stated,
            }));
        }
        clock_in_order(&mut freezer.to);
        // A rule the check of the block reads is a mention of its lemma,
        // which no member reaches. A group set apart states none.
        if let Whole::Block = whole {
            for rule in &self.rules {
                let copy = freezer.copy(rule.0)?;
                freezer.to.rules.push(Term(copy, 0));
            }
        }
        freezer.to.paths.sort_unstable();
        let path_sites = freezer
            .to
            .paths
            .iter()
            .map(|&(site, parent, inner)| ((parent, inner), site))
            .collect();
        let sites = freezer
            .sites
            .iter()
            .map(|&word| Id::from_word(word).map(Site))
            .collect();
        let store = crate::share::share(freezer.to);
        let block = Block {
            written: store.sites,
            store,
            levels: Levels::default(),
            path_sites,
        };
        Ok((block, sites))
    }
}

/// Numbers the positions of the clock a block states from one, in their
/// order, one apart: the positions of the members set apart, or outside
/// it, leave no gap, so the block states its own clock and none of the
/// builder's. O(the members, and the sort of their positions).
fn clock_in_order(store: &mut Store) {
    let mut positions: Vec<u32> = Vec::new();
    for entry in store.members.iter().flatten() {
        positions.extend([entry.written.declared, entry.written.defined]);
        if let Some(termination) = &entry.stated.termination {
            positions.push(termination.closed);
        }
    }
    positions.sort_unstable();
    positions.dedup();
    let renumbered = |at: &mut u32| {
        if let Ok(position) = positions.binary_search(at) {
            *at = position as u32 + 1;
        }
    };
    for entry in store.members.iter_mut().flatten() {
        renumbered(&mut entry.written.declared);
        renumbered(&mut entry.written.defined);
        if let Some(termination) = &mut entry.stated.termination {
            renumbered(&mut termination.closed);
        }
    }
}

/// A term to copy with its free variables raised by a shift, as one
/// piece of work of the freezer. A term that sees no variable the shift
/// raises is the plain copy, with no shift.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Piece {
    node: Id<Node>,
    shift: Shift,
}

/// How the free variables of a piece are raised: a chain of links, each
/// raising the variables from its cutoff on, applied from the first. The
/// solution of an unknown is raised by the binders between its scope
/// and its mention, from zero, and then by the shift of the piece the
/// mention stands in, whose cutoff counts the binders entered inside
/// that piece: a variable the solution names below that cutoff is bound
/// inside what is raised, and is not raised by it. Two links merge where
/// the second's cutoff is within the first's raise, so a chain is longer
/// than one link only where a solution names a binder inside a raised
/// term. Shifts are numbered in a table of the freezer; zero is none.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Shift(u32);

impl Shift {
    const NONE: Self = Self(0);
}

/// One link of a shift, and the shift applied after it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Link {
    cutoff: u32,
    step: Step,
    then: Shift,
}

/// What a link does to a variable from its cutoff on.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Step {
    /// Raised by this many.
    Raise(u32),
    /// The binders of a function written computed (`Freezer::redex`):
    /// the first variables are the arguments of a list of the freezer,
    /// the last argument first, each raised by the cutoff, and the rest
    /// are lowered past them.
    Substitute(u32),
}

/// Where a variable of a piece goes: a variable of the copy, or the
/// argument a substitution gives it, raised by the binders between.
enum Place {
    Variable(u32),
    Argument(Piece),
}

/// The shifts of a freeze, each link interned. The least cutoff of each
/// shift is kept: a term free below it is not raised.
#[derive(Default)]
struct Shifts {
    links: Vec<(Link, u32)>,
    numbers: Map<Link, u32>,
    /// The arguments of each substitution, each list interned.
    arguments: Vec<Vec<Piece>>,
    argument_numbers: Map<Vec<Piece>, u32>,
}

impl Shifts {
    fn link(&mut self, link: Link) -> Shift {
        if link.step == Step::Raise(0) {
            return link.then;
        }
        if let Some(&number) = self.numbers.get(&link) {
            return Shift(number);
        }
        let least = match self.get(link.then) {
            Some((_, least)) => least.min(link.cutoff),
            None => link.cutoff,
        };
        self.links.push((link, least));
        let number = self.links.len() as u32;
        self.numbers.insert(link, number);
        Shift(number)
    }

    fn get(&self, shift: Shift) -> Option<(Link, u32)> {
        shift.0.checked_sub(1).map(|at| self.links[at as usize])
    }

    /// The least cutoff of a shift: none for no shift.
    fn least(&self, shift: Shift) -> Option<u32> {
        self.get(shift).map(|(_, least)| least)
    }

    /// The shift seen under `binders` more binders: each cutoff moves by
    /// them. O(the links).
    fn entered(&mut self, shift: Shift, binders: u32) -> Shift {
        if binders == 0 {
            return shift;
        }
        let mut links = Vec::new();
        let mut at = shift;
        while let Some((link, _)) = self.get(at) {
            links.push(link);
            at = link.then;
        }
        links.into_iter().rev().fold(Shift::NONE, |then, link| {
            self.link(Link {
                cutoff: link.cutoff + binders,
                then,
                ..link
            })
        })
    }

    /// `raise` from zero, then `shift`. O(the links merged).
    fn after(&mut self, mut raise: u32, mut shift: Shift) -> Shift {
        while let Some((link, _)) = self.get(shift)
            && link.cutoff <= raise
            && let Step::Raise(more) = link.step
        {
            raise += more;
            shift = link.then;
        }
        self.link(Link {
            cutoff: 0,
            step: Step::Raise(raise),
            then: shift,
        })
    }

    /// `shift`, then `raise` from zero. O(the links).
    fn followed(&mut self, shift: Shift, raise: u32) -> Shift {
        let mut links = Vec::new();
        let mut at = shift;
        while let Some((link, _)) = self.get(at) {
            links.push(link);
            at = link.then;
        }
        let last = self.link(Link {
            cutoff: 0,
            step: Step::Raise(raise),
            then: Shift::NONE,
        });
        links
            .into_iter()
            .rev()
            .fold(last, |then, link| self.link(Link { then, ..link }))
    }

    /// The shift that gives the first variables `arguments` and lowers
    /// the rest past them, then applies `then`. O(the arguments).
    fn substitute(&mut self, arguments: Vec<Piece>, then: Shift) -> Shift {
        let next = self.arguments.len() as u32;
        let number = *self
            .argument_numbers
            .entry(arguments.clone())
            .or_insert(next);
        if number == next {
            self.arguments.push(arguments);
        }
        self.link(Link {
            cutoff: 0,
            step: Step::Substitute(number),
            then,
        })
    }

    /// Where a variable goes. O(the links).
    fn applied(&mut self, shift: Shift, mut index: u32) -> Place {
        let mut at = shift;
        while let Some((link, _)) = self.get(at) {
            if index >= link.cutoff {
                match link.step {
                    Step::Raise(raise) => index += raise,
                    Step::Substitute(number) => {
                        let given = &self.arguments[number as usize];
                        let place = (index - link.cutoff) as usize;
                        if let Some(&argument) = given.get(place) {
                            let shift = self.followed(argument.shift, link.cutoff);
                            return Place::Argument(Piece {
                                node: argument.node,
                                shift,
                            });
                        }
                        index -= given.len() as u32;
                    }
                }
            }
            at = link.then;
        }
        Place::Variable(index)
    }
}

struct Freezer<'b> {
    from: &'b Store,
    /// The block and the member each slot of the builder's imports names.
    imported: &'b [(&'b Arc<Block>, Member)],
    solutions: &'b [Option<Term>],
    kinds: &'b [Option<Kind>],
    to: Store,
    /// For each term of the builder, the word of its plain copy, or zero.
    terms: Vec<u32>,
    /// The word of each copy that raises variables.
    raised: Map<Piece, u32>,
    shifts: std::cell::RefCell<Shifts>,
    imports: Vec<Option<Import>>,
    /// For each name of the builder, the word of its copy, or zero.
    names: Vec<u32>,
    /// For each site of the builder, the word of its copy, or zero.
    sites: Vec<u32>,
    /// The sites of the builder that are paths.
    paths: Map<u32, (u32, u32)>,
    /// For each term of the block, the greatest height of the definitions
    /// of other blocks it mentions.
    heights: Vec<u32>,
    /// Where each member of the builder is in the block written.
    placed: &'b [Placed],
    /// The slot of each member of a block set apart that the block
    /// mentions, by the member of the builder it was.
    apart_imports: Map<u32, Import>,
    /// The site the mentions of each slot of a block set apart share.
    apart_sites: Map<u32, u32>,
}

/// Where a member of a builder is in a block a freeze writes: one of its
/// own, a member of a block set apart before, or outside what is written.
#[derive(Clone)]
enum Placed {
    Own(Member),
    Apart(Arc<Block>, Member),
    Outside,
}

/// A block frozen with groups of its members set apart
/// (`TermBuilder::freeze_apart`).
pub struct Apart {
    pub block: Block,
    /// For each site of the builder, the site of the block that copies it,
    /// or the path that is it under the mention of a group set apart.
    pub sites: Vec<Option<Site>>,
    /// For each member of the builder, the member of the block it is; none
    /// for one set apart.
    pub members: Vec<Option<Member>>,
    /// What the block reaches of the groups set apart.
    pub reached: Reached,
}

/// What a freeze writes of the rules the check read.
#[derive(Clone, Copy)]
enum Whole {
    /// The block in work states every rule its check read.
    Block,
    /// A group set apart states none.
    Group,
}

/// What a block frozen from a builder reaches of the groups set apart
/// before it (`reach_apart`).
#[derive(Clone, Debug, Default)]
pub struct Reached {
    /// The site of each mention of a group's block the block writes:
    /// every mention of a member of that group here has it.
    pub apart: Vec<Site>,
    /// Two paths of mentions of one group's block, each a site of the
    /// block, with the member the second names: the block reached the
    /// group through each, and in the builder the group is one, so the
    /// two mentions are one.
    pub links: Vec<(Site, Site, Member)>,
}

/// Ties a block frozen from a builder to the levels of the groups set
/// apart before it. In the builder a group's members are members of the
/// block in work, and its levels are one instance of them, the sites of
/// the builder its terms write. In the block the group is another block,
/// read under the one site of its mentions here (`Freezer::emit`), or
/// under a mention of it inside another group the block mentions. So each
/// site of the builder a group reached wrote is named, in the block, the
/// path of the site that copies it under the first path of mentions that
/// reaches the group's block, breadth first; every other path that reaches
/// it is linked to that one (`Reached::links`), since they read one
/// instance. A site the group's freeze copies to a path stays unnamed: the
/// facts name a path by its first site.
///
/// `groups` holds the block of each group set apart before, and
/// `sites_of` gives the sites its freeze numbered, asked once of each
/// group reached. Time: the sites of the block and of each group reached,
/// and what `sites_of` costs. Space: the groups and the sites.
fn reach_apart(
    block: &mut Block,
    sites: &mut [Option<Site>],
    groups: &[&Arc<Block>],
    mut sites_of: impl FnMut(usize) -> Result<Vec<Option<Site>>, FreezeError>,
) -> Result<Reached, FreezeError> {
    // The sites of a block that are a mention of a group's block, with the
    // group and the member named.
    let direct = |of: &Block| -> Vec<(Site, usize, Member)> {
        (1..=of.sites())
            .filter_map(|word| {
                let site = Site(Id::from_word(word)?);
                let at = crate::Read::of_site(of, site);
                if at.path.is_some() {
                    return None;
                }
                let (mentioned, member) = of.imported(at.mentioned?);
                let group = groups
                    .iter()
                    .position(|group| Arc::ptr_eq(group, mentioned))?;
                Some((site, group, member))
            })
            .collect()
    };
    let mut reached = Reached::default();
    // The first path that reached each group, and the groups in the order
    // reached, which is the queue of the search.
    let mut first: Vec<Option<Site>> = vec![None; groups.len()];
    let mut order: Vec<(usize, Site)> = Vec::new();
    let found = |(site, group, member): (Site, usize, Member),
                 first: &mut Vec<Option<Site>>,
                 order: &mut Vec<(usize, Site)>,
                 reached: &mut Reached| match first[group] {
        None => {
            first[group] = Some(site);
            order.push((group, site));
        }
        Some(one) if one != site => reached.links.push((one, site, member)),
        Some(_) => {}
    };
    for mention in direct(block) {
        reached.apart.push(mention.0);
        found(mention, &mut first, &mut order, &mut reached);
    }
    let mut next = 0;
    while let Some(&(group, at)) = order.get(next) {
        next += 1;
        for (inner, to, member) in direct(groups[group]) {
            let path = block.name_path(at, inner);
            found((path, to, member), &mut first, &mut order, &mut reached);
        }
    }
    for (group, at) in order {
        let of = groups[group];
        for (word, copy) in sites_of(group)?.into_iter().enumerate() {
            let Some(copy) = copy else {
                continue;
            };
            if crate::Read::of_site(&**of, copy).path.is_some() || sites[word].is_some() {
                continue;
            }
            sites[word] = Some(block.name_path(at, copy));
        }
    }
    Ok(reached)
}

impl Freezer<'_> {
    /// A child of a piece under `binders` more binders.
    fn under(&self, piece: Piece, node: Id<Node>, binders: u32) -> Piece {
        let shift = self.shifts.borrow_mut().entered(piece.shift, binders);
        self.plain(node, shift)
    }

    fn plain(&self, node: Id<Node>, shift: Shift) -> Piece {
        let least = self.shifts.borrow().least(shift);
        match least {
            Some(least) if self.from.free_range(node) > least => Piece { node, shift },
            _ => Piece {
                node,
                shift: Shift::NONE,
            },
        }
    }

    fn done(&self, piece: Piece) -> Option<Id<Node>> {
        let word = if piece.shift == Shift::NONE {
            self.terms[piece.node.index()]
        } else {
            self.raised.get(&piece).copied().unwrap_or(0)
        };
        Id::from_word(word)
    }

    fn keep(&mut self, piece: Piece, to: Id<Node>) {
        if piece.shift == Shift::NONE {
            self.terms[piece.node.index()] = to.word();
        } else {
            self.raised.insert(piece, to.word());
        }
    }

    /// Copies a term, or a branch, and all it reaches; the stack stands for
    /// the recursion, so a deep term costs no depth.
    fn copy(&mut self, root: Id<Node>) -> Result<Id<Node>, FreezeError> {
        let root = self.plain(root, Shift::NONE);
        let mut stack = vec![(root, false)];
        while let Some((piece, children_copied)) = stack.pop() {
            if self.done(piece).is_some() {
                continue;
            }
            if children_copied {
                self.emit(piece)?;
            } else {
                stack.push((piece, true));
                let first = stack.len();
                self.children(piece, |child| stack.push((child, false)))?;
                stack[first..].reverse();
            }
        }
        Ok(self.done(root).expect("the root was copied"))
    }

    /// What stands for an unknown mentioned under `under` binders: its
    /// solution, raised by them, then by what raises the mention.
    fn solution(&self, piece: Piece, node: Node) -> Result<Piece, FreezeError> {
        let unknown = Unknown(node.payload);
        let solution = self.solutions[unknown.index()].ok_or(FreezeError::Unsolved(unknown))?;
        let under = node.field() - self.from.unknowns[unknown.index()];
        let shift = self.shifts.borrow_mut().after(under, piece.shift);
        Ok(self.plain(solution.0, shift))
    }

    /// Where a variable of a piece goes, its argument as a piece.
    fn place(&self, piece: Piece, index: u32) -> Place {
        let place = self.shifts.borrow_mut().applied(piece.shift, index);
        match place {
            Place::Argument(argument) => Place::Argument(self.plain(argument.node, argument.shift)),
            variable @ Place::Variable(_) => variable,
        }
    }

    /// An application whose function is an unknown solved, through its
    /// solutions, to a function that runs nowhere, of at most as many
    /// binders as it is given arguments: the body of that function under
    /// the arguments, and how many it takes. The solution may be the
    /// function bound with its type (`TermBuilder::bound_with_type`), a sequence
    /// of the one statement whose result is its name. None for any other
    /// term, and for a function the program wrote.
    /// O(the solutions on the way and the arguments taken).
    fn redex(&self, piece: Piece) -> Result<Option<(Piece, u32)>, FreezeError> {
        let node = self.from.nodes[piece.node];
        if node.tag() != Tag::Application {
            return Ok(None);
        }
        let extra = self.from.words(node);
        let Some(function) = Id::from_word(extra[0]) else {
            return Ok(None);
        };
        let mut head = self.under(piece, function, 0);
        let mut solved = false;
        loop {
            let at = self.from.nodes[head.node];
            let words = self.from.words(at);
            match at.tag() {
                Tag::Unknown => {
                    head = self.solution(head, at)?;
                    solved = true;
                }
                Tag::Sequence
                    if solved
                        && words[2] == 1
                        && crate::store::statement_kind(words[4]) == StatementKind::Bind
                        && Id::<Node>::from_word(words[1]).is_some_and(|result| {
                            let result = self.from.nodes[result];
                            result.tag() == Tag::Variable && result.payload == 0
                        }) =>
                {
                    let Some(value) = Id::from_word(words[8]) else {
                        return Ok(None);
                    };
                    head = self.under(head, value, 0);
                }
                Tag::Function if solved => {
                    let count = crate::store::head_count(words[0]);
                    let kind = match crate::store::head_kind(words[0]) {
                        WAITS => {
                            let unknown = Unknown(words[2 + 3 * count as usize]);
                            let found = self.kinds.get(unknown.index()).copied().flatten();
                            found.ok_or(FreezeError::Unsolved(unknown))?
                        }
                        packed => crate::store::unpack_kind(packed),
                    };
                    if kind != Kind::Erased || count == 0 || count > extra[1] {
                        return Ok(None);
                    }
                    let Some(body) = Id::from_word(words[1]) else {
                        return Ok(None);
                    };
                    let mut arguments = Vec::with_capacity(count as usize);
                    for &argument in &extra[2..2 + count as usize] {
                        let Some(argument) = Id::from_word(argument) else {
                            return Ok(None);
                        };
                        arguments.push(self.under(piece, argument, 0));
                    }
                    // The innermost binder is the variable of index zero.
                    arguments.reverse();
                    let shift = self.shifts.borrow_mut().substitute(arguments, head.shift);
                    return Ok(Some((self.plain(body, shift), count)));
                }
                _ => return Ok(None),
            }
        }
    }

    /// The children of a term, each with how it is raised.
    fn children(&self, piece: Piece, mut child: impl FnMut(Piece)) -> Result<(), FreezeError> {
        let node = self.from.nodes[piece.node];
        let extra = self.from.words(node);
        if let Some((body, taken)) = self.redex(piece)? {
            child(body);
            for &argument in &extra[2 + taken as usize..2 + extra[1] as usize] {
                if let Some(id) = Id::from_word(argument) {
                    child(self.under(piece, id, 0));
                }
            }
            return Ok(());
        }
        if node.tag() == Tag::Variable
            && let Place::Argument(argument) = self.place(piece, node.payload)
        {
            child(argument);
            return Ok(());
        }
        let mut word = |word: u32, binders: u32| {
            if let Some(id) = Id::from_word(word) {
                child(self.under(piece, id, binders));
            }
        };
        match node.tag() {
            Tag::Unknown => child(self.solution(piece, node)?),
            Tag::Application => {
                word(extra[0], 0);
                for &argument in &extra[2..2 + extra[1] as usize] {
                    word(argument, 0);
                }
            }
            Tag::FunctionType | Tag::Function | Tag::TupleType => {
                let count = crate::store::head_count(extra[0]);
                for (position, binder) in extra[2..2 + 3 * count as usize].chunks(3).enumerate() {
                    word(binder[0], position as u32);
                    word(
                        crate::store::default_word(binder[2]).saturating_sub(1),
                        position as u32,
                    );
                }
                word(extra[1], count);
            }
            Tag::Branch => {
                let (names, hypotheses) = (extra[0], extra[1]);
                let types = 3 + names as usize;
                for (position, &type_) in
                    extra[types..types + hypotheses as usize].iter().enumerate()
                {
                    word(type_, names - hypotheses + position as u32);
                }
                word(extra[2], names);
            }
            Tag::Match => {
                for &part in &extra[..4] {
                    word(part, 0);
                }
                for pair in extra[5..5 + 2 * extra[4] as usize].chunks(2) {
                    word(pair[1], 0);
                }
            }
            Tag::Sequence => {
                let (mut at, mut before) = (4, 0);
                for _ in 0..extra[2] {
                    let names = crate::store::head_count(extra[at]);
                    match crate::store::statement_kind(extra[at]) {
                        StatementKind::Bind => {
                            word(extra[at + 1], before);
                            word(extra[at + 4], before);
                            (at, before) = (at + 5, before + 1);
                        }
                        StatementKind::Open => {
                            word(extra[at + 1], before);
                            (at, before) = (at + 2 + names as usize, before + names);
                        }
                        StatementKind::Join => {
                            word(extra[at + 1], before);
                            word(extra[at + 4], before + 1);
                            let bound = crate::store::join_names(extra, at);
                            (at, before) = (at + 5 + names as usize, before + bound);
                        }
                        StatementKind::Take => {
                            word(extra[at + 1], before);
                            word(extra[at + 3], before);
                            word(extra[at + 5], before);
                            let hypotheses = extra[at + 4];
                            let others = 2 * extra[at + 6] as usize;
                            for pair in extra[at + 7..at + 7 + others].chunks(2) {
                                word(pair[1], before);
                            }
                            let types = at + 7 + others + names as usize;
                            for (position, &type_) in
                                extra[types..types + hypotheses as usize].iter().enumerate()
                            {
                                word(type_, before + names - hypotheses + position as u32);
                            }
                            (at, before) = (types + hypotheses as usize, before + names);
                        }
                    }
                }
                word(extra[1], extra[0]);
            }
            Tag::Tuple => {
                for &field in &extra[1..1 + extra[0] as usize] {
                    word(field, 0);
                }
            }
            Tag::Projection | Tag::Number => word(extra[0], 0),
            Tag::Offset => {
                word(extra[0], 0);
                word(extra[1], 0);
            }
            Tag::List => {
                word(extra[0], 0);
                for &item in &extra[2..2 + extra[1] as usize] {
                    word(item, 0);
                }
            }
            Tag::Primitive => {
                word(extra[0], 0);
                for &part in &extra[4..4 + extra[3] as usize] {
                    word(part, 0);
                }
            }
            Tag::Cast | Tag::Ap => {
                for &part in &extra[..4] {
                    word(part, 0);
                }
            }
            Tag::Decided => word(extra[0], 0),
            // A leaf has no child.
            Tag::Variable | Tag::Mention | Tag::Sort => {}
        }
        Ok(())
    }

    /// The word of the copy of a child under `binders` more binders, where
    /// zero stands for none.
    fn copied(&self, piece: Piece, word: u32, binders: u32) -> u32 {
        Id::from_word(word).map_or(0, |id| {
            self.done(self.under(piece, id, binders))
                .expect("children are copied before parents")
                .word()
        })
    }

    fn height(&self, word: u32) -> u32 {
        Id::<Node>::from_word(word).map_or(0, |id| self.heights[id.index()])
    }

    /// The free range of a copy seen from outside `binders` binders.
    fn range(&self, word: u32, binders: u32) -> u32 {
        Id::from_word(word).map_or(0, |id| self.to.free_range(id).saturating_sub(binders))
    }

    fn emit(&mut self, piece: Piece) -> Result<(), FreezeError> {
        let node = self.from.nodes[piece.node];
        let extra = self.from.words(node);
        let start = self.to.extra.len();
        let mut height = 0;
        let mut range;
        let written = match node.tag() {
            Tag::Variable => match self.place(piece, node.payload) {
                Place::Variable(index) => Node::new(Tag::Variable, index + 1, index)?,
                Place::Argument(argument) => {
                    let copy = self
                        .done(argument)
                        .expect("children are copied before parents");
                    self.keep(piece, copy);
                    return Ok(());
                }
            },
            Tag::Mention => {
                let mut field = node.field();
                if field & 1 == 1 {
                    let slot = (field >> 1) as usize;
                    let (block, member) = self.imported[slot];
                    height = crate::Read::height(&**block, member);
                    field = self.import(slot).0 << 1 | 1;
                    Node::new(Tag::Mention, field, self.site(node.payload))?
                } else {
                    let mut site = self.site(node.payload);
                    match self.target(Target::Own(Member(field >> 1)))? {
                        Target::Own(member) => field = member.0 << 1,
                        // A member set apart is an import from here on, and
                        // its site says so.
                        // A member set apart is an import from here on.
                        // Mentions of a member of the block share its
                        // levels, so where the block set apart has levels
                        // its mentions here share one site.
                        Target::Imported(import) => {
                            let (block, member) = &self.to.imports[import.index()];
                            height = crate::Read::height(&**block, *member);
                            let levels = block.has_levels();
                            field = import.0 << 1 | 1;
                            if site == 0 && levels {
                                site = *self.apart_sites.entry(import.0).or_insert_with(|| {
                                    self.to.sites += 1;
                                    self.to.sites
                                });
                            }
                            if site != 0 {
                                self.to.mention_at(site, import);
                            }
                        }
                    }
                    Node::new(Tag::Mention, field, site)?
                }
            }
            Tag::Sort => Node::new(Tag::Sort, node.field(), self.site(node.payload))?,
            Tag::Unknown => {
                let solution = self
                    .done(self.solution(piece, node)?)
                    .expect("children are copied before parents");
                self.keep(piece, solution);
                return Ok(());
            }
            Tag::Application => {
                let (function, taken) = match self.redex(piece)? {
                    Some((body, taken)) => {
                        let body = self.done(body).expect("children are copied before parents");
                        if taken == extra[1] {
                            self.keep(piece, body);
                            return Ok(());
                        }
                        (body.word(), taken)
                    }
                    None => (self.copied(piece, extra[0], 0), 0),
                };
                (height, range) = (self.height(function), self.range(function, 0));
                self.to.extra.extend([function, extra[1] - taken]);
                for &argument in &extra[2 + taken as usize..2 + extra[1] as usize] {
                    let argument = self.copied(piece, argument, 0);
                    height = height.max(self.height(argument));
                    range = range.max(self.range(argument, 0));
                    self.to.extra.push(argument);
                }
                Node::new(Tag::Application, range, start as u32)?
            }
            tag @ (Tag::FunctionType | Tag::Function | Tag::TupleType) => {
                let count = crate::store::head_count(extra[0]);
                let inside = self.copied(piece, extra[1], count);
                (height, range) = (self.height(inside), self.range(inside, count));
                // A kind that waited is stated as it was found.
                let head = if crate::store::head_kind(extra[0]) == WAITS {
                    let unknown = Unknown(extra[2 + 3 * count as usize]);
                    let found = self.kinds.get(unknown.index()).copied().flatten();
                    let kind = found.ok_or(FreezeError::Unsolved(unknown))?;
                    crate::store::head_word(count, pack_kind(kind))
                } else {
                    extra[0]
                };
                self.to.extra.extend([head, inside]);
                for (position, binder) in extra[2..2 + 3 * count as usize].chunks(3).enumerate() {
                    let position = position as u32;
                    let type_ = self.copied(piece, binder[0], position);
                    let default = match crate::store::default_word(binder[2]) {
                        kind @ (0 | 1) => kind,
                        given => self.copied(piece, given - 1, position) + 1,
                    };
                    let given = default.saturating_sub(1);
                    height = height.max(self.height(type_)).max(self.height(given));
                    range = range
                        .max(self.range(type_, position))
                        .max(self.range(given, position));
                    let name = self.name(binder[1]);
                    self.to.extra.extend([
                        type_,
                        name,
                        crate::store::with_default_word(binder[2], default)?,
                    ]);
                }
                Node::new(tag, range, start as u32)?
            }
            Tag::Branch => {
                let (names, hypotheses) = (extra[0], extra[1]);
                let body = self.copied(piece, extra[2], names);
                (height, range) = (self.height(body), self.range(body, names));
                self.to.extra.extend([names, hypotheses, body]);
                for &name in &extra[3..3 + names as usize] {
                    let name = self.name(name);
                    self.to.extra.push(name);
                }
                let types = 3 + names as usize;
                for (position, &type_) in
                    extra[types..types + hypotheses as usize].iter().enumerate()
                {
                    let under = names - hypotheses + position as u32;
                    let type_ = self.copied(piece, type_, under);
                    height = height.max(self.height(type_));
                    range = range.max(self.range(type_, under));
                    self.to.extra.push(type_);
                }
                Node::new(Tag::Branch, range, start as u32)?
            }
            Tag::Match => {
                let scrutinee = self.copied(piece, extra[0], 0);
                let motive = self.copied(piece, extra[1], 0);
                height = self.height(scrutinee).max(self.height(motive));
                range = self.range(scrutinee, 0).max(self.range(motive, 0));
                let default = self.copied(piece, extra[2], 0);
                let respects = self.copied(piece, extra[3], 0);
                height = height.max(self.height(default)).max(self.height(respects));
                range = range
                    .max(self.range(default, 0))
                    .max(self.range(respects, 0));
                self.to
                    .extra
                    .extend([scrutinee, motive, default, respects, extra[4]]);
                for pair in extra[5..5 + 2 * extra[4] as usize].chunks(2) {
                    let branch = self.copied(piece, pair[1], 0);
                    height = height.max(self.height(branch));
                    range = range.max(self.range(branch, 0));
                    self.to.extra.extend([pair[0], branch]);
                }
                Node::new(Tag::Match, range, start as u32)?
            }
            Tag::Sequence => {
                let result = self.copied(piece, extra[1], extra[0]);
                (height, range) = (self.height(result), self.range(result, extra[0]));
                self.to.extra.extend([extra[0], result, extra[2], extra[3]]);
                let (mut at, mut before) = (4, 0);
                for _ in 0..extra[2] {
                    let mut part = |freezer: &mut Self, word: u32| {
                        let copy = freezer.copied(piece, word, before);
                        height = height.max(freezer.height(copy));
                        range = range.max(freezer.range(copy, before));
                        copy
                    };
                    let names = crate::store::head_count(extra[at]);
                    let (first_name, hypotheses) = match crate::store::statement_kind(extra[at]) {
                        StatementKind::Bind => {
                            let type_ = part(self, extra[at + 1]);
                            let value = part(self, extra[at + 4]);
                            let name = self.name(extra[at + 2]);
                            self.to.extra.extend([0, type_, name, extra[at + 3], value]);
                            (at, before) = (at + 5, before + 1);
                            continue;
                        }
                        StatementKind::Open => {
                            let value = part(self, extra[at + 1]);
                            self.to.extra.extend([extra[at], value]);
                            (at + 2, 0)
                        }
                        StatementKind::Join => {
                            let type_ = part(self, extra[at + 1]);
                            let value = self.copied(piece, extra[at + 4], before + 1);
                            height = height.max(self.height(value));
                            range = range.max(self.range(value, before + 1));
                            let name = self.name(extra[at + 2]);
                            self.to
                                .extra
                                .extend([extra[at], type_, name, extra[at + 3], value]);
                            // An order, or the names of a label's
                            // parameters.
                            let label = extra[at + 3] == crate::store::LABEL;
                            for &word in &extra[at + 5..at + 5 + names as usize] {
                                let word = if label { self.name(word) } else { word };
                                self.to.extra.push(word);
                            }
                            let bound = crate::store::join_names(extra, at);
                            (at, before) = (at + 5 + names as usize, before + bound);
                            continue;
                        }
                        StatementKind::Take => {
                            let value = part(self, extra[at + 1]);
                            let default = part(self, extra[at + 3]);
                            let type_ = part(self, extra[at + 5]);
                            self.to.extra.extend([
                                extra[at],
                                value,
                                extra[at + 2],
                                default,
                                extra[at + 4],
                                type_,
                                extra[at + 6],
                            ]);
                            let others = 2 * extra[at + 6] as usize;
                            for pair in extra[at + 7..at + 7 + others].chunks(2) {
                                let branch = part(self, pair[1]);
                                self.to.extra.extend([pair[0], branch]);
                            }
                            (at + 7 + others, extra[at + 4])
                        }
                    };
                    for &name in &extra[first_name..first_name + names as usize] {
                        let name = self.name(name);
                        self.to.extra.push(name);
                    }
                    // The types of the hypotheses follow the names.
                    let types = first_name + names as usize;
                    for (position, &type_) in
                        extra[types..types + hypotheses as usize].iter().enumerate()
                    {
                        let under = before + names - hypotheses + position as u32;
                        let copy = self.copied(piece, type_, under);
                        height = height.max(self.height(copy));
                        range = range.max(self.range(copy, under));
                        self.to.extra.push(copy);
                    }
                    (at, before) = (types + hypotheses as usize, before + names);
                }
                Node::new(Tag::Sequence, range, start as u32)?
            }
            Tag::Tuple => {
                range = 0;
                self.to.extra.push(extra[0]);
                for &field in &extra[1..1 + extra[0] as usize] {
                    let field = self.copied(piece, field, 0);
                    height = height.max(self.height(field));
                    range = range.max(self.range(field, 0));
                    self.to.extra.push(field);
                }
                Node::new(Tag::Tuple, range, start as u32)?
            }
            Tag::Projection => {
                let value = self.copied(piece, extra[0], 0);
                (height, range) = (self.height(value), self.range(value, 0));
                self.to.extra.extend([value, extra[1]]);
                Node::new(Tag::Projection, range, start as u32)?
            }
            Tag::Number => {
                let type_ = self.copied(piece, extra[0], 0);
                (height, range) = (self.height(type_), self.range(type_, 0));
                self.to.extra.push(type_);
                self.to
                    .extra
                    .extend_from_slice(&extra[1..3 + extra[2] as usize]);
                Node::new(Tag::Number, range, start as u32)?
            }
            Tag::Offset => {
                let type_ = self.copied(piece, extra[0], 0);
                let rest = self.copied(piece, extra[1], 0);
                height = self.height(type_).max(self.height(rest));
                range = self.range(type_, 0).max(self.range(rest, 0));
                self.to.extra.extend([type_, rest]);
                self.to
                    .extra
                    .extend_from_slice(&extra[2..3 + extra[2] as usize]);
                Node::new(Tag::Offset, range, start as u32)?
            }
            Tag::List => {
                let type_ = self.copied(piece, extra[0], 0);
                (height, range) = (self.height(type_), self.range(type_, 0));
                self.to.extra.extend([type_, extra[1]]);
                for &item in &extra[2..2 + extra[1] as usize] {
                    let item = self.copied(piece, item, 0);
                    height = height.max(self.height(item));
                    range = range.max(self.range(item, 0));
                    self.to.extra.push(item);
                }
                Node::new(Tag::List, range, start as u32)?
            }
            Tag::Primitive => {
                let type_ = self.copied(piece, extra[0], 0);
                (height, range) = (self.height(type_), self.range(type_, 0));
                self.to.extra.extend([type_, extra[1], extra[2], extra[3]]);
                for &part in &extra[4..4 + extra[3] as usize] {
                    let part = self.copied(piece, part, 0);
                    height = height.max(self.height(part));
                    range = range.max(self.range(part, 0));
                    self.to.extra.push(part);
                }
                Node::new(Tag::Primitive, range, start as u32)?
            }
            tag @ (Tag::Cast | Tag::Ap) => {
                range = 0;
                for &part in &extra[..4] {
                    let part = self.copied(piece, part, 0);
                    height = height.max(self.height(part));
                    range = range.max(self.range(part, 0));
                    self.to.extra.push(part);
                }
                Node::new(tag, range, start as u32)?
            }
            Tag::Decided => {
                let goal = self.copied(piece, extra[0], 0);
                (height, range) = (self.height(goal), self.range(goal, 0));
                self.to.extra.extend([goal, extra[1]]);
                let words = 2;
                self.to
                    .extra
                    .extend_from_slice(&extra[words..words + 1 + extra[words] as usize]);
                Node::new(Tag::Decided, range, start as u32)?
            }
        };
        let to = self.to.nodes.push(written);
        self.heights.push(height);
        self.keep(piece, to);
        Ok(())
    }

    /// The word of the copy of a site, where zero stands for none. A path
    /// brings the site it stands under: the sites on the way up that have
    /// no copy yet are copied in a loop, the one asked first, so a long
    /// path nests nothing.
    fn site(&mut self, word: u32) -> u32 {
        if word == 0 {
            return 0;
        }
        let asked = self.sites[word as usize - 1];
        if asked != 0 {
            return asked;
        }
        // Each site that is copied now, with the word of what it stands
        // under and the site read there.
        let mut copied: Vec<(u32, Option<(u32, u32)>)> = Vec::new();
        let mut at = word;
        while at != 0 && self.sites[at as usize - 1] == 0 {
            self.to.sites += 1;
            let copy = self.to.sites;
            self.sites[at as usize - 1] = copy;
            if let Some(&slot) = self.from.mentioned.get(at as usize - 1)
                && slot != 0
            {
                let import = self.import(slot as usize - 1);
                self.to.mention_at(copy, import);
            }
            let path = self.paths.get(&at).copied();
            copied.push((copy, path));
            at = path.map_or(0, |(parent, _)| parent);
        }
        for (copy, path) in copied {
            if let Some((parent, inner)) = path {
                let parent = self.sites[parent as usize - 1];
                self.to.paths.push((copy, parent, inner));
            }
        }
        self.sites[word as usize - 1]
    }

    /// A member the builder names, as the block names it.
    fn target(&mut self, target: Target) -> Result<Target, FreezeError> {
        match target {
            Target::Imported(import) => Ok(Target::Imported(self.import(import.index()))),
            Target::Own(member) => match &self.placed[member.index()] {
                Placed::Own(own) => Ok(Target::Own(*own)),
                Placed::Apart(block, apart) => {
                    let (block, apart) = (Arc::clone(block), *apart);
                    Ok(Target::Imported(self.apart_import(member, block, apart)))
                }
                Placed::Outside => Err(FreezeError::Reaches(member)),
            },
        }
    }

    /// The member of the block written a member of the builder is, where
    /// it is one of its own.
    fn own(&self, member: Member) -> Result<Member, FreezeError> {
        match &self.placed[member.index()] {
            Placed::Own(own) => Ok(*own),
            _ => Err(FreezeError::Reaches(member)),
        }
    }

    /// The slot of the block written for a member set apart.
    fn apart_import(&mut self, member: Member, block: Arc<Block>, apart: Member) -> Import {
        if let Some(&import) = self.apart_imports.get(&member.0) {
            return import;
        }
        let import = Import(self.to.imports.len() as u32);
        self.to.imports.push((block, apart));
        self.apart_imports.insert(member.0, import);
        import
    }

    /// The slot of the block that copies a slot of the builder.
    fn import(&mut self, slot: usize) -> Import {
        if let Some(import) = self.imports[slot] {
            return import;
        }
        let (block, member) = self.imported[slot];
        let import = Import(self.to.imports.len() as u32);
        self.to.imports.push((Arc::clone(block), member));
        self.imports[slot] = Some(import);
        import
    }

    fn name(&mut self, word: u32) -> u32 {
        let Some(name) = Id::from_word(word) else {
            return 0;
        };
        if self.names.len() < word as usize {
            self.names.resize(word as usize, 0);
        }
        if self.names[word as usize - 1] == 0 {
            let text = self.from.names.text(name);
            self.names[word as usize - 1] = self.to.names.name(text).word();
        }
        self.names[word as usize - 1]
    }
}
