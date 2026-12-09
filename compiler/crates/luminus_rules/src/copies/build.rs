//! The walk of a build (`language/compilation.md`, Symbols, Instances): a
//! step of the build with a check of its own, after the blocks it reads
//! stood. It starts at every root, `main` and each symbol of the root
//! module (`root_of_build`), each in its order, and keeps one work list
//! and one set of the copies declared: each copy is walked once, by
//! whichever root demands it first, and every other root reads the id
//! declared then. Every root's copy is declared, and every symbol known,
//! before any is walked, so that a copy that is a symbol is walked as one
//! (`facts.rs`). Each copy it walks it writes (`writing.rs`).
//!
//! rustc does the same in one pass over the crate, after its checks: the
//! roots are gathered by walking every item of the crate and keeping
//! each that is no generic and is the entry function or reachable from
//! outside (`rustc_monomorphize/src/collector.rs`, `collect_roots`,
//! `RootCollector::is_root`, `push_if_root`), and every item is collected
//! once, by whoever reaches it first, against one set of the items
//! visited (`collect_crate_mono_items`, `SharedState::visited`,
//! `collect_items_root`). Where an error rose while an item was
//! collected, it notes "the above error was encountered while
//! instantiating `{kind} {instance}`" at the use that reached the item
//! (`collect_items_rec`, `EncounteredErrorWhileInstantiating`). Zig
//! analyses each function instance once, queued by whoever names it
//! first. Here a copy that stops is said once, at the root whose walk
//! met it, with the root and the copy named (`BuildStopped`): the
//! build is the only walk that meets it, since a block's own walk
//! refuses its block, and a block refused is no root.
//!
//! **What the walk needs of its check.** It reads every member through
//! the machine, which reads a block that stood as it reads the block in
//! work (`declaration`): the body of a definition, its declared type and
//! the values its constants computed. The count's rule at each part
//! (`held_where_given`) reads the class of a type at the copy's values
//! and no log of a statement. The member `layout` and the rows a rule
//! asks are those in force for the root module. The keys of copies are
//! terms written in the check's block in work (`copy_key`), which holds
//! nothing else and is never frozen. So the check of the build is a
//! check over an empty block, and nothing in it waits on a block in work.
//!
//! Time: the roots, each read once, and the walk of each copy once,
//! beside what `copies.rs` says a copy costs. Space: the copies written
//! and a work list of those waiting.

use std::sync::Arc;

use super::writing::{Waiting, Work, Writing};
use super::{CopyFails, Crossed};
use crate::admission::check::Check;
use crate::value::RigidNode;
use luminus_copies::{Owner, RootSymbol};
use luminus_rules_block_in_work::run::{Refusal, Wrong};
use luminus_rules_typing::layer::HoldsTyping;
use luminus_terms::{Block, Member};

/// A root of a build: a member of a block that stood, and whether it is
/// `main`, whose copy starts there whatever its binders; any other is a
/// root where it is a symbol.
#[derive(Clone, Copy)]
pub struct Root<'s> {
    pub block: &'s Arc<Block>,
    pub member: Member,
    pub main: bool,
}

/// A copy that stopped in the walk of a build: what stopped it, the
/// member of the copy, and the root whose walk met it, by its place
/// among the roots.
#[derive(Clone, Debug)]
pub struct BuildStopped {
    pub fails: CopyFails,
    pub copy: Owner,
    pub root: usize,
}

/// What the walk of a build found: each copy that stopped, each
/// declared function a copy calls as it crosses, with the root whose
/// walk met it, and the copies written, none where a copy stopped.
#[derive(Clone)]
pub struct BuildWalked {
    pub stopped: Vec<BuildStopped>,
    pub crossed: Vec<(Crossed, usize)>,
    pub written: Option<Arc<luminus_copies::Copies>>,
}

impl<'s> Check<'s> {
    /// Walks the copies of a build from its roots, in their order, each
    /// copy once, and writes them. A copy that stops ends the walk of its
    /// root, and the next root's walk goes on: what it reaches of the
    /// copies declared is not walked again, so each copy is said once.
    /// Whoever drives the check opens it over an empty block, every block
    /// the roots read having stood.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub fn build_walked(&mut self, roots: &[Root<'s>]) -> Result<BuildWalked, Wrong> {
        let layout = self.layout_node()?;
        let mut writing = Writing::default();
        let mut stopped = Vec::new();
        let mut crossed = Vec::new();
        // Every root is declared, and every symbol known, before a copy
        // is walked: nothing is assumed at the entry of a symbol
        // (`facts.rs`), and a copy a root reaches may be another's symbol.
        let mut rooted = Vec::with_capacity(roots.len());
        for (index, root) in roots.iter().enumerate() {
            let target = self.import(root.block, root.member);
            let at = self.machine.root();
            let global = self.machine.resolve(&self.writer, at, target);
            let Some(copy) = self
                .typing()
                .root_of_build(global, root.main)
                .map_err(Refusal::where_nothing_waits)?
            else {
                continue;
            };
            let mut work = Work::new();
            let mention = copy.mention;
            let id = self.copy_written(&mut writing, copy, &mut work)?;
            // A `public` definition is a symbol at its C prototype, read
            // as a declared function's is; one with none, as one that
            // takes or gives an array by value, is no symbol.
            if !root.main {
                let type_ = self.machine.declared_type(&self.writer, mention)?;
                self.copy_as_value((layout, &mut writing), id, (type_, &[]))
                    .map_err(Refusal::where_nothing_waits)?;
                if writing.copies.copy(id).prototype().is_some() {
                    writing.copies.add_symbol(RootSymbol {
                        owner: Owner {
                            block: Some(Arc::clone(root.block)),
                            member: root.member,
                        },
                        copy: id,
                    });
                }
            }
            rooted.push((index, work));
        }
        for (index, mut work) in rooted {
            let mut met = Vec::new();
            if let Some((fails, copy)) =
                self.drained((layout, &mut writing), &mut work, &mut met)?
            {
                stopped.push(BuildStopped {
                    fails,
                    copy,
                    root: index,
                });
            }
            crossed.extend(met.into_iter().map(|each| (each, index)));
        }
        let written = stopped.is_empty().then(|| Arc::new(writing.copies));
        Ok(BuildWalked {
            stopped,
            crossed,
            written,
        })
    }

    /// Walks and writes each copy on `work` and each it demands in turn:
    /// the first that stops, with what stopped it and the member of the
    /// copy whose walk met it; none where none stops.
    // tidy(ends): each copy goes on the work list once, where it is declared (`copy_written`)
    fn drained(
        &mut self,
        (layout, writing): (Option<RigidNode>, &mut Writing),
        work: &mut Work,
        crossed: &mut Vec<Crossed>,
    ) -> Result<Option<(CopyFails, Owner)>, Wrong> {
        // What stops a function written in a body is said of the copy
        // whose walk demanded it.
        let mut member = None;
        while let Some(waiting) = work.pop() {
            let (walked, owner) = match waiting {
                Waiting::Member(copy, written) => {
                    let owner = self.owner(copy.mention.global());
                    member = Some(owner.clone());
                    let walked = self.walk_copy(
                        (layout, Some(&mut *writing)),
                        (&copy, written),
                        work,
                        crossed,
                    );
                    (walked, owner)
                }
                Waiting::Function(closure, type_, id) => {
                    // A function written in a body is met in a copy's walk.
                    let Some(owner) = member.clone() else {
                        return Err(Wrong::malformed());
                    };
                    let walked = self.walk_function(
                        (layout, Some(&mut *writing)),
                        (closure, type_, id),
                        work,
                        crossed,
                    );
                    (walked, owner)
                }
            };
            if let Some(fails) = Self::fails_of(walked)? {
                return Ok(Some((fails, owner)));
            }
        }
        Ok(None)
    }
}
