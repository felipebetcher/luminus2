//! A level and a mention of a value written back as a term of the store
//! that grows: the inverse of their evaluation, for the elaborator, which
//! writes a value under the scope of a hole (`luminus_elaboration`,
//! `rename.rs`).
//!
//! A level read under an instance is written at the site of its path from
//! the block in work, which the store names (`World::path_written`): a
//! sort at the path of its site under the mentions of its instance, and a
//! mention of a member of another block at the path of the site of the
//! mention of its block it was read under, so the term written stands at
//! the levels it was read at. A sort at a
//! `max` or some steps above a level, a level read under a mention that
//! writes no site, and a member of the block in work read under a mention
//! write no term.
//!
//! Time: a sort or a mention O(the depth of its instance). Space: the
//! sites of the path named, once each.

use luminus_terms::{Class, Site, Target, Term};

use crate::evaluate::Reader;
use crate::sources::Frozen;
use crate::universes::block_at;
use crate::values::{At, Global, Instance, Level, Source};

impl<R: Copy> Reader<'_, '_, R> {
    /// The sort of `class` at `level`, written where the store that grows
    /// writes it: at no site for the lowest level, at the site of its path
    /// from the block in work for a level read at one site.
    pub fn sort_written(self, class: Option<Class>, level: Level) -> Option<Term> {
        let written = &self.store().written;
        match self.store().atoms(level) {
            [] => Some(written.sort_at(class, None)),
            [atom] if atom.steps == 0 => {
                let site = self.level_site(atom.at?)?;
                Some(written.sort_at(class, Some(site)))
            }
            _ => None,
        }
    }

    /// The mention of `global` read under `instance`, where the store of
    /// terms that grows writes one: a member of the block in work read
    /// under no mention, or a member of another block, which the store
    /// imports, at the site of its path from the block in work
    /// (`World::path_written`), or at none where a mention on the way to
    /// it writes none.
    pub fn mention_written(self, global: Global, instance: Instance) -> Option<Term> {
        let store = self.store();
        let written = &store.written;
        Some(match global.source {
            Source::Work | Source::Written => written.mention_at(
                (instance == Instance::OWN).then_some(Target::Own(global.member))?,
                None,
            ),
            Source::Imported(held) => {
                let target = Target::Imported(written.import(store.held(held), global.member));
                let site = match self.world.instance_sites(instance) {
                    Some(sites) if !sites.is_empty() => {
                        let (site, holder) = self.world.path_written(&sites)?;
                        // A site names the levels of the block of the member
                        // it mentions, which every member of that block
                        // shares: a constructor read at its former's mention
                        // is written at that mention's site.
                        let (read, _) = block_at(holder, sites[sites.len() - 1]).ok()?;
                        let same = read.is(self.world.source(global.source).members());
                        Some(same.then_some(site)?)
                    }
                    _ => None,
                };
                written.mention_at(target, site)
            }
        })
    }

    /// The site of the store that grows a level read at `at` is written
    /// at: the site of its path from the block in work, where every
    /// mention on the way writes a site.
    fn level_site(
        self,
        At {
            source,
            instance,
            site,
        }: At,
    ) -> Option<Site> {
        let mut sites = self.world.instance_sites(instance)?;
        sites.push(site);
        let (written, holder) = self.world.path_written(&sites)?;
        holder
            .is(self.world.source(source).members())
            .then_some(written)
    }
}

impl crate::World<'_> {
    /// The site of the store that grows a path from the block in work is
    /// written at, and the block that holds the last site of the path:
    /// the first site is one of the store's, and each after it is named
    /// as the path of it under the site before, with the member mentioned
    /// there imported. None where a mention on the way names no block.
    /// O(the sites of the path).
    fn path_written(&self, sites: &[Site]) -> Option<(Site, Frozen<'_>)> {
        let written = &self.store.written;
        let (&first, rest) = sites.split_first()?;
        let (mut site, mut mention, mut holder) = (first, first, self.work());
        for &inner in rest {
            holder = block_at(holder, mention).ok()?.0;
            let mentioned = match holder.of_site(inner).mentioned {
                Some(import) => {
                    let (block, member) = holder.imported(import);
                    Some(written.import(block, member))
                }
                None => None,
            };
            site = written.path(site, inner, mentioned);
            mention = inner;
        }
        Some((site, holder))
    }
}
