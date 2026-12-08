//! The graph of instance binders of one block, whose cycle that grows
//! makes copies without end (LUS6004; `copies.rs`).
//!
//! Time: O(binders + edges). Space: the same.

use luminus_structures::Map;

/// The instance binders of the members of one block, and how the calls
/// between them hand each to another: the graph of ECMA-335 II.9.2 over
/// (member, binder) in place of (type, parameter). An edge goes from a
/// binder of the caller that an argument names to the callee's binder
/// it is given to; it grows where the argument is not that binder
/// itself. A cycle through a growing edge makes copies without end
/// (LUS6004): Kennedy and Pierce, "On decidability of nominal subtyping
/// with variance" (2007), section 5.2, show that such a cycle is exactly
/// what makes the closure infinite.
///
/// Time: O(binders + edges), one walk of Tarjan's parts
/// (`luminus_structures::strongly_connected`). Space: the same.
#[derive(Debug)]
pub struct Cycles<P> {
    // tidy(table): no answer: the place of each binder among the nodes of the graph of copies
    binders: Map<(luminus_terms::Member, u32), usize>,
    edges: Vec<(usize, usize, bool, P)>,
}

impl<P> Default for Cycles<P> {
    fn default() -> Self {
        Self {
            binders: Map::default(),
            edges: Vec::new(),
        }
    }
}

impl<P: Clone> Cycles<P> {
    fn binder(&mut self, member: luminus_terms::Member, position: u32) -> usize {
        let count = self.binders.len();
        *self.binders.entry((member, position)).or_insert(count)
    }

    /// A call hands the binder `from` of its caller, named in the
    /// argument of the binder `to` of its callee, both members of the
    /// block; `grows` where the argument is not that binder itself.
    pub fn hands(
        &mut self,
        from: (luminus_terms::Member, u32),
        to: (luminus_terms::Member, u32),
        grows: bool,
        place: P,
    ) {
        let from = self.binder(from.0, from.1);
        let to = self.binder(to.0, to.1);
        self.edges.push((from, to, grows, place));
    }

    /// The place of each edge that grows inside a cycle, in the order
    /// the edges were given.
    #[must_use]
    pub fn growing(&self) -> Vec<P> {
        let mut out = vec![Vec::new(); self.binders.len()];
        for &(from, to, _, _) in &self.edges {
            out[from].push(to);
        }
        let mut part = vec![0; self.binders.len()];
        for (number, members) in luminus_structures::strongly_connected(&out)
            .into_iter()
            .enumerate()
        {
            for binder in members {
                part[binder] = number;
            }
        }
        self.edges
            .iter()
            .filter(|(from, to, grows, _)| *grows && part[*from] == part[*to])
            .map(|(_, _, _, place)| place.clone())
            .collect()
    }
}
