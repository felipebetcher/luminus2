//! How a type lies in memory: `layout(T)` and `rep(T, v)`, the externals
//! conversion opens and does not define (`luminus_rules_conversion`,
//! `Externals`), and each layout as data where a build or a crossing to C
//! asks (`luminus_copies`, `Layouts`).
//!
//! It computes over conversion's view (`Converting`): each operation is a
//! function that takes the view, and calls weak head, the class and the
//! reading of a type through the traits conversion lends the rules. The
//! check is made with `EXTERNALS`, so conversion reaches `layout` and
//! `rep` through two function pointers and names nothing here.
//!
//! tidy(costless): the modules of the crate and what it exports
//!
//! tidy(scope ends): the rules, whose every walk ends

mod layout;
mod layout_node;
mod records;
mod rep;

pub use layout::{Laid, Laying, Stuck, TagBytes, Words, lanes_counted, lanes_of_count};
pub use layout::{lays_out, tag_bytes};
pub use layout_node::{LayoutField, LayoutNode, ScalarField, ScalarKind, layout_node, scalar_kind};

/// The externals conversion opens and this crate computes: whoever makes
/// a check gives them to conversion (`ConversionKept::new`).
pub const EXTERNALS: luminus_rules_conversion::Externals = luminus_rules_conversion::Externals {
    layout: layout::layout_call,
    rep: rep::rep_call,
};

/// What of the layout the layers of the rules above it run, and whoever
/// drives the rules cannot: `luminus_rules` re-exports none of them.
pub mod rules_only {
    pub use crate::layout::LayoutForRules;
}
