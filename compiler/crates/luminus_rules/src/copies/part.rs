//! A part of a body the walk of a copy reads, and where it stands
//! (`copies.rs`, The walk): data the walk and the primitives share.
//!
//! Time and space: O(1) each.

use crate::value::{Environment, Refinement, Value};
use luminus_rules_conversion::class::Held;
use luminus_terms::Term;

/// A part of a body to walk where it runs, in its environment, where it
/// stands, and the node a build writes it at: none where nothing reads
/// it, as in a check that is no build.
#[derive(Clone, Copy)]
pub(super) struct Part {
    pub(super) term: Term,
    pub(super) environment: Environment,
    pub(super) stands: Stands,
    pub(super) fills: Option<luminus_structures::Id<luminus_copies::Node>>,
    pub(super) under: Under,
}

/// The refinement a part is walked under (`walk_parts`): that of the part
/// whose walk pushed it, or what an arm of a `match` learned, put in force
/// where the arm is entered by its constructor's fit, as typing enters it
/// (`theory.md`, Rules, 5).
#[derive(Clone, Copy)]
pub(super) enum Under {
    /// That of where it was pushed: around the walk, or the part's.
    Around,
    /// The refinement given.
    Refined(Option<Refinement>),
}

/// Where a part stands, as the count's position says it: the type a
/// value given there has, where the walk knows it, and how a value given
/// there is held, which the fields of a value built there are held
/// inside.
#[derive(Clone, Copy)]
pub(super) struct Stands {
    pub(super) type_: Option<Value>,
    pub(super) held: Held,
}

impl Stands {
    /// Where nothing says how a value given is held: alone, as the
    /// count's position of no type holds it.
    pub(super) const UNTYPED: Self = Self {
        type_: None,
        held: Held::Linear,
    };
}
