//! Identity: two things are one object, by their shape as they stand.
//!
//! What is interned is one handle for one shape, so a handle compared
//! with another says whether they are one object. Where an object holds
//! nothing that may change what it is, that is its equality, and every
//! type with `Eq` and `Hash` has identity by them.
//!
//! A handle whose object may still wait (a value of the checker that
//! waits on a hole) has identity and no equality: that two such handles
//! differ says nothing of what they come to be once the hole is told, so
//! a test that branches on `!=` reads what is not known yet. Such a type
//! implements `Identity` by its handle and not `PartialEq`, so comparing
//! it with `==` does not compile; a structure that holds it gets its
//! equality from the identity of its parts (`#[derive(Identity)]`,
//! `luminus_rule`), as interning needs.
//!
//! Time: whatever the parts take, O(1) for a handle.

use std::hash::{Hash, Hasher};

/// Whether two are one object, and the hash that agrees with it.
pub trait Identity {
    /// Whether `self` and `other` are one object as they stand. True says
    /// they are one whatever they come to be; false says nothing more.
    #[track_caller]
    fn identical(&self, other: &Self) -> bool;
    /// A hash that two identical objects share.
    fn hash_identity<H: Hasher>(&self, state: &mut H);
}

impl<T: Eq + Hash> Identity for T {
    fn identical(&self, other: &Self) -> bool {
        self == other
    }
    fn hash_identity<H: Hasher>(&self, state: &mut H) {
        self.hash(state);
    }
}

/// A key compared and hashed by its identity: what a map holds where its
/// key has identity and no equality.
#[derive(Clone, Copy, Debug)]
pub struct Identified<T>(pub T);

impl<T: Identity> PartialEq for Identified<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0.identical(&other.0)
    }
}

impl<T: Identity> Eq for Identified<T> {}

impl<T: Identity> Hash for Identified<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash_identity(state);
    }
}
