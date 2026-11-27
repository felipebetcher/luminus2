//! A key: the hash of a question, and a value: the bytes kept under one.
//!
//! Both hashes are BLAKE3 (O'Connor, Aumasson, Neves, Wilcox-O'Hearn,
//! "BLAKE3", 2020), each in a mode of its own derived from a context, so
//! a key and the digest of a value never stand for one another even when
//! they hash the same bytes. A key is only ever made by hashing: no
//! function turns bytes into a key, so a key is the hash of a question or
//! it does not exist.
//!
//! Time: hashing reads each byte once, about one cycle a byte on one
//! thread. Space: 32 bytes for a key or a digest.

use std::fmt;

/// The context of the hash of a question.
const KEY_CONTEXT: &str = "luminus 2026-11-27 cache key";

/// The context of the digest of the bytes of a value.
const CONTENT_CONTEXT: &str = "luminus 2026-11-27 cache value";

/// The hash of a question: what a value is kept under.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Key([u8; 32]);

impl Key {
    /// The key of a question written whole as bytes.
    pub fn of(question: &[u8]) -> Key {
        let mut hasher = Key::hasher();
        hasher.update(question);
        hasher.finish()
    }

    /// A key made of a question given in parts. The parts are hashed as
    /// one run of bytes, so whoever writes them says where one ends.
    pub fn hasher() -> KeyHasher {
        KeyHasher(blake3::Hasher::new_derive_key(KEY_CONTEXT))
    }

    /// The 32 bytes of the hash.
    pub fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// The key whose bytes these are, as read back from the store.
    pub(crate) fn read(bytes: &[u8]) -> Option<Key> {
        bytes.try_into().ok().map(Key)
    }
}

impl fmt::Debug for Key {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in &self.0[..8] {
            write!(formatter, "{byte:02x}")?;
        }
        Ok(())
    }
}

/// A question being hashed into a key.
pub struct KeyHasher(blake3::Hasher);

impl KeyHasher {
    pub fn update(&mut self, part: &[u8]) -> &mut KeyHasher {
        self.0.update(part);
        self
    }

    pub fn finish(&self) -> Key {
        Key(*self.0.finalize().as_bytes())
    }
}

/// The digest of the bytes of a value: which value it is among those of
/// its key, and the evidence that what is read is what was written.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Content(pub(crate) [u8; 32]);

impl Content {
    pub(crate) fn of(bytes: &[u8]) -> Content {
        let mut hasher = blake3::Hasher::new_derive_key(CONTENT_CONTEXT);
        hasher.update(bytes);
        Content(*hasher.finalize().as_bytes())
    }
}

/// A count of the steps of work a value took to make, counted by its
/// writer the same on every machine: what a hit on it saves.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Steps(u64);

impl Steps {
    pub fn new(steps: u64) -> Steps {
        Steps(steps)
    }

    pub fn count(self) -> u64 {
        self.0
    }
}

/// Bytes kept under a key, as they were written.
pub struct Value {
    key: Key,
    content: Content,
    cost: Steps,
    bytes: Box<[u8]>,
}

impl Value {
    /// The value whose bytes these are, if they are the bytes whose digest
    /// was written beside them.
    pub(crate) fn verified(
        key: Key,
        content: Content,
        cost: Steps,
        bytes: Box<[u8]>,
    ) -> Option<Value> {
        (Content::of(&bytes) == content).then_some(Value {
            key,
            content,
            cost,
            bytes,
        })
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// What its writer said the value cost to make: what taking it saves.
    pub fn cost(&self) -> Steps {
        self.cost
    }

    pub(crate) fn key(&self) -> Key {
        self.key
    }

    pub(crate) fn content(&self) -> Content {
        self.content
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "Value({:?}, {} bytes)",
            self.key,
            self.bytes.len()
        )
    }
}
