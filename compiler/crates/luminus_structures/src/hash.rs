//! The hash of the tables of a run: 64 bits over words.
//!
//! One multiplication per word and one mix at the end (the finalizer of
//! MurmurHash3, Appleby 2011), so that the low bits, which choose a slot,
//! depend on every word. O(words) time, no space. It is not kept across
//! runs and resists no attacker: a key that outlives a run is a BLAKE3 hash.

use std::hash::{BuildHasherDefault, Hasher};

// tidy(constant): the constants of the hash of the tables of a run
const SEED: u64 = 0x9e37_79b9_7f4a_7c15;
const MULTIPLIER: u64 = 0xff51_afd7_ed55_8ccd;

fn absorb(state: u64, word: u64) -> u64 {
    (state.rotate_left(23) ^ word).wrapping_mul(MULTIPLIER)
}

fn finish(mut state: u64) -> u64 {
    state ^= state >> 33;
    state = state.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    state ^= state >> 33;
    state
}

/// The hash of a run of words.
#[must_use]
pub fn hash_words(words: &[u32]) -> u64 {
    let mut state = SEED ^ words.len() as u64;
    for &word in words {
        state = absorb(state, u64::from(word));
    }
    finish(state)
}

/// The same hash for the maps of the standard library.
pub(crate) struct WordHasher {
    state: u64,
}

impl Default for WordHasher {
    fn default() -> Self {
        Self { state: SEED }
    }
}

impl Hasher for WordHasher {
    fn finish(&self) -> u64 {
        finish(self.state)
    }

    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.state = absorb(self.state, u64::from_le_bytes(word));
        }
        self.state = absorb(self.state, bytes.len() as u64);
    }

    fn write_u8(&mut self, value: u8) {
        self.state = absorb(self.state, u64::from(value));
    }

    fn write_u32(&mut self, value: u32) {
        self.state = absorb(self.state, u64::from(value));
    }

    fn write_u64(&mut self, value: u64) {
        self.state = absorb(self.state, value);
    }

    fn write_usize(&mut self, value: usize) {
        self.state = absorb(self.state, value as u64);
    }
}

pub(crate) type WordBuildHasher = BuildHasherDefault<WordHasher>;
