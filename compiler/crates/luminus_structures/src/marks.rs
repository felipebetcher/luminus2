//! Which entries of the young end of a table are kept, and where each
//! goes when the kept ones slide down over the others.
//!
//! One bit for each entry from `base` on. Once the marks are counted,
//! the new index of a kept entry is `base` plus the number of kept
//! entries before it: the count before its word of 64, kept beside the
//! bits, plus the bits below it in the word. The order of the entries is
//! kept, so a run of kept entries stays a run (Kermany and Petrank, "The
//! Compressor: concurrent, incremental, and parallel compaction", PLDI
//! 2006, sections 3.1 and 3.2: a mark bit vector and an offset vector).
//!
//! Time: O(1) to mark, to ask and to place an entry; O(the entries over
//! 64) to count and to start again. Space: one bit an entry and 32 bits
//! for each 64, kept from one use to the next by `reset`.

pub struct Marks {
    base: usize,
    bits: Vec<u64>,
    /// How many entries are kept before each word, once counted.
    before: Vec<u32>,
    kept: usize,
}

impl Marks {
    /// No mark, over the entries from `base` to `length`.
    #[must_use]
    pub fn new(base: usize, length: usize) -> Self {
        let words = length.saturating_sub(base).div_ceil(64);
        Self {
            base,
            bits: vec![0; words],
            before: Vec::new(),
            kept: 0,
        }
    }

    /// No mark, over the entries from `base` to `length`, in the memory
    /// of the marks before: a collector that runs often allocates nothing
    /// once its tables stop growing.
    pub fn reset(&mut self, base: usize, length: usize) {
        self.base = base;
        self.bits.clear();
        self.bits
            .resize(length.saturating_sub(base).div_ceil(64), 0);
        self.before.clear();
        self.kept = 0;
    }

    /// The first entry that may move: those before it are all kept
    /// where they are.
    #[must_use]
    pub fn base(&self) -> usize {
        self.base
    }

    /// Keeps an entry, and says whether it was not kept before. An entry
    /// before the base is kept already.
    pub fn mark(&mut self, index: usize) -> bool {
        let Some(at) = index.checked_sub(self.base) else {
            return false;
        };
        let (word, bit) = (at / 64, 1 << (at % 64));
        let new = self.bits[word] & bit == 0;
        self.bits[word] |= bit;
        new
    }

    #[must_use]
    pub fn is_marked(&self, index: usize) -> bool {
        match index.checked_sub(self.base) {
            None => true,
            Some(at) => self.bits[at / 64] & (1 << (at % 64)) != 0,
        }
    }

    /// Counts the marks: from here on `moved` answers, and no entry is
    /// marked again.
    pub fn count(&mut self) {
        self.before.clear();
        let mut kept = 0u32;
        for word in &self.bits {
            self.before.push(kept);
            kept += word.count_ones();
        }
        self.kept = kept as usize;
    }

    /// How many entries are kept, the ones before the base apart.
    #[must_use]
    pub fn kept(&self) -> usize {
        self.kept
    }

    /// Where an entry stands once the kept ones slid down: its own index
    /// before the base, and otherwise the base and the kept entries
    /// before it. For an entry that is not kept, where the next kept one
    /// goes.
    #[must_use]
    pub fn moved(&self, index: usize) -> usize {
        let Some(at) = index.checked_sub(self.base) else {
            return index;
        };
        let word = at / 64;
        if word >= self.bits.len() {
            return self.base + self.kept;
        }
        let below = self.bits[word] & ((1u64 << (at % 64)) - 1);
        self.base + self.before[word] as usize + below.count_ones() as usize
    }
}
