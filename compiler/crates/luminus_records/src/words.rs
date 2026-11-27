//! Words of 32 bits, little-endian, written and read back: the one
//! encoding of everything a record holds beside the blocks, which
//! `luminus_terms` writes itself (`Block::to_bytes`).
//!
//! A table is its length and then its items; a text and a run of bytes
//! are their length in bytes and then the bytes, padded to a word. A
//! reader checks each length against what is left, so bytes cut short
//! are `Unreadable` and never a fault. O(the words) each way.

/// Bytes that are no record of this format.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Unreadable;

/// The words being written.
#[derive(Default)]
pub(crate) struct Out(pub(crate) Vec<u8>);

impl Out {
    pub(crate) fn word(&mut self, word: u32) {
        self.0.extend_from_slice(&word.to_le_bytes());
    }

    pub(crate) fn count(&mut self, count: usize) {
        self.word(u32::try_from(count).expect("a record holds fewer than 2^32 of anything"));
    }

    pub(crate) fn flag(&mut self, flag: bool) {
        self.word(u32::from(flag));
    }

    pub(crate) fn bytes(&mut self, bytes: &[u8]) {
        self.count(bytes.len());
        self.0.extend_from_slice(bytes);
        while !self.0.len().is_multiple_of(4) {
            self.0.push(0);
        }
    }

    pub(crate) fn text(&mut self, text: &str) {
        self.bytes(text.as_bytes());
    }
}

/// The words being read.
pub(crate) struct In<'b> {
    bytes: &'b [u8],
    at: usize,
}

impl<'b> In<'b> {
    pub(crate) fn new(bytes: &'b [u8]) -> Self {
        Self { bytes, at: 0 }
    }

    pub(crate) fn word(&mut self) -> Result<u32, Unreadable> {
        let word = self.bytes.get(self.at..self.at + 4).ok_or(Unreadable)?;
        self.at += 4;
        Ok(u32::from_le_bytes([word[0], word[1], word[2], word[3]]))
    }

    /// A count of items of at least a word each, which can be no more
    /// than the words left.
    pub(crate) fn count(&mut self) -> Result<usize, Unreadable> {
        let count = self.word()? as usize;
        if count > (self.bytes.len() - self.at) / 4 {
            return Err(Unreadable);
        }
        Ok(count)
    }

    pub(crate) fn flag(&mut self) -> Result<bool, Unreadable> {
        match self.word()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(Unreadable),
        }
    }

    pub(crate) fn bytes(&mut self) -> Result<&'b [u8], Unreadable> {
        let length = self.word()? as usize;
        let padded = length.div_ceil(4) * 4;
        if padded > self.bytes.len() - self.at {
            return Err(Unreadable);
        }
        let bytes = &self.bytes[self.at..self.at + length];
        self.at += padded;
        Ok(bytes)
    }

    /// What a record keeps of the hash of an answer, written as its
    /// bytes.
    pub(crate) fn answer<const N: usize>(&mut self) -> Result<[u8; N], Unreadable> {
        let bytes = self.bytes.get(self.at..self.at + N).ok_or(Unreadable)?;
        self.at += N;
        bytes.try_into().map_err(|_| Unreadable)
    }

    pub(crate) fn text(&mut self) -> Result<&'b str, Unreadable> {
        std::str::from_utf8(self.bytes()?).map_err(|_| Unreadable)
    }

    /// Where the reader stands, in bytes from the start.
    pub(crate) fn at(&self) -> usize {
        self.at
    }

    /// The reader of the bytes from where another stood.
    pub(crate) fn from(bytes: &'b [u8], at: usize) -> Self {
        Self { bytes, at }
    }

    /// Whether every word was read.
    pub(crate) fn ended(&self) -> bool {
        self.at == self.bytes.len()
    }
}
