//! Where each line of a text starts, to turn an offset into a line and a
//! column.
//!
//! Building it is one pass over the text, O(bytes), eight bytes at a time
//! (`find_byte`). It holds 4 bytes a line. A lookup is a binary search,
//! O(log lines).

/// The line and the column of an offset, both from 1 and in bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LineColumn {
    pub line: u32,
    pub column: u32,
}

/// The offsets at which the lines of one text start.
pub struct Lines {
    starts: Vec<u32>,
}

impl Lines {
    /// The lines of a text of fewer than 2^32 bytes.
    ///
    /// # Panics
    ///
    /// When the text is longer.
    #[must_use]
    pub fn new(text: &str) -> Self {
        let bytes = text.as_bytes();
        assert!(
            u32::try_from(bytes.len()).is_ok(),
            "a text has fewer than 2^32 bytes"
        );
        let mut starts = vec![0];
        let mut from = 0;
        while let Some(found) = find_byte(b'\n', &bytes[from..]) {
            from += found + 1;
            starts.push(from as u32);
        }
        Self { starts }
    }

    /// The line that holds `offset` and the column of `offset` in it.
    #[must_use]
    pub fn line_column(&self, offset: u32) -> LineColumn {
        let line = self.starts.partition_point(|&start| start <= offset) - 1;
        LineColumn {
            line: line as u32 + 1,
            column: offset - self.starts[line] + 1,
        }
    }
}

/// The index of the first `byte` of `bytes`.
///
/// It reads eight bytes as one word and tests all eight at once for a zero
/// after an exclusive or with the byte sought (Mycroft's test, as the
/// fallback of `memchr` does), so it is O(bytes) with one branch a word.
#[must_use]
pub fn find_byte(byte: u8, bytes: &[u8]) -> Option<usize> {
    const LOW: u64 = 0x0101_0101_0101_0101;
    const HIGH: u64 = 0x8080_8080_8080_8080;
    let pattern = LOW * u64::from(byte);
    let mut chunks = bytes.chunks_exact(8);
    let mut index = 0;
    for chunk in &mut chunks {
        let word = u64::from_le_bytes(chunk.try_into().expect("a chunk of eight bytes")) ^ pattern;
        let zeros = word.wrapping_sub(LOW) & !word & HIGH;
        if zeros != 0 {
            return Some(index + zeros.trailing_zeros() as usize / 8);
        }
        index += 8;
    }
    chunks
        .remainder()
        .iter()
        .position(|&other| other == byte)
        .map(|found| index + found)
}
