//! Names, each text held once.
//!
//! The texts lie end to end in one string. Making a text a name is O(its
//! length) expected, and reading a name back is O(1). A name costs its
//! bytes, 4 bytes for where it ends, and its slot in the table.

use std::hash::Hasher;

use crate::{Id, InternTable, WordHasher};

/// A name of one `Names`.
pub type Name = Id<NameText>;

/// What a `Name` indexes.
pub struct NameText;

pub struct Names {
    text: String,
    ends: Vec<u32>,
    table: InternTable<NameText>,
}

impl Names {
    #[must_use]
    pub fn new() -> Self {
        Self {
            text: String::new(),
            ends: Vec::new(),
            table: InternTable::new(),
        }
    }

    /// The name of a text, the same for the same text.
    ///
    /// # Panics
    ///
    /// When the texts together pass 2^32 bytes.
    pub fn name(&mut self, text: &str) -> Name {
        let hash = hash_text(text);
        if let Some(name) = self.table.find(hash, |name| self.text(name) == text) {
            return name;
        }
        self.text.push_str(text);
        let end = u32::try_from(self.text.len()).expect("the names of a block fit in 2^32 bytes");
        let name = Id::from_index(self.ends.len());
        self.ends.push(end);
        self.table.insert(hash, name);
        name
    }

    #[must_use]
    pub fn text(&self, name: Name) -> &str {
        let index = name.index();
        let start = if index == 0 {
            0
        } else {
            self.ends[index - 1] as usize
        };
        &self.text[start..self.ends[index] as usize]
    }
}

impl Names {
    /// Every text, in the order of the names, and where each ends: what
    /// the names are, read whole.
    #[must_use]
    pub fn written(&self) -> (&str, &[u32]) {
        (&self.text, &self.ends)
    }
}

/// The texts in the order of their names, read back by naming each in
/// that order, which gives each the name it had.
impl crate::OnDisk for Names {
    fn write(&self, out: &mut crate::ByteWriter) {
        out.count(self.ends.len());
        for index in 0..self.ends.len() {
            out.text(self.text(Id::from_index(index)));
        }
    }
    fn read(input: &mut crate::ByteReader<'_>) -> Result<Self, crate::Damaged> {
        let mut names = Names::new();
        for index in 0..input.count()? {
            let text = <String as crate::OnDisk>::read(input)?;
            if names.name(&text).index() != index {
                return Err(crate::Damaged("a name twice among the names of a block"));
            }
        }
        Ok(names)
    }
}

impl Default for Names {
    fn default() -> Self {
        Self::new()
    }
}

fn hash_text(text: &str) -> u64 {
    let mut hasher = WordHasher::default();
    hasher.write(text.as_bytes());
    hasher.finish()
}
