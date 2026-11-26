//! Values written as bytes and read back as the same values, for what a
//! run keeps for the next (`luminus_cache`).
//!
//! A value is its parts in order, each by its own writing: an integer
//! in its bytes, little end first; a sequence its count and then each
//! item; an enum the position of its variant and then its fields.
//! Nothing is written of a type's name or its fields' names, so a value
//! is read back by the same code that wrote it, and whoever keeps the
//! bytes keys them by that code (`luminus_cache`). A map is written in
//! the order of its entries and read back by inserting them in that
//! order, so its order, which answers may follow, is the one written
//! (`map.rs`).
//!
//! A reading that runs past the end of the bytes, or finds a part no
//! writing gives, says so (`Damaged`) and gives no value.
//!
//! `#[derive(OnDisk)]` writes the two functions of a structure or an
//! enum (`luminus_rule`). What holds shared values by identity, such as
//! a frozen block and the blocks it imports, is written by hand where
//! the table of those values is known.
//!
//! Time: O(the bytes) to write and to read, and for a map O(1) expected
//! for each entry.

use std::hash::Hash;
use std::num::{NonZeroU32, NonZeroU64};
use std::sync::{Arc, Mutex};

use crate::{Id, Map, Set, Table};

/// Bytes being written.
#[derive(Default)]
pub struct ByteWriter {
    bytes: Vec<u8>,
}

impl ByteWriter {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn bytes(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(bytes);
    }

    /// A count of things, which reads back as a `usize`.
    pub fn count(&mut self, count: usize) {
        (count as u64).write(self);
    }

    /// A text, which reads back as a `String`.
    pub fn text(&mut self, text: &str) {
        self.count(text.len());
        self.bytes(text.as_bytes());
    }

    /// Items in order, which read back as a `Vec`.
    pub fn items<T: OnDisk>(&mut self, items: &[T]) {
        self.count(items.len());
        for item in items {
            item.write(self);
        }
    }

    /// The bytes written.
    #[must_use]
    pub fn finish(self) -> Vec<u8> {
        self.bytes
    }
}

/// Bytes being read, from the start.
pub struct ByteReader<'b> {
    bytes: &'b [u8],
    at: usize,
}

/// Why bytes could not be read back as a value: they end too soon, or a
/// part is one no writing gives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Damaged(pub &'static str);

impl std::fmt::Display for Damaged {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "damaged: {}", self.0)
    }
}

impl<'b> ByteReader<'b> {
    #[must_use]
    pub fn new(bytes: &'b [u8]) -> Self {
        Self { bytes, at: 0 }
    }

    /// The next `length` bytes.
    ///
    /// # Errors
    ///
    /// Where fewer are left.
    pub fn bytes(&mut self, length: usize) -> Result<&'b [u8], Damaged> {
        let end = self
            .at
            .checked_add(length)
            .filter(|end| *end <= self.bytes.len())
            .ok_or(Damaged("the bytes end too soon"))?;
        let bytes = &self.bytes[self.at..end];
        self.at = end;
        Ok(bytes)
    }

    /// A count written by `ByteWriter::count`. A count is of things that
    /// each take at least a byte, so one past the bytes left is damage,
    /// and no reading reserves more than the bytes hold.
    ///
    /// # Errors
    ///
    /// Where the bytes end, or the count passes what is left.
    pub fn count(&mut self) -> Result<usize, Damaged> {
        let count = u64::read(self)?;
        usize::try_from(count)
            .ok()
            .filter(|count| *count <= self.bytes.len() - self.at)
            .ok_or(Damaged("a count passes the bytes left"))
    }

    /// Whether every byte was read.
    #[must_use]
    pub fn is_done(&self) -> bool {
        self.at == self.bytes.len()
    }
}

/// A value written as bytes and read back as the same value.
pub trait OnDisk: Sized {
    fn write(&self, out: &mut ByteWriter);

    /// # Errors
    ///
    /// Where the bytes are not what `write` gives.
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged>;
}

macro_rules! integers {
    ($($integer:ty),*) => {$(
        impl OnDisk for $integer {
            fn write(&self, out: &mut ByteWriter) {
                out.bytes(&self.to_le_bytes());
            }
            fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
                let bytes = input.bytes(size_of::<$integer>())?;
                Ok(<$integer>::from_le_bytes(bytes.try_into().expect("the width of the integer")))
            }
        }
    )*};
}

integers!(u8, u16, u32, u64, u128, i8, i16, i32, i64, i128);

impl OnDisk for usize {
    fn write(&self, out: &mut ByteWriter) {
        (*self as u64).write(out);
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        usize::try_from(u64::read(input)?).map_err(|_| Damaged("a usize too wide"))
    }
}

impl OnDisk for bool {
    fn write(&self, out: &mut ByteWriter) {
        u8::from(*self).write(out);
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        match u8::read(input)? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(Damaged("a bool neither 0 nor 1")),
        }
    }
}

impl OnDisk for () {
    fn write(&self, _: &mut ByteWriter) {}
    fn read(_: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        Ok(())
    }
}

impl OnDisk for NonZeroU32 {
    fn write(&self, out: &mut ByteWriter) {
        self.get().write(out);
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        NonZeroU32::new(u32::read(input)?).ok_or(Damaged("a zero where none may be"))
    }
}

impl OnDisk for NonZeroU64 {
    fn write(&self, out: &mut ByteWriter) {
        self.get().write(out);
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        NonZeroU64::new(u64::read(input)?).ok_or(Damaged("a zero where none may be"))
    }
}

impl OnDisk for String {
    fn write(&self, out: &mut ByteWriter) {
        out.text(self);
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        let length = input.count()?;
        let bytes = input.bytes(length)?;
        String::from_utf8(bytes.to_vec()).map_err(|_| Damaged("a text not in UTF-8"))
    }
}

impl OnDisk for Arc<str> {
    fn write(&self, out: &mut ByteWriter) {
        out.text(self);
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        Ok(Arc::from(String::read(input)?))
    }
}

/// A text the program holds for its whole run, such as the template of a
/// message, is read back as one held once for the process: each text is
/// made static the first time it is read, and found again after.
impl OnDisk for &'static str {
    fn write(&self, out: &mut ByteWriter) {
        out.text(self);
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        static HELD: Mutex<Option<Map<&'static str, ()>>> = Mutex::new(None);
        let text = String::read(input)?;
        let mut held = HELD
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let held = held.get_or_insert_with(Map::default);
        if let Some((found, ())) = held.get_key_value(text.as_str()) {
            return Ok(found);
        }
        let text: &'static str = Box::leak(text.into_boxed_str());
        held.insert(text, ());
        Ok(text)
    }
}

impl<T: OnDisk> OnDisk for Option<T> {
    fn write(&self, out: &mut ByteWriter) {
        match self {
            None => 0u8.write(out),
            Some(value) => {
                1u8.write(out);
                value.write(out);
            }
        }
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        match u8::read(input)? {
            0 => Ok(None),
            1 => Ok(Some(T::read(input)?)),
            _ => Err(Damaged("an option neither none nor some")),
        }
    }
}

impl<T: OnDisk> OnDisk for Vec<T> {
    fn write(&self, out: &mut ByteWriter) {
        out.items(self);
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        let count = input.count()?;
        let mut items = Vec::with_capacity(count);
        for _ in 0..count {
            items.push(T::read(input)?);
        }
        Ok(items)
    }
}

impl<T: OnDisk> OnDisk for Box<[T]> {
    fn write(&self, out: &mut ByteWriter) {
        out.items(self);
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        Ok(Vec::read(input)?.into_boxed_slice())
    }
}

impl<T: OnDisk> OnDisk for Arc<[T]> {
    fn write(&self, out: &mut ByteWriter) {
        out.items(self);
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        Ok(Arc::from(Vec::read(input)?))
    }
}

impl<T: OnDisk, const N: usize> OnDisk for [T; N] {
    fn write(&self, out: &mut ByteWriter) {
        for item in self {
            item.write(out);
        }
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        let mut items = Vec::with_capacity(N);
        for _ in 0..N {
            items.push(T::read(input)?);
        }
        Ok(items
            .try_into()
            .unwrap_or_else(|_| unreachable!("N items were read")))
    }
}

impl<T> OnDisk for Id<T> {
    fn write(&self, out: &mut ByteWriter) {
        self.word().write(out);
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        Id::from_word(u32::read(input)?).ok_or(Damaged("an id of zero"))
    }
}

impl<T: OnDisk> OnDisk for Table<T> {
    fn write(&self, out: &mut ByteWriter) {
        out.count(self.len());
        for index in 0..self.len() {
            self[Id::from_index(index)].write(out);
        }
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        let mut table = Table::new();
        for _ in 0..input.count()? {
            table.push(T::read(input)?);
        }
        Ok(table)
    }
}

impl<K: OnDisk + Hash + Eq, V: OnDisk> OnDisk for Map<K, V> {
    fn write(&self, out: &mut ByteWriter) {
        out.count(self.len());
        for (key, value) in self {
            key.write(out);
            value.write(out);
        }
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        let count = input.count()?;
        let mut map = Map::with_capacity(count);
        for _ in 0..count {
            let key = K::read(input)?;
            if map.insert(key, V::read(input)?).is_some() {
                return Err(Damaged("a key twice in a map"));
            }
        }
        Ok(map)
    }
}

impl<K: OnDisk + Hash + Eq> OnDisk for Set<K> {
    fn write(&self, out: &mut ByteWriter) {
        out.count(self.len());
        for key in self.iter() {
            key.write(out);
        }
    }
    fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
        let count = input.count()?;
        let mut set = Set::with_capacity(count);
        for _ in 0..count {
            if !set.insert(K::read(input)?) {
                return Err(Damaged("a key twice in a set"));
            }
        }
        Ok(set)
    }
}

macro_rules! tuples {
    ($(($($part:ident $index:tt),*)),*) => {$(
        impl<$($part: OnDisk),*> OnDisk for ($($part,)*) {
            fn write(&self, out: &mut ByteWriter) {
                $(self.$index.write(out);)*
            }
            fn read(input: &mut ByteReader<'_>) -> Result<Self, Damaged> {
                Ok(($($part::read(input)?,)*))
            }
        }
    )*};
}

tuples!((A 0, B 1), (A 0, B 1, C 2), (A 0, B 1, C 2, D 3), (A 0, B 1, C 2, D 3, E 4));

#[cfg(test)]
mod tests {
    use super::*;

    fn again<T: OnDisk>(value: &T) -> T {
        let mut out = ByteWriter::new();
        value.write(&mut out);
        let bytes = out.finish();
        let mut input = ByteReader::new(&bytes);
        let read = T::read(&mut input).expect("read back");
        assert!(input.is_done());
        read
    }

    #[test]
    fn a_map_reads_back_in_its_order() {
        let mut map: Map<u32, String> = Map::default();
        for key in [5u32, 1, 9, 3] {
            map.insert(key, key.to_string());
        }
        map.remove(&1);
        let read = again(&map);
        let order =
            |map: &Map<u32, String>| map.iter().map(|(k, v)| (*k, v.clone())).collect::<Vec<_>>();
        assert_eq!(order(&map), order(&read));
    }

    #[test]
    fn bytes_cut_short_are_damaged() {
        let mut out = ByteWriter::new();
        vec![1u32, 2, 3].write(&mut out);
        let bytes = out.finish();
        let mut input = ByteReader::new(&bytes[..bytes.len() - 1]);
        assert!(Vec::<u32>::read(&mut input).is_err());
    }

    #[test]
    fn a_static_text_is_held_once() {
        let first: &'static str = again(&"a template");
        let second: &'static str = again(&"a template");
        assert!(std::ptr::eq(first, second));
    }
}
