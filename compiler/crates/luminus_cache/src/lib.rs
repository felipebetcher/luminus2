//! What a run keeps for the next: bytes on disk, each under the key of
//! everything they were made from, so a later run that would make them
//! from the same reads them instead.
//!
//! A key is the BLAKE3 hash of the parts it is made of, each written
//! with its length so that no two lists of parts write the same bytes.
//! Whoever keeps a value makes its key of all it depends on: a value
//! read under its key is the value it would make, but with the chance of
//! a collision of the hash, below n² / 2^257 for n keys
//! (`scratchpad/proof/disk/README.md`). The bytes are kept with their own
//! hash, which is read back with them: a file damaged on disk is told
//! apart, removed and not read.
//!
//! A value is written to a file of its own beside its place and moved
//! there whole (`rename`), so a reader in another process finds the old
//! file, the new one or none, never a part. Two processes that make the
//! same value write the same bytes, and the second move replaces the
//! first. Each kind of value keeps its most recently used files, up to
//! a number its keeper gives, and removes the rest when it writes.
//!
//! Time: O(the bytes) to hash, write and read a value, and O(the files of
//! its kind) to keep their number.

use std::io;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

/// The key of a value: a hash of all it was made from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Key([u8; 32]);

impl Key {
    /// The key as hexadecimal, as it names a file.
    #[must_use]
    pub fn hex(&self) -> String {
        self.0.iter().map(|byte| format!("{byte:02x}")).collect()
    }
}

/// A key being made of parts.
#[derive(Default)]
pub struct KeyMaker {
    hasher: blake3::Hasher,
}

impl KeyMaker {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// One more part: its length, then its bytes.
    pub fn part(&mut self, bytes: &[u8]) -> &mut Self {
        self.hasher.update(&(bytes.len() as u64).to_le_bytes());
        self.hasher.update(bytes);
        self
    }

    /// One more part, the bytes of a file, read in pieces.
    ///
    /// # Errors
    ///
    /// Where the file cannot be read.
    pub fn file(&mut self, path: &Path) -> io::Result<&mut Self> {
        let length = std::fs::metadata(path)?.len();
        self.hasher.update(&length.to_le_bytes());
        self.hasher.update_reader(std::fs::File::open(path)?)?;
        Ok(self)
    }

    #[must_use]
    pub fn finish(&self) -> Key {
        Key(*self.hasher.finalize().as_bytes())
    }
}

/// The values kept in a directory, each kind in a folder of its own.
pub struct Cache {
    directory: PathBuf,
}

/// The bytes of the hash kept after a value.
const HASH: usize = 32;

impl Cache {
    #[must_use]
    pub fn at(directory: PathBuf) -> Self {
        Self { directory }
    }

    fn path(&self, kind: &str, key: &Key) -> PathBuf {
        self.directory.join(kind).join(key.hex())
    }

    /// The value of a kind kept under a key, where one is, and whole.
    /// A file whose bytes are not those written is removed.
    #[must_use]
    pub fn get(&self, kind: &str, key: &Key) -> Option<Vec<u8>> {
        let path = self.path(kind, key);
        let mut bytes = std::fs::read(&path).ok()?;
        let whole = bytes.len() >= HASH && {
            let (value, hash) = bytes.split_at(bytes.len() - HASH);
            blake3::hash(value).as_bytes() == hash
        };
        if !whole {
            let _ = std::fs::remove_file(&path);
            return None;
        }
        // Read is used: it is kept over the files used less recently.
        let _ = std::fs::File::options()
            .write(true)
            .open(&path)
            .and_then(|file| file.set_modified(SystemTime::now()));
        bytes.truncate(bytes.len() - HASH);
        Some(bytes)
    }

    /// Keeps a value of a kind under a key, and removes the files of the
    /// kind used least recently past the `keep` most recent.
    ///
    /// # Errors
    ///
    /// Where the directory or the file cannot be written.
    pub fn put(&self, kind: &str, key: &Key, value: &[u8], keep: usize) -> io::Result<()> {
        let folder = self.directory.join(kind);
        std::fs::create_dir_all(&folder)?;
        let path = self.path(kind, key);
        let writing = folder.join(format!(".{}.{}", key.hex(), std::process::id()));
        let mut bytes = Vec::with_capacity(value.len() + HASH);
        bytes.extend_from_slice(value);
        bytes.extend_from_slice(blake3::hash(value).as_bytes());
        std::fs::write(&writing, &bytes)?;
        std::fs::rename(&writing, &path)?;
        let mut kept: Vec<(SystemTime, PathBuf)> = std::fs::read_dir(&folder)?
            .flatten()
            .filter(|entry| !entry.file_name().to_string_lossy().starts_with('.'))
            .filter_map(|entry| Some((entry.metadata().ok()?.modified().ok()?, entry.path())))
            .collect();
        kept.sort_by_key(|(used, _)| std::cmp::Reverse(*used));
        for (_, old) in kept.iter().skip(keep) {
            let _ = std::fs::remove_file(old);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_value_is_read_back_and_damage_is_told() {
        let directory =
            std::env::temp_dir().join(format!("luminus_cache_test_{}", std::process::id()));
        let cache = Cache::at(directory.clone());
        let key = KeyMaker::new().part(b"compiler").part(b"library").finish();
        assert_ne!(key, KeyMaker::new().part(b"compilerlibrary").finish());
        cache.put("values", &key, b"the value", 2).unwrap();
        assert_eq!(
            cache.get("values", &key).as_deref(),
            Some(&b"the value"[..])
        );
        let path = cache.path("values", &key);
        let mut bytes = std::fs::read(&path).unwrap();
        bytes[0] ^= 1;
        std::fs::write(&path, bytes).unwrap();
        assert_eq!(cache.get("values", &key), None);
        assert!(!path.exists());
        std::fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn a_kind_keeps_its_most_recent() {
        let directory =
            std::env::temp_dir().join(format!("luminus_cache_keep_{}", std::process::id()));
        let cache = Cache::at(directory.clone());
        let keys: Vec<Key> = (0u8..4)
            .map(|n| KeyMaker::new().part(&[n]).finish())
            .collect();
        for key in &keys {
            cache.put("values", key, b"v", 2).unwrap();
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        let left = keys
            .iter()
            .filter(|key| cache.get("values", key).is_some())
            .count();
        assert_eq!(left, 2);
        std::fs::remove_dir_all(directory).unwrap();
    }
}
