# The cache

What a run may keep for the next: bytes under the hash of a question,
on the disk. No crate of the compiler uses it yet. It knows nothing of
the compiler, of a block or of a read:
whoever writes a value says what it cost, and whoever reads one checks
that it still holds. Many values may sit under one key, and the first
whose reads verify is the one used.
