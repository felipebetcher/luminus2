# Decided alone

The user asked the work to go on without them, and for any decision that
is a matter of judgement to be taken, written here, and kept on this
branch (`explore/decided-alone`), so that it is simple to undo. Each
entry says what was decided, the options, why, and the commits that
carry it. Work that is not a matter of judgement lands on the branches
of its round as usual.

## Decisions

### The global allocator is a module of our own

**Decided.** Every binary and test of the compiler allocates through
`luminus_structures/src/allocator.rs`. It is a cache of free small
blocks for each thread over the system allocator: blocks of up to 1 KiB
in 64 classes of 16 bytes, at most 1 MiB kept by a thread, the rest
given back. Every block is the system's, of the size of its class. So a
block freed on another thread than the one that took it is an ordinary
block there, and the system takes it back from any thread.

**Options.**
- *The system allocator* (before). Threads of one process slow each
  other down in its small path and its `free`.
- *mimalloc* (crate `mimalloc` 0.1.52, mimalloc v3). It is widely used,
  gives memory back to the system, and handles frees from another thread
  by giving each block back to the thread that owns its page. It brings
  5 crates (`mimalloc`, `libmimalloc-sys`, `cc`, `shlex`,
  `find-msvc-tools`): about 24,000 lines of C in every binary, about
  16,800 lines of Rust run at build time, and a C compiler for every
  build.
- *Our own* (this). About 200 lines, `unsafe` in one file listed by the
  structure test, with its safety argument at the top.

**Evidence.** All three were built in the profile `cargo test` builds,
the same day, and run interleaved, 3 runs each. Other sessions kept the
load of this 10-core Mac (4 fast cores, 6 slow) at 4 to 30, so wall
times vary. The counts of `/usr/bin/time -l` (instructions retired,
cycles) vary far less, and say the same. *Threads* is the number the
run was given: `file` is `luminus check` of `tests/tokens/meetings.lus`,
`files` is `luminus check tests` (`in_order` over its modules),
`tokens` the net of programs over `tests/tokens` and `nets` the three
nets over every program (`in_parallel`).

| Work | Threads | System | Ours | mimalloc |
|---|---|---|---|---|
| Instructions, `file` | any | 25.6–25.7 G | 22.4 G | 22.1–22.2 G |
| Instructions, `nets` | 10 | 2,617 G | 2,452 G | 2,430 G |
| Cycles, `file` | 1 | 5.6–5.7 G | 5.1–5.2 G | 5.1–5.2 G |
| Cycles, `file` | 2 | 6.1–6.3 G | 5.1 G | 5.2 G |
| Cycles, `tokens` | 1 | 65.6–65.7 G | 61.1–63.4 G | 61.8–64.8 G |
| Cycles, `tokens` | 2 | 70.2–81.5 G | 61.4–61.6 G | 61.6–62.0 G |
| Cycles, `tokens` | 10 | 76.0–76.8 G | 65.6–66.0 G | 65.9–66.0 G |
| Cycles, `nets` | 10 | 700–713 G | 635–657 G | 641–668 G |
| Seconds, `file` | 1 | 1.30–1.32 | 1.19–1.21 | 1.20–1.22 |
| Seconds, `file` | 10 | 1.04–1.05 | 0.89–0.96 | 0.93–1.45 |
| Seconds, `files` | 1 | 5.88–6.94 | 4.79–5.47 | 4.73–5.25 |
| Seconds, `tokens` | 2 | 9.67–17.11 | 8.67–8.69 | 8.71–8.76 |
| Seconds, `tokens` | 10 | 7.93–8.16 | 7.17–7.26 | 7.24–7.34 |
| Seconds, `nets` | 10 | 36.9–45.4 | 33.5–47.0 | 33.9–50.3 |
| Peak memory, `file` | 10 | 44–47 MB | 45–46 MB | 63–67 MB |
| Peak memory, `files` | 10 | 552–575 MB | 529–584 MB | 909–954 MB |
| Peak memory, `nets` | 10 | 2.19–2.21 GB | 2.13–2.22 GB | 3.32–3.46 GB |

- The same work on 2 threads costs the system allocator 7–24% more
  cycles than on 1. Ours and mimalloc cost none more.
- Both cut 6–13% of the instructions.
- Ours and mimalloc are equal in speed, within the noise. mimalloc runs
  about 1% fewer instructions, and ours about 1% fewer cycles where
  threads run at once.
- mimalloc holds 40–65% more memory at its peak. Ours holds what the
  system holds.

**Why.** Ours is as fast as mimalloc, holds no more memory than the
system allocator, and brings no outside code: no C compiled into every
binary and no C compiler for the build (`CLAUDE.md`, as few outside
libraries as the work allows). What it must be trusted for is small. A
block is always the system's, so a free from another thread needs no
protocol of its own, which is the risk the design named. mimalloc would
be the better choice where it is faster or needed, as for large blocks
or memory given back to the system while a thread runs. Neither shows
here.

**What remains.**
- A thread keeps up to 1 MiB of free blocks until it ends. Threads of a
  run are few and end with it, so this is at most about 10 MiB beside
  what the run holds.
- Blocks over 1 KiB, and every block a list cannot serve, still go to
  the system, and so contend there. The counts above show what is left
  is small on today's work.
- The work of other sessions on the machine kept the wall times noisy.
  The counts are what the decision stands on.

**To undo.** Drop `mod allocator;` from `luminus_structures/src/lib.rs`
and the file, its test and its rows in `luminus_cli/tests/structure.rs`.
For mimalloc, add the crate to `luminus_structures` and write
`#[global_allocator] static ALLOCATOR: mimalloc::MiMalloc =
mimalloc::MiMalloc;` there.

**Measured once more**, on the committed allocator against the system
allocator, interleaved, 3 runs each, the load at 5 to 19:

| Work | Threads | Before, seconds | After, seconds | Cycles, before | Cycles, after |
|---|---|---|---|---|---|
| `file` | 1 | 1.31–1.36 | 1.18–1.36 | 5.6–5.7 G | 5.1–5.2 G |
| `file` | 2 | 1.04–1.05 | 0.86–0.89 | 6.2–6.3 G | 5.1–5.2 G |
| `file` | 10 | 1.02–1.10 | 0.88–0.90 | 6.1–6.3 G | 5.1–5.2 G |
| `tokens` | 1 | 15.01–22.73 | 13.95–14.19 | 65.6–72.7 G | 61.0–61.2 G |
| `tokens` | 2 | 9.59–9.87 | 8.63–8.68 | 70.0–71.8 G | 61.1–61.5 G |
| `tokens` | 10 | 7.97–8.12 | 7.18–7.35 | 76.1–77.2 G | 65.5–65.9 G |
| `nets` | 10 | 36.8–37.6 | 33.2–34.9 | 700–701 G | 636–641 G |

`luminus check` of one file is 14% faster by default and 10% on one
thread; the nets are 9% faster. On 2 threads the same work takes the
same cycles as on 1, where the system allocator took 7–13% more.

**Commits.** `f393dbbe` feat(structures): every binary allocates
through a cache of free blocks for each thread. This entry is the
commit after it.
