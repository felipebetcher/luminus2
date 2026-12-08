//! What LLVM is told of each target: its triple and its data layout, as
//! `clang --target=TRIPLE -S -emit-llvm` writes them. Read from Apple
//! clang 21.0.0 (LLVM 21), whose two strings are upstream LLVM 21's for
//! these triples. The targets themselves are `luminus_target`'s.
//!
//! Every question here is O(1).

use luminus_target::Target;

/// The triple LLVM and `clang` read. The Apple one names no version of
/// the system: `clang` gives the one it links for.
#[must_use]
pub fn triple(target: Target) -> &'static str {
    match target {
        Target::Arm64Apple => "arm64-apple-macosx",
        Target::X86_64Linux => "x86_64-unknown-linux-gnu",
    }
}

/// The data layout LLVM reads: the sizes and alignments of its types,
/// and the mangling of its symbols.
pub(crate) fn data_layout(target: Target) -> &'static str {
    match target {
        Target::Arm64Apple => {
            "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
        }
        Target::X86_64Linux => {
            "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
        }
    }
}
