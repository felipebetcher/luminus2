//! The targets a run checks and builds for (`language/compilation.md`,
//! Layout), and the backend's table of what LLVM is told of each: its
//! triple and its data layout, as `clang --target=TRIPLE -S -emit-llvm`
//! writes them. Read from Apple clang 21.0.0 (LLVM 21), whose two
//! strings are upstream LLVM 21's for these triples.
//!
//! Where no target is given, a run is for the machine the compiler was
//! built for, as `rustc` takes the triple it was built with: a machine
//! that is no target has none.
//!
//! Every question here is O(1).

/// A machine a run checks and builds for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Target {
    Arm64Apple,
    X86_64Linux,
}

impl Target {
    /// Every target, in the order of the constructors of `Target` in the
    /// module `std.target`.
    pub const ALL: [Self; 2] = [Self::Arm64Apple, Self::X86_64Linux];

    /// The name the command reads it by: `--target arm64-apple`.
    #[must_use]
    pub fn name(self) -> &'static str {
        match self {
            Self::Arm64Apple => "arm64-apple",
            Self::X86_64Linux => "x86_64-linux",
        }
    }

    /// The target of a name, where it names one.
    #[must_use]
    pub fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|target| target.name() == name)
    }

    /// The machine the compiler was built for, where it is a target.
    #[must_use]
    pub fn host() -> Option<Self> {
        if cfg!(all(target_arch = "aarch64", target_vendor = "apple")) {
            Some(Self::Arm64Apple)
        } else if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
            Some(Self::X86_64Linux)
        } else {
            None
        }
    }

    /// The triple LLVM and `clang` read. The Apple one names no version
    /// of the system: `clang` gives the one it links for.
    #[must_use]
    pub fn triple(self) -> &'static str {
        match self {
            Self::Arm64Apple => "arm64-apple-macosx",
            Self::X86_64Linux => "x86_64-unknown-linux-gnu",
        }
    }

    /// The data layout LLVM reads: the sizes and alignments of its types,
    /// and the mangling of its symbols.
    pub(crate) fn data_layout(self) -> &'static str {
        match self {
            Self::Arm64Apple => {
                "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
            }
            Self::X86_64Linux => {
                "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
            }
        }
    }
}
