//! The targets a run checks and builds for (`language/library.md`, The
//! target): their one list, the name the command reads each by, and the
//! machine the compiler was built for. A check reads the target as the
//! text of `std.target`, written from this list (`luminus_cli`,
//! `target.rs`); what LLVM is told of each is the backend's
//! (`luminus_backend`, `target.rs`). So a check names no crate of the
//! backend, and an edit of the backend changes nothing a check reads.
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
}
