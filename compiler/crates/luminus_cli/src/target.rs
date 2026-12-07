//! The target of a run, and the module `std.target` the compiler writes
//! for it (`language/library.md`, The target).
//!
//! The target is data of the run as its roots are: the run reads it as
//! the text of one module, which stands where the path `std.target`
//! ends, and no `target.lus` under the root `std` is read. So whatever
//! keys a module by its text, a base or a record, keys it by the target
//! too, and nothing else of the compiler asks which target it is. It is
//! the generated module `builtin` of Zig (`src/Builtin.zig`), which a
//! build writes from its target and reads as a source. Where no target
//! is given, the run is for the machine the compiler was built for, as
//! `rustc` takes the triple it was built with and Go its `runtime.GOOS`:
//! a machine that is no target has none, and a run there names one.
//!
//! Time and space: O(1).

/// A machine a run checks and builds for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Target {
    Arm64Apple,
    X86_64Linux,
}

impl Target {
    /// Every target, in the order of the constructors of `Target` in the
    /// module the compiler writes.
    const ALL: [Self; 2] = [Self::Arm64Apple, Self::X86_64Linux];

    /// The name the command reads it by: `--target arm64-apple`.
    #[must_use]
    fn name(self) -> &'static str {
        match self {
            Self::Arm64Apple => "arm64-apple",
            Self::X86_64Linux => "x86_64-linux",
        }
    }

    /// The target of a name, where it names one.
    #[must_use]
    pub(crate) fn named(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|target| target.name() == name)
    }

    /// The machine the compiler was built for, where it is a target.
    #[must_use]
    pub(crate) fn host() -> Option<Self> {
        if cfg!(all(target_arch = "aarch64", target_vendor = "apple")) {
            Some(Self::Arm64Apple)
        } else if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
            Some(Self::X86_64Linux)
        } else {
            None
        }
    }

    /// The name of its constructor in the module.
    fn constructor(self) -> &'static str {
        match self {
            Self::Arm64Apple => "Arm64Apple",
            Self::X86_64Linux => "X86_64Linux",
        }
    }

    /// The text of the module `std.target` for it.
    #[must_use]
    pub(crate) fn module(self) -> String {
        let constructors: Vec<String> = Self::ALL
            .iter()
            .map(|target| format!("public {}", target.constructor()))
            .collect();
        format!(
            "public Target = free type {{ {} }};\n\npublic target: Target = .{};\n",
            constructors.join(", "),
            self.constructor()
        )
    }
}
