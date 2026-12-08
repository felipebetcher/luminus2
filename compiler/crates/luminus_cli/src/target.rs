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
//! The targets and what LLVM is told of each are the backend's
//! (`luminus_backend`, `target.rs`); this writes the module.
//!
//! Time and space: O(1).

use luminus_backend::Target;

/// The name of the constructor of a target in the module.
fn constructor(target: Target) -> &'static str {
    match target {
        Target::Arm64Apple => "Arm64Apple",
        Target::X86_64Linux => "X86_64Linux",
    }
}

/// The text of the module `std.target` for a target.
#[must_use]
pub(crate) fn module(target: Target) -> String {
    let constructors: Vec<String> = Target::ALL
        .iter()
        .map(|&each| format!("public {}", constructor(each)))
        .collect();
    format!(
        "public Target = free type {{ {} }};\n\npublic target: Target = .{};\n",
        constructors.join(", "),
        constructor(target)
    )
}
