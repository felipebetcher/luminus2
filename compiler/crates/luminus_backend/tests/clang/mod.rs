//! What clang makes of a program of the code form and of C beside it,
//! and what the program prints; the integer types of the library and the
//! values at their edges, which the checks of the rows give.

use crate::written::{Written, int};
use luminus_backend::code::Program;
use luminus_backend::llvm::llvm_text;
use luminus_backend::target::triple;
use luminus_copies::{CType, Node};
use luminus_structures::Id;
use luminus_target::Target;
use std::path::PathBuf;
use std::process::{Command, Stdio};

/// An integer type of the library.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Type {
    pub(crate) bytes: u8,
    pub(crate) signed: bool,
}

impl Type {
    pub(crate) fn bits(self) -> u32 {
        u32::from(self.bytes) * 8
    }

    pub(crate) fn lowest(self) -> i128 {
        if self.signed {
            -(1 << (self.bits() - 1))
        } else {
            0
        }
    }

    pub(crate) fn highest(self) -> i128 {
        let bits = if self.signed {
            self.bits() - 1
        } else {
            self.bits()
        };
        (1 << bits) - 1
    }

    pub(crate) fn holds(self, value: i128) -> bool {
        self.lowest() <= value && value <= self.highest()
    }

    pub(crate) fn c(self) -> String {
        format!("{}int{}_t", if self.signed { "" } else { "u" }, self.bits())
    }

    pub(crate) fn c_type(self) -> CType {
        int(self.bytes, self.signed)
    }

    /// The values at the edges of the type.
    pub(crate) fn edges(self) -> Vec<i128> {
        let bits = self.bits();
        let sign = 1i128 << (bits - 1);
        [0, 1, i128::from(bits) - 1, sign - 1, sign, (1 << bits) - 1]
            .into_iter()
            .map(|pattern| {
                if self.signed && pattern >= sign {
                    pattern - (1 << bits)
                } else {
                    pattern
                }
            })
            .collect()
    }
}

pub(crate) fn types() -> Vec<Type> {
    let mut types = Vec::new();
    for bytes in [1, 2, 4, 8] {
        for signed in [false, true] {
            types.push(Type { bytes, signed });
        }
    }
    types
}

/// A number of the copies.
pub(crate) fn integer(written: &mut Written, value: i128) -> Id<Node> {
    let magnitude = value.unsigned_abs();
    let words: Vec<u32> = [magnitude as u32, (magnitude >> 32) as u32]
        .into_iter()
        .take(if magnitude >> 32 == 0 { 1 } else { 2 })
        .collect();
    written.number(value < 0, &words)
}

/// What a program and its C print, `name` its files, on this machine
/// at each level of optimization; on every other target, where
/// `elsewhere`, its text is only built.
pub(crate) fn printed(
    name: &str,
    program: &Program,
    c: &str,
    levels: &[&str],
    elsewhere: bool,
) -> Vec<String> {
    let folder = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
    let source = folder.join(format!("{name}.c"));
    std::fs::write(&source, c).expect("the C is written");
    let mut printed = Vec::new();
    for target in Target::ALL {
        let host = Target::host() == Some(target);
        if !host && !elsewhere {
            continue;
        }
        let emitted = folder.join(format!("{name}.{}.ll", target.name()));
        std::fs::write(&emitted, llvm_text(program, target).expect("emitted"))
            .expect("the text is written");
        for level in levels {
            let mut command = Command::new("clang");
            command
                .arg(format!("--target={}", triple(target)))
                .args([*level, "-Wno-override-module", "-x", "ir"])
                .arg(&emitted)
                .stdin(Stdio::null());
            let output = if host {
                command
                    .args(["-x", "c", "-O0", "-ffp-contract=off"])
                    .arg(&source);
                folder.join(format!("{name}.{}{level}", target.name()))
            } else {
                command.arg("-c");
                folder.join(format!("{name}.{}{level}.o", target.name()))
            };
            let built = command.arg("-o").arg(&output).output().expect("clang runs");
            assert!(
                built.status.success(),
                "clang refused {name} for {} at {level}:\n{}",
                target.name(),
                String::from_utf8_lossy(&built.stderr)
            );
            if host {
                let ran = Command::new(&output).output().expect("the checks run");
                assert!(
                    ran.status.success(),
                    "the checks ended with {:?}",
                    ran.status
                );
                printed.push(String::from_utf8_lossy(&ran.stdout).into_owned());
            }
        }
    }
    printed
}
