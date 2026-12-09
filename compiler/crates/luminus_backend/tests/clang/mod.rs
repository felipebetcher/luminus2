//! What clang makes of a program of the code form and of C beside it,
//! and what the program prints.

use luminus_backend::code::Program;
use luminus_backend::llvm::llvm_text;
use luminus_backend::target::triple;
use luminus_target::Target;
use std::path::PathBuf;
use std::process::{Command, Stdio};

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
        std::fs::write(
            &emitted,
            llvm_text(program, target, luminus_backend::llvm::Facts::Written).expect("emitted"),
        )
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
