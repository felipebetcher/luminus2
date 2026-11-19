//! The kernel as the measure of the checker (`luminus_checker`,
//! `scratchpad/kernel-on-machine/design.md`, The measure): where the
//! variable `LUMINUS_MEASURE` names a file, each block admitted is
//! admitted by the checker too, and a line says what each said.

use std::io::Write as _;

use luminus_terms::Block;

use crate::oracle::admit::Refused;

/// Writes what the kernel and the checker said of `block`.
pub(crate) fn measure(block: &Block, kernel: Result<(), Refused>) {
    let Some(path) = std::env::var_os("LUMINUS_MEASURE") else {
        return;
    };
    let (checker, described) = luminus_checker::admit_described(block);
    let kernel = match kernel {
        Ok(()) => "admitted".to_owned(),
        Err(refused) => format!(
            "refused {:?} {:?}",
            refused.member.map(|member| member.index()),
            refused.reason
        ),
    };
    let checker = match checker {
        luminus_checker::Verdict::Admitted => "admitted".to_owned(),
        luminus_checker::Verdict::Refused(fault) => {
            format!(
                "refused {:?} {described}",
                fault.member.map(|member| member.index())
            )
        }
        luminus_checker::Verdict::Stopped => format!("stopped {described}"),
    };
    let line = format!("{kernel}\t{checker}\n");
    if let Ok(mut file) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
    {
        let _ = file.write_all(line.as_bytes());
    }
}
