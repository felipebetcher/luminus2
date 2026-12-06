//! The program `luminus`.
//!
//! tidy(costless): the program, which calls `run`

use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let status = luminus_cli::run(&arguments, &mut std::io::stdout(), &mut std::io::stderr());
    ExitCode::from(status)
}
