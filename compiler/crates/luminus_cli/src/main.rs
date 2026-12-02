//! The program `luminus`.

// A `match` over an enum names every variant, so a variant added does not
// compile until each reader says what it gives for it.
#![warn(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]

use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let status = luminus_cli::run(&arguments, &mut std::io::stdout(), &mut std::io::stderr());
    ExitCode::from(status)
}
