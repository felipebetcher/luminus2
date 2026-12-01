//! The program `luminus`.

use std::process::ExitCode;

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let status = luminus_cli::run(&arguments, &mut std::io::stdout(), &mut std::io::stderr());
    if std::env::var_os("SPIKE_COUNT").is_some() {
        let c: Vec<u64> = luminus_values::SPIKE
            .iter()
            .map(|c| c.load(std::sync::atomic::Ordering::Relaxed))
            .collect();
        eprintln!(
            "SPIKE counts: constructed {} with parameters {} copies: constructor_form {} of_constructor {} writer {}; rigid nodes {}",
            c[0], c[1], c[2], c[3], c[4], c[5]
        );
    }
    ExitCode::from(status)
}
