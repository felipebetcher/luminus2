//! The run of the experiment of a second check
//! (`scratchpad/specification/map/recheck.json`): every program of the
//! suite checked once as written, over the base of the library, with
//! what `LUMINUS_RECHECK` names receiving a line for each block that
//! stood (`luminus_cli`, `recheck.rs`). Without it, the run is the check
//! alone, which is what the cost of the second check is read against.
//!
//! ```text
//! LUMINUS_RECHECK=lines.jsonl cargo test -p luminus_cli --test recheck -- [FILTER]...
//! ```
//!
//! The programs `runner::KEPT_OUT` lists are left out but where a filter
//! names them. Each program checked writes `checked NAME` to the standard
//! output, or `panicked NAME: MESSAGE`.

mod runner;

use std::sync::atomic::{AtomicUsize, Ordering};

use luminus_structures::Map;
use runner::{Checked, Program, caught, kept_out, on_large_stack, programs};

fn main() {
    let filters: Vec<String> = std::env::args()
        .skip(1)
        .filter(|a| !a.starts_with('-'))
        .collect();
    let all = programs(&filters);
    let chosen: Vec<(String, std::path::PathBuf)> = all
        .into_iter()
        .filter(|(name, _)| !kept_out(name, &filters))
        .collect();
    std::panic::set_hook(Box::new(|_| {}));
    let workers: usize = std::env::var("RECHECK_WORKERS")
        .ok()
        .and_then(|text| text.parse().ok())
        .unwrap_or(4);
    let next = AtomicUsize::new(0);
    let lines = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let at = next.fetch_add(1, Ordering::SeqCst);
                    let Some((name, path)) = chosen.get(at) else {
                        break;
                    };
                    let said = on_large_stack(|| {
                        caught(|| {
                            let program = Program::new(name, path)?;
                            Checked::once(&program, &Map::default())
                                .map(|checked| checked.report.diagnostics().len())
                        })
                    });
                    let line = match said {
                        Ok(Ok(count)) => format!("checked {name} {count}"),
                        Ok(Err(error)) => format!("unread {name}: {}", error.trim()),
                        Err(panic) => format!("panicked {name}: {panic}"),
                    };
                    lines.lock().expect("no line under a panic").push(line);
                }
            });
        }
    });
    let mut lines = lines.into_inner().expect("no line under a panic");
    lines.sort();
    for line in lines {
        println!("{line}");
    }
}
