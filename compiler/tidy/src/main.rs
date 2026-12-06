//! The tidy as a command: `cargo run -p luminus_tidy` prints what it
//! refuses and fails where it refused something; with `counts`, it prints
//! the marks it counted, by key and group, as `counts.rs` pins them.
//!
//! Cost: none of its own; `luminus_tidy::check` states it.

use std::path::Path;

fn main() {
    let compiler = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let (refusals, counted) = luminus_tidy::check(&compiler);
    for refusal in &refusals {
        println!("{}: {}", refusal.rule, refusal.found);
    }
    if std::env::args()
        .nth(1)
        .is_some_and(|argument| argument == "counts")
    {
        for ((key, group), count) in &counted {
            println!("(\"{key}\", Group::{group:?}, {count}),");
        }
    }
    let marks: u32 = counted.values().sum();
    println!(
        "the tidy: {marks} marks counted, {} refused",
        refusals.len()
    );
    if !refusals.is_empty() {
        std::process::exit(1);
    }
}
