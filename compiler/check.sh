#!/bin/sh
# Everything, cheapest first, in about five minutes: the rows of the
# model, format, lints and every test. It is for a change whose reach you
# cannot tell (`tests/CLAUDE.md`, Running, says what to run when), and it
# stops at the first failure.
set -e
cd "$(dirname "$0")"
PATH="$HOME/.cargo/bin:$PATH"
sh ../model/rows.sh
cargo fmt --check
cargo run -q -p luminus_tidy
cargo clippy -q --all-targets -- -D warnings
cargo test -q --no-fail-fast
