#!/bin/sh
# The check before a commit, cheapest first; it stops at the first failure.
set -e
cd "$(dirname "$0")"
PATH="$HOME/.cargo/bin:$PATH"
sh ../model/rows.sh
cargo fmt --check
cargo clippy -q --all-targets -- -D warnings
cargo test -q -p luminus_cli --test structure
cargo test -q --no-fail-fast
