#!/bin/sh
# The check before a commit, cheapest first; it stops at the first failure.
set -e
cd "$(dirname "$0")"
# One long check at a time on the machine (machine_lock.py).
[ -n "$LUMINUS_MACHINE_LOCK" ] || exec python3 -I machine_lock.py sh "$PWD/check.sh" "$@"
PATH="$HOME/.cargo/bin:$PATH"
sh ../model/rows.sh
cargo fmt --check
cargo clippy -q --all-targets -- -D warnings
cargo test -q -p luminus_cli --test structure
cargo test -q --no-fail-fast
