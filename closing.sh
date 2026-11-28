#!/bin/sh
# Runs the closing run on `main` each time `main` moves, in the checkout it is
# started in, a worktree of its own that it moves to each `main`. It ends, saying which commits, at the
# first `main` the closing run fails on; what it passed is in
# /tmp/luminus-closing.passed, one commit a line. With the argument `once`
# it ends when `main` is checked, in place of waiting for the next landing.
#
# The landing of a unit runs `compiler/check.sh` (`land.sh`), which checks each
# kind of meeting once. The closing run checks every tuning and the meetings
# with every rewrite and pair, about six minutes: too long to hold every
# session's turn, so it follows the landings here. Between two of its runs
# one or a few units land, so a failure names them.
set -u
cd "$(git rev-parse --show-toplevel)" || exit 1
PATH="$HOME/.cargo/bin:$PATH"
passed=/tmp/luminus-closing.passed
last=$(tail -1 "$passed" 2>/dev/null)

while :; do
    git fetch -q origin main
    tip=$(git rev-parse origin/main)
    if [ "$tip" = "$last" ]; then
        [ "${1:-}" = once ] && exit 0
        sleep 30
        continue
    fi
    if [ -n "$last" ] && ! git diff --name-only "$last" "$tip" | grep -q -E -f .githooks/tested; then
        echo "$tip" >> "$passed"
        last=$tip
        continue
    fi
    git checkout -q --detach "$tip" || { echo "closing: this checkout has work of its own" >&2; exit 1; }
    # At the lowest priority and on two fifths of the cores: it follows the
    # landings, and must not slow the sessions at work or whoever sits at
    # the machine.
    if (cd compiler && LUMINUS_THREADS=$(( $(sysctl -n hw.ncpu) * 2 / 5 )) nice -n 19 cargo test -q -p luminus_cli --test programs -- tunings=all pairs=all) > /tmp/luminus-closing.log 2>&1; then
        echo "$tip" >> "$passed"
        last=$tip
    else
        echo "closing: the closing run fails on main at $(git rev-parse --short "$tip")"
        echo "closing: it last passed at $(git rev-parse --short "${last:-$tip}" 2>/dev/null); what landed since:"
        [ -n "$last" ] && git log --first-parent --format='  %h %s' "$last..$tip" | head -20
        grep -a 'FAILED' /tmp/luminus-closing.log | head -20
        exit 1
    fi
done
