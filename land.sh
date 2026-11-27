#!/bin/sh
# Lands the branch checked out here on `main`, one landing at a time on this
# machine: it waits for its turn, merges `origin/main`, runs
# `compiler/check.sh` and the closing run once on that commit, and moves
# `main` forward to it. Run it with the tree clean, in the background; it ends
# with what it did or why it did not.
#
# Why a turn: a session that runs the whole tests while another lands runs
# them again on the new `main`, and two whole runs side by side each take half
# as long again. With a turn, each landing runs them once, on the commit that
# lands (the queue of bors, https://graydon2.dreamwidth.org/1597.html: `main`
# only ever holds a commit the tests passed on). The turn is a directory under
# /tmp, made by one `mkdir`; one left by a landing that died is taken after an
# hour.
#
# Before it, run only what is cheap (`scratchpad/foundation/units.md`, Tests,
# at their cost): the whole runs are this script's.
set -u
cd "$(git rev-parse --show-toplevel)" || exit 1
PATH="$HOME/.cargo/bin:$PATH"
turn=/tmp/luminus-landing.turn

if [ -n "$(git status --porcelain)" ]; then
    echo "land: the tree is not clean" >&2
    exit 1
fi

until mkdir "$turn" 2>/dev/null; do
    if [ -n "$(find "$turn" -maxdepth 0 -mmin +60 2>/dev/null)" ]; then
        echo "land: taking a turn left for an hour by $(cat "$turn/holder" 2>/dev/null)" >&2
        rm -rf "$turn"
        continue
    fi
    sleep 15
done
trap 'rm -rf "$turn"' EXIT
trap 'exit 1' INT TERM
echo "$(git rev-parse --abbrev-ref HEAD), since $(date '+%H:%M')" > "$turn/holder"

git fetch -q origin main || exit 1
if ! git merge -q --no-edit origin/main; then
    git merge --abort
    echo "land: origin/main does not merge here. Merge it by hand, commit, and land again." >&2
    exit 1
fi

# What no test reads lands with no run: the tree the tests read is main's.
if git diff --name-only origin/main HEAD | grep -q -E -f .githooks/tested; then
    if ! compiler/check.sh; then
        echo "land: compiler/check.sh failed on $(git rev-parse --short HEAD); nothing landed" >&2
        exit 1
    fi
    if ! (cd compiler && cargo test -q -p luminus_cli --test programs -- tunings=all pairs=all); then
        echo "land: the closing run failed on $(git rev-parse --short HEAD); nothing landed" >&2
        exit 1
    fi
fi

if ! git push -q origin HEAD:main; then
    echo "land: the push to main was refused; nothing landed" >&2
    exit 1
fi
git push -q origin HEAD 2>/dev/null
echo "land: main is at $(git rev-parse --short HEAD)"
