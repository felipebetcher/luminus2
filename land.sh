#!/bin/sh
# Lands the branch checked out here on `main`, one landing at a time on this
# machine: it merges `origin/main` and builds, waits for its turn, runs
# `compiler/check.sh` on the commit that lands, and moves `main` forward to
# it. Run it with the tree clean, in the background; it ends with what it did
# or why it did not.
#
# Why a turn: a session that runs the tests while another lands runs them
# again on the new `main`. With a turn, each landing runs them once, on the
# commit that lands (the queue of bors, https://graydon2.dreamwidth.org/1597.html).
# The turn is a directory under /tmp, made by one `mkdir`; one left by a
# landing that died is taken after half an hour.
#
# What is in the turn is short, since every session waits behind it: the merge
# and the build are done before it, and the closing run is not in it. The
# closing run (`tests/CLAUDE.md`) runs on `main` after each landing
# (`closing.sh`), and a failure there goes back to the unit that landed. So
# `main` always holds a commit `check.sh` passed, and one the closing run
# passed within the minutes it takes.
set -u
cd "$(git rev-parse --show-toplevel)" || exit 1
PATH="$HOME/.cargo/bin:$PATH"
turn=/tmp/luminus-landing.turn

if [ -n "$(git status --porcelain)" ]; then
    echo "land: the tree is not clean" >&2
    exit 1
fi

merged() {
    git fetch -q origin main || return 1
    if ! git merge -q --no-edit origin/main; then
        git merge --abort
        echo "land: origin/main does not merge here. Merge it by hand, commit, and land again." >&2
        return 1
    fi
}

tested() {
    git diff --name-only origin/main HEAD | grep -q -E -f .githooks/tested
}

# Before the turn: the merge, and the build of every test, which is most of
# what a merge costs.
merged || exit 1
if tested; then
    (cd compiler && cargo test -q --no-run >/dev/null 2>&1 && cargo clippy -q --all-targets -- -D warnings >/dev/null 2>&1)
fi

until mkdir "$turn" 2>/dev/null; do
    if [ -n "$(find "$turn" -maxdepth 0 -mmin +30 2>/dev/null)" ]; then
        echo "land: taking a turn left for half an hour by $(cat "$turn/holder" 2>/dev/null)" >&2
        rm -rf "$turn"
        continue
    fi
    sleep 10
done
trap 'rm -rf "$turn"' EXIT
trap 'exit 1' INT TERM
echo "$(git rev-parse --abbrev-ref HEAD) at $(pwd), since $(date '+%H:%M')" > "$turn/holder"

# In the turn: `main` may have moved while this waited.
merged || exit 1
if tested; then
    if ! compiler/check.sh; then
        echo "land: compiler/check.sh failed on $(git rev-parse --short HEAD); nothing landed" >&2
        exit 1
    fi
fi

if ! git push -q origin HEAD:main; then
    echo "land: the push to main was refused; nothing landed" >&2
    exit 1
fi
git push -q origin HEAD 2>/dev/null
echo "land: main is at $(git rev-parse --short HEAD)"
