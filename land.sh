#!/bin/sh
# Lands the branch checked out here on `main`, one landing at a time: it
# merges `origin/main` and builds, waits for its turn, runs
# `compiler/check.sh` on the commit that lands, and moves `main` forward to
# it. Run it with the tree clean, in the background; it ends with what it did
# or why it did not.
#
# Why a turn: a session that runs the tests while another lands runs them
# again on the new `main`. With a turn, each landing runs them once, on the
# commit that lands (the queue of bors, https://graydon2.dreamwidth.org/1597.html).
# The turn is a directory under /tmp of the one machine that lands, made by
# one `mkdir`; one left by a landing that died is taken after half an hour.
#
# What is in the turn is short, since every session waits behind it: the merge
# and the build are done before it, and the closing run is not in it. The
# closing run (`tests/CLAUDE.md`) runs on `main` after each landing
# (`closing.sh`), and a failure there goes back to the unit that landed. So
# `main` always holds a commit `check.sh` passed, and one the closing run
# passed within the minutes it takes.
#
# The machine that lands is the one whose repository says so
# (`git config luminus.landing here`). On any other machine this script hands
# the branch to that one: it pushes it as `land/<branch>`, and `lander.sh`
# there lands it in the same turn. It then waits for `main` to hold the
# commit, or for `refused/<branch>`, whose last commit says why not.
set -u
cd "$(git rev-parse --show-toplevel)" || exit 1
PATH="$HOME/.cargo/bin:$PATH"
turn=/tmp/luminus-landing.turn

if [ -n "$(git status --porcelain)" ]; then
    echo "land: the tree is not clean" >&2
    exit 1
fi

if [ "$(git config --get luminus.landing)" != here ]; then
    branch=$(git rev-parse --abbrev-ref HEAD)
    head=$(git rev-parse HEAD)
    if [ "$branch" = HEAD ]; then
        echo "land: no branch is checked out" >&2
        exit 1
    fi
    git push -q origin "HEAD:refs/heads/$branch" || { echo "land: the push of $branch was refused" >&2; exit 1; }
    git push -q origin ":refs/heads/refused/$branch" 2>/dev/null
    git push -q -f origin "HEAD:refs/heads/land/$branch" || { echo "land: the push of land/$branch was refused" >&2; exit 1; }
    waited=0
    while :; do
        sleep 15
        waited=$((waited + 15))
        git fetch -q origin main || continue
        if git merge-base --is-ancestor "$head" origin/main; then
            git merge -q --ff-only origin/main
            git push -q origin "HEAD:refs/heads/$branch" 2>/dev/null
            echo "land: main is at $(git rev-parse --short origin/main)"
            exit 0
        fi
        if git fetch -q origin "+refs/heads/refused/$branch:refs/remotes/origin/refused/$branch" 2>/dev/null &&
            git merge-base --is-ancestor "$head" "origin/refused/$branch"; then
            git log -1 --format=%B "origin/refused/$branch" >&2
            git push -q origin ":refs/heads/refused/$branch" 2>/dev/null
            exit 1
        fi
        # Past the longest a landing behind a full queue takes, nothing is
        # landing: the lander is not running.
        if [ "$waited" -ge 3600 ]; then
            echo "land: nothing took land/$branch in an hour; lander.sh is not running on the machine that lands. Nothing landed." >&2
            git push -q origin ":refs/heads/land/$branch" 2>/dev/null
            exit 1
        fi
    done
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

# The programs this branch adds or changes, each with every rewrite and pair.
# `check.sh` holds one check of each kind of meeting; a program new to `main`
# meets, under a rewrite, what landed since its unit last ran it, and three
# landings in two days broke the closing run on `main` that way. A file that
# names no program by itself is a file of a program that is a folder: the
# folders above it are tried, down to the one under its group, and never the
# group alone, which the test would read as a part of many names.
pairs_of_its_programs() {
    for file in $(git diff --name-only --diff-filter=AM origin/main HEAD -- 'tests/*.lus'); do
        name=${file#tests/}
        while [ "${name#*/}" != "$name" ]; do
            said=$(cd compiler && cargo test -q -p luminus_cli --test programs -- net=meetings pairs=all "$name" 2>&1) && break
            if ! echo "$said" | grep -q 'no program under tests/ matches'; then
                echo "land: $name fails the meetings with every pair on $(git rev-parse --short HEAD); nothing landed. Run: cargo test -q -p luminus_cli --test programs -- net=meetings pairs=all $name" >&2
                return 1
            fi
            name=$(dirname "$name")
        done
    done
}

# Before the turn: the merge, the build of every test, which is most of
# what a merge costs, and the pairs of the programs the branch touches.
merged || exit 1
if tested; then
    (cd compiler && cargo test -q --no-run >/dev/null 2>&1 && cargo clippy -q --all-targets -- -D warnings >/dev/null 2>&1)
    pairs_of_its_programs || exit 1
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
