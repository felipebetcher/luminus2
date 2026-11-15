#!/bin/sh
# Asks the queue to land the commit HEAD is at, and ends when the queue has
# answered `landed` or `refused`, printing the answer. `land.py` beside
# this file says what the queue does and what goes over origin.
#
#     sh scratchpad/foundation/ask.sh unit 12, the name of a loop
#
# Run it in the background: its end wakes you. It leaves your tree and your
# branch as they are, so you go on working and committing while it waits.
# The request is the commit HEAD was at when it started. It holds the
# branch on origin until it ends: a push of the branch withdraws the
# request.
#
# While it waits, the queue gives it commits to test: `main` with the work
# ahead of yours and yours. It tests each on this machine, in a tree of its
# own ($HOME/land-test, built in $HOME/land-target), with
# `compiler/check.sh` and the closing run, and tells the queue. The logs
# of the last test are $HOME/land-check.log and $HOME/land-closing.log.
#
# BRANCH names the branch to push, where it is not the one checked out.
set -u

if [ "${1:-}" = --test ]; then
    # The test of what the tree $2 holds. It leaves its process in
    # land-test.pid, and in land-test.status what it gave: 0 where it
    # passes, 1 where `check.sh` fails, 2 where the closing run does.
    echo $$ >"$4/land-test.pid"
    cd "$2" || exit 3
    PATH="$HOME/.cargo/bin:$PATH"
    CARGO_TARGET_DIR=$3
    export CARGO_TARGET_DIR
    if ! compiler/check.sh >"$4/land-check.log" 2>&1; then
        echo 1 >"$4/land-test.status"
    elif ! (cd compiler && cargo test -q -p luminus_cli --test programs -- \
        tunings=all pairs=all) >"$4/land-closing.log" 2>&1; then
        echo 2 >"$4/land-test.status"
    else
        echo 0 >"$4/land-test.status"
    fi
    exit 0
fi

[ $# -gt 0 ] || {
    echo "usage: ask.sh WHAT LANDS" >&2
    exit 2
}
branch=${BRANCH:-$(git rev-parse --abbrev-ref HEAD)}
pause=${PAUSE:-15}
tree=${LAND_TEST:-$HOME/land-test}
target=${LAND_TARGET:-$HOME/land-target}
logs=${LAND_LOGS:-$HOME}
file=$(echo "$branch" | tr / -)
# With a session of its own, a test and what it started stop together.
group=""
command -v setsid >/dev/null && group="setsid -w"

work=$(git rev-parse HEAD) || exit 2
asked=$(git commit-tree "$work^{tree}" -p "$work" -m "land: $*") || exit 2
git push -q -f origin "$asked:refs/heads/$branch" || exit 2
echo "asked: $asked asks for $work on $branch"
# The top of the branch on origin, and the commit last tested.
top=$asked
tested=""

# The second line of the queue's answer to this request; fails where it
# has none yet.
answer() {
    git fetch -q origin "+refs/heads/landing:refs/remotes/origin/landing" 2>/dev/null || return 1
    [ "$(git show "origin/landing:$file" 2>/dev/null | sed -n 1p)" = "$asked" ] || return 1
    git show "origin/landing:$file" | sed -n 2p
}

# try COMMIT: tests it and tells the queue, unless the queue moves on first.
try() {
    git fetch -q origin "+refs/heads/round:refs/remotes/origin/round" || return
    if [ -d "$tree" ]; then
        git -C "$tree" checkout -q --detach "$1" || return
    else
        git worktree add -q --detach "$tree" "$1" || return
    fi
    echo "testing $1"
    rm -f "$logs/land-test.status" "$logs/land-test.pid"
    $group sh "$0" --test "$tree" "$target" "$logs" &
    test=$!
    while [ ! -e "$logs/land-test.status" ] && kill -0 "$test" 2>/dev/null; do
        sleep "$pause"
        now=$(answer) || continue
        [ "$now" = "test: $1" ] && continue
        leader=$(cat "$logs/land-test.pid" 2>/dev/null)
        kill -- "-$leader" 2>/dev/null || kill "$leader" "$test" 2>/dev/null
        wait "$test" 2>/dev/null
        echo "the queue moved on from $1, and its test is stopped"
        return
    done
    wait "$test" 2>/dev/null
    case $(cat "$logs/land-test.status" 2>/dev/null) in
    0) said="tested: $1 passed" ;;
    "")
        said="tested: $1 failed

the test did not end: see $logs/land-check.log and $logs/land-closing.log"
        ;;
    1)
        said="tested: $1 failed

compiler/check.sh fails
$(grep -nE 'FAILED|^error|panicked|rows\.sh' "$logs/land-check.log" | head -30)
$(tail -n 15 "$logs/land-check.log")"
        ;;
    *)
        said="tested: $1 failed

the closing run fails
$(grep -E -A3 '^FAILED' "$logs/land-closing.log" | head -60)
$(grep -E '^(oracle|meetings|programs):' "$logs/land-closing.log")"
        ;;
    esac
    top=$(echo "$said" | git commit-tree "$asked^{tree}" -p "$top" -F -) || exit 2
    git push -q origin "$top:refs/heads/$branch" || {
        echo "$branch moved on origin under the request: the request is gone"
        exit 1
    }
    tested=$1
    echo "$said" | sed -n 1p
}

while :; do
    there=$(git ls-remote origin "refs/heads/$branch" 2>/dev/null | cut -f1)
    if [ -n "$there" ] && [ "$there" != "$top" ]; then
        echo "$branch moved on origin under the request: the request is gone"
        exit 1
    fi
    if now=$(answer); then
        case "$now" in
        "test: $tested") ;;
        "test: "*) try "${now#test: }" ;;
        landed:* | refused:*)
            git show "origin/landing:$file"
            exit 0
            ;;
        esac
    fi
    sleep "$pause"
done
