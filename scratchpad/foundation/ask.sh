#!/bin/sh
# Tests the commit HEAD is at and asks the queue to land it, and ends when
# the work has landed or was refused, printing which. `land.py` beside this
# file says what the queue does and what goes over origin.
#
#     sh scratchpad/foundation/ask.sh unit 12, the name of a loop
#
# Run it in the background: its end wakes you. It leaves your tree and your
# branch as they are, so you go on working and committing while it runs.
# Every test runs on this machine, in a tree of its own ($HOME/land-test,
# built in $HOME/land-target). The logs of the last test are
# $HOME/land-check.log and $HOME/land-closing.log.
#
# 1. It rebases the commit on the top of the stack in that tree
#    (`origin/round`: `main` with the requests ahead of this one) and runs
#    `compiler/check.sh` on it, the cheap check, which takes minutes.
#    Where it does not rebase or does not pass, it ends there: nothing was
#    asked, and no other session waited on it.
# 2. It pushes the request, which names the commit the work stands on.
# 3. The queue gives it the commit of its place: `main` with the work of
#    the requests ahead of it and this one. It tests that and tells the
#    queue, again where the queue stacks the requests anew. The test of a
#    place is the closing run, after `check.sh` where the place holds
#    more than what step 1 checked. So the closing run, which is most of
#    a landing, runs once and not twice.
#
# Where the work conflicts with `main` or with a request ahead, rebase
# the branch itself on the top of the stack, with
#
#     sh scratchpad/foundation/ask.sh --stand
#
# resolve, and ask again: the work is then tested beside the requests it
# conflicts with, without waiting for them to land. Under the work it
# leaves an empty commit, `stand: ...`, which marks where the work begins:
# what is under it belongs to other requests, and lands with them or not
# at all. A branch the queue refused for a conflict asks before it tests:
# it skips `check.sh` in step 1, so that what asks meanwhile does not
# pass ahead of it again.
#
# It holds the branch on origin until it ends: a push of the branch
# withdraws the request. BRANCH names the branch to push, where it is not
# the one checked out.
set -u

if [ "${1:-}" = --test ]; then
    # The test of what the tree $2 holds: $5 says which part, `check`,
    # `closing` or `both`. It leaves its process in land-test.pid, and in
    # land-test.status what it gave: 0 where it passes, 1 where `check.sh`
    # fails, 2 where the closing run does.
    echo $$ >"$4/land-test.pid"
    cd "$2" || exit 3
    PATH="$HOME/.cargo/bin:$PATH"
    CARGO_TARGET_DIR=$3
    export CARGO_TARGET_DIR
    if [ "$5" != closing ] && ! compiler/check.sh >"$4/land-check.log" 2>&1; then
        echo 1 >"$4/land-test.status"
    elif [ "$5" != check ] && ! (cd compiler && cargo test -q -p luminus_cli --test programs -- \
        tunings=all pairs=all) >"$4/land-closing.log" 2>&1; then
        echo 2 >"$4/land-test.status"
    else
        echo 0 >"$4/land-test.status"
    fi
    exit 0
fi

[ $# -gt 0 ] || {
    echo "usage: ask.sh WHAT LANDS, or ask.sh --stand" >&2
    exit 2
}
branch=${BRANCH:-$(git rev-parse --abbrev-ref HEAD)}
pause=${PAUSE:-15}
file=$(echo "$branch" | tr / -)

# Where a request of this branch waits in the stack, takes it back and
# waits for the stack to be built without it: work rebased on a stack that
# holds an earlier copy of itself would be dropped as already there.
withdraw() {
    git fetch -q origin "+refs/heads/landing:refs/remotes/origin/landing" 2>/dev/null || return 0
    place=$(git show "origin/landing:$file" 2>/dev/null | sed -n 2p)
    case "$place" in
    "test: "*) place=${place#test: } ;;
    *) return 0 ;;
    esac
    git fetch -q origin "+refs/heads/round:refs/remotes/origin/round" 2>/dev/null
    git merge-base --is-ancestor "$place" origin/round 2>/dev/null || return 0
    echo "a request of $branch is in the stack: it is withdrawn"
    git push -q -f origin "HEAD:refs/heads/$branch" || return 1
    turns=0
    while git merge-base --is-ancestor "$place" origin/round 2>/dev/null; do
        turns=$((turns + 1))
        [ "$turns" -le 40 ] || {
            echo "the stack still holds the request that was withdrawn" >&2
            return 1
        }
        sleep "$pause"
        git fetch -q origin "+refs/heads/round:refs/remotes/origin/round" 2>/dev/null
    done
}

# The top of the stack: `main` with the requests that wait, which the
# queue keeps in `round`. Where none waits, `main`.
top_of_stack() {
    git fetch -q origin "+refs/heads/main:refs/remotes/origin/main" || return 1
    git fetch -q origin "+refs/heads/round:refs/remotes/origin/round" 2>/dev/null
    if git rev-parse -q --verify origin/round >/dev/null &&
        ! git merge-base --is-ancestor origin/round origin/main; then
        git rev-parse origin/round
    else
        git rev-parse origin/main
    fi
}

# base_of COMMIT: the commit its work stands on: the last `stand:` commit
# under it, or where it left `main`.
base_of() {
    marker=$(git rev-list -1 --grep='^stand: ' "$1" ^origin/main 2>/dev/null)
    if [ -n "$marker" ]; then
        echo "$marker"
    else
        git merge-base "$1" origin/main
    fi
}

if [ "$1" = --stand ]; then
    [ -z "$(git status --porcelain --untracked-files=no)" ] || {
        echo "commit what is in work first" >&2
        exit 2
    }
    withdraw || exit 2
    onto=$(top_of_stack) || exit 2
    base=$(base_of HEAD) || exit 2
    if [ "$base" = "$onto" ] || [ "$(git rev-parse -q --verify "$base^")" = "$onto" ]; then
        echo "$branch stands on $onto already"
        exit 0
    fi
    under=$onto
    if [ "$onto" != "$(git rev-parse origin/main)" ]; then
        under=$(git commit-tree "$onto^{tree}" -p "$onto" -m "stand: $branch on $onto") || exit 2
    fi
    if git rebase --onto "$under" "$base"; then
        echo "$branch stands on $onto"
        exit 0
    fi
    echo "resolve the conflicts and run git rebase --continue, then ask"
    exit 1
fi
tree=${LAND_TEST:-$HOME/land-test}
target=${LAND_TARGET:-$HOME/land-target}
logs=${LAND_LOGS:-$HOME}
# With a session of its own, a test and what it started stop together.
group=""
command -v setsid >/dev/null && group="setsid -w"

# The second line of the queue's answer to the request; fails where it has
# none yet.
answer() {
    git fetch -q origin "+refs/heads/landing:refs/remotes/origin/landing" 2>/dev/null || return 1
    [ "$(git show "origin/landing:$file" 2>/dev/null | sed -n 1p)" = "$asked" ] || return 1
    git show "origin/landing:$file" | sed -n 2p
}

# hold COMMIT: the tree holds the commit.
hold() {
    if [ -d "$tree" ]; then
        git -C "$tree" rebase --abort >/dev/null 2>&1
        git -C "$tree" checkout -q --detach "$1"
    else
        git worktree add -q --detach "$tree" "$1"
    fi
}

# try COMMIT [LINE]: runs the part `part` names of the test of what the
# tree holds, which is COMMIT, and leaves in `said` what it gave, as the
# queue reads it. With LINE, it stops and fails as soon as the queue's
# answer is no longer LINE.
try() {
    echo "testing $1 ($part)"
    rm -f "$logs/land-test.status" "$logs/land-test.pid"
    $group sh "$0" --test "$tree" "$target" "$logs" "$part" &
    test=$!
    while [ ! -e "$logs/land-test.status" ] && kill -0 "$test" 2>/dev/null; do
        sleep "$pause"
        [ $# -gt 1 ] || continue
        now=$(answer) || continue
        [ "$now" = "$2" ] && continue
        leader=$(cat "$logs/land-test.pid" 2>/dev/null)
        kill -- "-$leader" 2>/dev/null || kill "$leader" "$test" 2>/dev/null
        wait "$test" 2>/dev/null
        echo "the queue moved on from $1, and its test is stopped"
        return 1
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
    echo "$said" | sed -n 1p
}

# tell: what the last test gave goes on top of the branch on origin.
tell() {
    top=$(echo "$said" | git commit-tree "$asked^{tree}" -p "$top" -F -) || exit 2
    git push -q origin "$top:refs/heads/$branch" || {
        echo "$branch moved on origin under the request: the request is gone"
        exit 1
    }
}

# 1. The work on the top of the stack.
work=$(git rev-parse HEAD) || exit 2
withdraw || exit 2
onto=$(top_of_stack) || exit 2
base=$(base_of "$work") || exit 2
hold "$work" || exit 2
if ! git -C "$tree" rebase -q --onto "$onto" "$base" >/dev/null 2>&1; then
    echo "refused here, nothing was asked: $work does not rebase on $onto, the top of the stack"
    echo "conflicts: $(git -C "$tree" diff --name-only --diff-filter=U | tr '\n' ' ')"
    echo "sh scratchpad/foundation/ask.sh --stand rebases this branch there: resolve, and ask again"
    git -C "$tree" rebase --abort >/dev/null 2>&1
    exit 1
fi
mine=$(git -C "$tree" rev-parse HEAD)
asked=$(printf 'land: %s\n\nbase: %s\n' "$*" "$onto" |
    git commit-tree "$mine^{tree}" -p "$mine" -F -) || exit 2
git fetch -q origin "+refs/heads/landing:refs/remotes/origin/landing" 2>/dev/null
# The tree `check.sh` passed on, where it ran.
checked=""
case $(git show "origin/landing:$file" 2>/dev/null | sed -n 2p) in
"refused: it does not rebase"*)
    echo "the queue refused $branch for a conflict: it asks before it tests"
    ;;
*)
    part=check
    try "$mine"
    case "$said" in
    *" passed") ;;
    *)
        echo "refused here, nothing was asked: compiler/check.sh fails on $work over $onto"
        echo "$said" | sed 1,2d
        echo "the log: $logs/land-check.log"
        exit 1
        ;;
    esac
    checked=$(git rev-parse "$mine^{tree}")
    ;;
esac
# 2. The request.
top=$asked
tested=""
git push -q -f origin "$top:refs/heads/$branch" || exit 2
echo "asked: $asked asks for $mine on $branch"

# 3. The places the queue gives.
while :; do
    there=$(git ls-remote origin "refs/heads/$branch" 2>/dev/null | cut -f1)
    if [ -n "$there" ] && [ "$there" != "$top" ]; then
        echo "$branch moved on origin under the request: the request is gone"
        exit 1
    fi
    if now=$(answer); then
        case "$now" in
        "test: $tested") ;;
        "test: "*)
            place=${now#test: }
            if git fetch -q origin "+refs/heads/round:refs/remotes/origin/round" &&
                hold "$place"; then
                # `check.sh` again only where the place holds more than
                # what it passed on.
                part=both
                [ "$(git rev-parse "$place^{tree}")" = "$checked" ] && part=closing
            else
                sleep "$pause"
                continue
            fi
            if try "$place" "$now"; then
                tell
                tested=$place
            fi
            ;;
        landed:* | refused:*)
            git show "origin/landing:$file"
            exit 0
            ;;
        esac
    fi
    sleep "$pause"
done
