#!/bin/sh
# The queue that lands the work of the units on `main`, so that `main`
# always passes: Rust's bors, and the rule it is named for ("keep a branch
# that always passes its tests, by testing what will be the branch before
# it is"), with its batches.
#
# A session asks by pushing its branch with an empty commit on top whose
# subject starts with `land:`. A round takes every request that waits: the
# commit under each is rebased on the one before it, the first on `main`;
# `compiler/check.sh` and the closing run go once, over the last; and
# `main` moves to it. So a round costs one run however many it lands.
#
# The queue answers in the branch `landing` of origin, in a file named as
# the branch with `-` for `/`: the first line is the commit that asked, the
# rest says `landed` or `refused` and why.
#
# - A request that does not rebase on `main` is refused, with the files in
#   conflict. Its branch goes first in the round after it asks again, so no
#   branch is refused twice in a row for what landed ahead of it.
# - One that rebases on `main` and not on a request ahead of it waits for
#   the next round, with no answer.
# - Where the run of a round of several fails, the next rounds take one
#   request each, in the same order, until one is refused. A round of one
#   that fails is refused with the lines of the failure.
#
# It runs on the Mac, where `main` is checked out in $MAIN and other
# sessions commit on it: `main` moves by a fast-forward there, which leaves
# what they have in work alone, and is pushed.
#
# Where `main` moved while a run went on, only by paths no test reads, the
# round is rebased again and lands on the run it had. Otherwise it runs
# again.
#
# Time of a round: the two runs, five to eleven minutes on the Mac.
set -u
MAIN=${MAIN:-$HOME/dev/luminus2}
LAND=${LAND:-$HOME/dev/luminus2-wt/land}
STATE=${STATE:-$HOME/dev/luminus2-wt/queue}
# Seconds between two looks at origin when nothing waits.
PAUSE=${PAUSE:-30}
PATH="$HOME/.cargo/bin:$PATH"
# The paths a test or `check.sh` reads. Of `model/`, only the rows and the
# script that reads them: a proof that moves reruns nothing.
READ='^(compiler|tests|library)/|^model/(README\.md|rows\.sh)$|^rust-toolchain'

mkdir -p "$STATE"
# done: the requests answered. first: the branches refused for a conflict,
# which go first when they ask again.
touch "$STATE/done" "$STATE/first"
[ -d "$LAND" ] || git -C "$MAIN" worktree add -q --detach "$LAND" main
if [ ! -d "$STATE/answers" ]; then
    if git -C "$MAIN" rev-parse -q --verify origin/landing >/dev/null; then
        git -C "$MAIN" worktree add -q -B landing "$STATE/answers" origin/landing
    else
        git -C "$MAIN" worktree add -q --orphan -b landing "$STATE/answers"
    fi
fi

say() { echo "$(date '+%H:%M:%S') $*" >>"$STATE/log"; }

# answer BRANCH ASKED TEXT...: the file of the branch, committed and pushed,
# and the request is not taken again.
answer() {
    branch=$1
    asked=$2
    shift 2
    file=$(echo "$branch" | tr / -)
    {
        echo "$asked"
        for line in "$@"; do echo "$line"; done
    } >"$STATE/answers/$file"
    (
        cd "$STATE/answers" &&
            git add "$file" &&
            git commit -q -m "landing: $branch" &&
            git push -q origin landing
    ) >>"$STATE/log" 2>&1 </dev/null
    echo "$asked" >>"$STATE/done"
    say "$branch: $(echo "$1" | head -n 1)"
}

goes_first() { grep -qx "$1" "$STATE/first" || echo "$1" >>"$STATE/first"; }
goes_in_turn() {
    grep -vx "$1" "$STATE/first" >"$STATE/first.new"
    mv "$STATE/first.new" "$STATE/first"
}

# The requests that wait, a line each, `BRANCH ASKED`, in the order a round
# takes them: the branches of `first`, then the oldest request.
waiting() {
    git -C "$MAIN" for-each-ref --sort=committerdate \
        --format='%(refname:short) %(objectname) %(contents:subject)' \
        refs/remotes/origin/unit |
        while read -r ref asked subject; do
            case "$subject" in
            land:*) ;;
            *) continue ;;
            esac
            grep -q "$asked" "$STATE/done" && continue
            branch=${ref#origin/}
            if grep -qx "$branch" "$STATE/first"; then
                echo "0 $branch $asked"
            else
                echo "1 $branch $asked"
            fi
        done | sort -s -k1,1 | cut -d' ' -f2-
}

# run BASE: `check.sh` and the closing run over what $LAND holds. Where one
# fails, its lines are in $STATE/failure.
run() {
    if ! compiler/check.sh >"$STATE/check.log" 2>&1 </dev/null; then
        {
            echo "refused: compiler/check.sh fails on it over main at $1"
            grep -nE 'FAILED|^error|panicked|rows\.sh' "$STATE/check.log" | head -30
            tail -n 15 "$STATE/check.log"
        } >"$STATE/failure"
        return 1
    fi
    if ! (cd compiler && cargo test -q -p luminus_cli --test programs -- \
        tunings=all pairs=all) >"$STATE/closing.log" 2>&1 </dev/null; then
        {
            echo "refused: the closing run fails on it over main at $1"
            grep -E -A3 '^FAILED' "$STATE/closing.log" | head -60
            grep -E '^(oracle|meetings|programs):' "$STATE/closing.log"
        } >"$STATE/failure"
        return 1
    fi
}

# One round over $STATE/waiting. It sets `single`, the number of rounds
# after it that take one request each.
round() {
    cd "$LAND" || return
    git rebase --abort >/dev/null 2>&1
    base=$(git -C "$MAIN" rev-parse main)
    tip=$base
    : >"$STATE/batch"
    while read -r branch asked; do
        if ! git checkout -q --detach "$asked^" 2>>"$STATE/log" </dev/null; then
            answer "$branch" "$asked" "refused: the commit under the request is not there"
            continue
        fi
        if git rebase -q "$tip" >/dev/null 2>&1 </dev/null; then
            tip=$(git rev-parse HEAD)
            echo "$branch $asked" >>"$STATE/batch"
            continue
        fi
        files=$(git diff --name-only --diff-filter=U | tr '\n' ' ')
        git rebase --abort >/dev/null 2>&1
        if [ "$tip" != "$base" ]; then
            git checkout -q --detach "$asked^" </dev/null
            if git rebase -q "$base" >/dev/null 2>&1 </dev/null; then
                say "$branch: it waits a round, it does not rebase on what is ahead of it"
                continue
            fi
            files=$(git diff --name-only --diff-filter=U | tr '\n' ' ')
            git rebase --abort >/dev/null 2>&1
        fi
        answer "$branch" "$asked" \
            "refused: it does not rebase on main at $base" \
            "conflicts: $files"
        goes_first "$branch"
    done <"$STATE/waiting"

    count=$(wc -l <"$STATE/batch" | tr -d ' ')
    [ "$count" -gt 0 ] || return
    git checkout -q --detach "$tip" </dev/null
    say "a round of $count: $(cut -d' ' -f1 "$STATE/batch" | tr '\n' ' ')"
    ran=""
    tries=0
    while :; do
        if [ -z "$ran" ] ||
            git -C "$MAIN" diff --name-only "$ran" "$base" | grep -qE "$READ"; then
            if ! run "$base"; then
                if [ "$count" -eq 1 ]; then
                    read -r branch asked <"$STATE/batch"
                    answer "$branch" "$asked" "$(cat "$STATE/failure")"
                    goes_in_turn "$branch"
                    single=0
                else
                    say "the round fails, and its requests are taken one at a time: $(head -n 1 "$STATE/failure")"
                    single=$count
                fi
                return
            fi
            ran=$base
        fi
        now=$(git -C "$MAIN" rev-parse main)
        if [ "$now" != "$base" ]; then
            base=$now
            if ! git rebase -q "$base" >/dev/null 2>&1 </dev/null; then
                git rebase --abort >/dev/null 2>&1
                say "main moved under the round and the round does not rebase on it: taken again"
                return
            fi
            continue
        fi
        head=$(git rev-parse HEAD)
        if git -C "$MAIN" merge -q --ff-only "$head" >>"$STATE/log" 2>&1; then
            git -C "$MAIN" push -q origin main >>"$STATE/log" 2>&1
            while read -r branch asked; do
                answer "$branch" "$asked" "landed: main is $head"
                goes_in_turn "$branch"
            done <"$STATE/batch"
            return
        fi
        # A file in work in $MAIN is one the round changes: wait for it.
        tries=$((tries + 1))
        if [ "$tries" -gt 20 ]; then
            work=$(git -C "$MAIN" status -s | grep -v '^??' | head -20)
            while read -r branch asked; do
                answer "$branch" "$asked" \
                    "refused: main could not move to it, a file the round changes is in work in the main tree" \
                    "$work"
            done <"$STATE/batch"
            return
        fi
        sleep "$PAUSE"
    done
}

say "the queue starts"
single=0
while :; do
    git -C "$MAIN" fetch -q --prune origin >>"$STATE/log" 2>&1
    waiting >"$STATE/waiting"
    if [ "$single" -gt 0 ]; then
        head -n 1 "$STATE/waiting" >"$STATE/waiting.one"
        mv "$STATE/waiting.one" "$STATE/waiting"
        single=$((single - 1))
    fi
    if [ -s "$STATE/waiting" ]; then
        round
    else
        sleep "$PAUSE"
    fi
done
