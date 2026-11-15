#!/bin/sh
# The queue that lands the work of a unit on `main`, one at a time, so that
# `main` always passes: Rust's bors, and the rule it is named for ("keep a
# branch that always passes its tests, by testing what will be the branch
# before it is").
#
# A session asks by pushing its branch with an empty commit on top whose
# subject starts with `land:`. The queue takes the commit under it, rebases
# it on `main`, runs `compiler/check.sh` and the closing run on the result,
# and moves `main` to it. It answers in the branch `landing` of origin, in a
# file named as the branch with `-` for `/`: the first line is the commit
# that asked, the rest says `landed` or `refused` and why. A refusal is the
# session's to fix: a conflict in the rebase, or the run that failed.
#
# It runs on the Mac, where `main` is checked out in $MAIN and other
# sessions commit on it: `main` moves by a fast-forward there, which leaves
# what they have in work alone, and is pushed.
#
# Where `main` moved while a run went on, only by paths no test reads, the
# work is rebased again and lands on the run it had. Otherwise it runs
# again.
#
# Time of one landing: the closing run, about five minutes on the Mac.
set -u
MAIN=${MAIN:-$HOME/dev/luminus2}
LAND=${LAND:-$HOME/dev/luminus2-wt/land}
STATE=${STATE:-$HOME/dev/luminus2-wt/queue}
PATH="$HOME/.cargo/bin:$PATH"
# The paths a test or `check.sh` reads. Of `model/`, only the rows and the
# script that reads them: a proof that moves reruns nothing.
READ='^(compiler|tests|library)/|^model/(README\.md|rows\.sh)$|^rust-toolchain'

mkdir -p "$STATE"
touch "$STATE/done"
[ -d "$LAND" ] || git -C "$MAIN" worktree add -q --detach "$LAND" main
if [ ! -d "$STATE/answers" ]; then
    if git -C "$MAIN" rev-parse -q --verify origin/landing >/dev/null; then
        git -C "$MAIN" worktree add -q -B landing "$STATE/answers" origin/landing
    else
        git -C "$MAIN" worktree add -q --orphan -b landing "$STATE/answers"
    fi
fi

say() { echo "$(date '+%H:%M:%S') $*" >>"$STATE/log"; }

# answer BRANCH ASKED TEXT...: the file of the branch, committed and pushed.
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
    ) >>"$STATE/log" 2>&1
    say "$branch: $1"
}

# land BRANCH ASKED: one request, to its answer.
land() {
    branch=$1
    asked=$2
    say "$branch: taken at $asked"
    cd "$LAND" || return
    git rebase --abort >/dev/null 2>&1
    if ! git checkout -q --detach "$asked^" 2>>"$STATE/log"; then
        answer "$branch" "$asked" "refused: the commit under the request is not there"
        return
    fi
    ran=""
    tries=0
    while :; do
        base=$(git -C "$MAIN" rev-parse main)
        if ! git rebase -q "$base" >/dev/null 2>&1; then
            files=$(git diff --name-only --diff-filter=U | tr '\n' ' ')
            git rebase --abort >/dev/null 2>&1
            answer "$branch" "$asked" \
                "refused: it does not rebase on main at $base" \
                "conflicts: $files"
            return
        fi
        if [ -z "$ran" ] ||
            git -C "$MAIN" diff --name-only "$ran" "$base" | grep -qE "$READ"; then
            if ! compiler/check.sh >"$STATE/check.log" 2>&1; then
                answer "$branch" "$asked" \
                    "refused: compiler/check.sh fails on it over main at $base" \
                    "$(grep -nE 'FAILED|^error|panicked|rows\.sh' "$STATE/check.log" | head -30)" \
                    "$(tail -n 15 "$STATE/check.log")"
                return
            fi
            if ! (cd compiler && cargo test -q -p luminus_cli --test programs -- \
                tunings=all pairs=all) >"$STATE/closing.log" 2>&1; then
                answer "$branch" "$asked" \
                    "refused: the closing run fails on it over main at $base" \
                    "$(grep -E -A3 '^FAILED' "$STATE/closing.log" | head -60)" \
                    "$(grep -E '^(oracle|meetings|programs):' "$STATE/closing.log")"
                return
            fi
            ran=$base
        fi
        head=$(git rev-parse HEAD)
        if [ "$(git -C "$MAIN" rev-parse main)" = "$base" ]; then
            if git -C "$MAIN" merge -q --ff-only "$head" >>"$STATE/log" 2>&1; then
                git -C "$MAIN" push -q origin main >>"$STATE/log" 2>&1
                answer "$branch" "$asked" "landed: main is $head"
                return
            fi
            # A file in work in $MAIN is one the unit changes: wait for it.
            tries=$((tries + 1))
            if [ "$tries" -gt 20 ]; then
                answer "$branch" "$asked" \
                    "refused: main could not move to it, a file it changes is in work in the main tree" \
                    "$(git -C "$MAIN" status -s | grep -v '^??' | head -20)"
                return
            fi
            sleep 30
        fi
    done
}

say "the queue starts"
while :; do
    git -C "$MAIN" fetch -q --prune origin >>"$STATE/log" 2>&1
    git -C "$MAIN" for-each-ref \
        --format='%(refname:short) %(objectname) %(contents:subject)' \
        refs/remotes/origin/unit >"$STATE/asked"
    while read -r ref asked subject; do
        case "$subject" in
        land:*) ;;
        *) continue ;;
        esac
        grep -q "$asked" "$STATE/done" && continue
        land "${ref#origin/}" "$asked"
        echo "$asked" >>"$STATE/done"
    done <"$STATE/asked"
    sleep 30
done
