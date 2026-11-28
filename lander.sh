#!/bin/sh
# Lands what the other machines hand over. A session on a machine that does
# not land pushes its branch as `land/<branch>` (`land.sh`); this takes them
# oldest first, checks each out in the checkout it is started in, a worktree
# of its own, and lands it with `land.sh`, in the same turn as the sessions
# of this machine. A branch that does not land is answered at
# `refused/<branch>`: its last commit says why, and `land.sh` on the other
# side prints it.
#
# It runs until it is stopped; with the argument `once` it lands what waits
# and ends. While none runs, a landing from another machine waits, and gives
# up after an hour.
set -u
cd "$(git rev-parse --show-toplevel)" || exit 1
PATH="$HOME/.cargo/bin:$PATH"

if [ "$(git config --get luminus.landing)" != here ]; then
    echo "lander: this machine does not land (git config luminus.landing here)" >&2
    exit 1
fi

while :; do
    git fetch -q --prune origin main '+refs/heads/land/*:refs/remotes/origin/land/*'
    ref=$(git for-each-ref --sort=committerdate --format='%(refname)' refs/remotes/origin/land/ | head -1)
    if [ -z "$ref" ]; then
        [ "${1:-}" = once ] && exit 0
        sleep 20
        continue
    fi
    branch=${ref#refs/remotes/origin/land/}
    tip=$(git rev-parse "$ref")

    # The checkout is this script's own: what an earlier landing left goes.
    git merge --abort 2>/dev/null
    git reset -q --hard
    git clean -q -f -d
    git checkout -q --detach "$tip"
    # The landing is `main`'s, whatever the branch holds of it.
    git show origin/main:land.sh > /tmp/luminus-lander.land.sh
    if said=$(sh /tmp/luminus-lander.land.sh 2>&1); then
        echo "lander: $branch landed; $(echo "$said" | tail -1)"
    else
        echo "lander: $branch refused"
        git merge --abort 2>/dev/null
        git reset -q --hard
        git checkout -q --detach "$tip"
        git commit -q --allow-empty -m "chore(landing): $branch did not land" -m "$(echo "$said" | tail -80)" ||
            { echo "lander: the answer to $branch could not be written" >&2; exit 1; }
        git push -q -f origin "HEAD:refs/heads/refused/$branch"
    fi
    # Only what was taken goes: a branch handed over again meanwhile stays.
    git push -q --force-with-lease="refs/heads/land/$branch:$tip" origin ":refs/heads/land/$branch" 2>/dev/null
done
