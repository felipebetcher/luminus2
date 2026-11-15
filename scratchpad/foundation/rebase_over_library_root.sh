#!/bin/sh
# Rebases the branch checked out on origin/main once `tests/std` is gone
# (unit 51a): `library/` is the root of the tests and its one copy.
#
#     sh scratchpad/foundation/rebase_over_library_root.sh
#
# Run it from the root of the repository, with the tree clean. It first
# writes what the branch changed in `tests/std` since it left main, to
# `tests-std-changes.diff` in the root: read it, and make sure each change
# is in `library/` too, since the copy goes and the library is what the
# tests read now; then delete the file. Then it rebases, and at each
# commit whose only conflicts are files of `tests/std` that main deleted,
# it deletes them and goes on; a commit left empty is skipped. A conflict
# anywhere else stops it, as a rebase does. Run twice, it rebases nothing
# the second time.
set -eu

[ -n "${ONTO:-}" ] || git fetch -q origin main
onto=${ONTO:-origin/main}
base=$(git merge-base HEAD "$onto")
git diff "$base" HEAD -- tests/std >tests-std-changes.diff
if [ -s tests-std-changes.diff ]; then
    echo "the branch changed tests/std: tests-std-changes.diff holds it;"
    echo "make sure library/ has each change"
else
    rm tests-std-changes.diff
fi

if git rebase "$onto"; then
    exit 0
fi
while :; do
    conflicts=$(git diff --name-only --diff-filter=U)
    if [ -z "$conflicts" ]; then
        GIT_EDITOR=true git rebase --continue && exit 0 || continue
    fi
    if echo "$conflicts" | grep -qv '^tests/std/'; then
        echo "a conflict outside tests/std stops the rebase:"
        echo "$conflicts"
        exit 1
    fi
    git rm -rq --ignore-unmatch tests/std
    # A commit that changed only tests/std is left empty, and skipped.
    if git diff --cached --quiet; then
        step="--skip"
    else
        step="--continue"
    fi
    if GIT_EDITOR=true git rebase "$step"; then
        exit 0
    fi
done
