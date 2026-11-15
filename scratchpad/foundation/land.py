#!/usr/bin/env python3
"""The queue that lands the work of the units on `main`, so that `main`
always passes: every state `main` takes was tested before it was `main`.

It is Zuul's gate (OpenStack): the queue only orders, and each session
tests on its own machine, all at once. The queue keeps a stack of the
requests that wait, each rebased on the one before it, the first on
`main`. Each session tests the commit of its own place in the stack, which
is `main` with the work of everyone ahead of it and its own. A place that
passes lands, with every place under it. A place that fails with the one
under it passed is the one at fault: it is refused, and what was above it
is stacked again without it.

The queue runs on the Mac and runs git alone: no build and no test.

What goes over origin:

- The branch `round` is the top of the stack: `main` with every request
  that waits, or `main` where none does.
- A session asks with `ask.sh` beside this file. It rebases its work on
  `round`, checks it on its machine, and asks only where that passes. It
  then pushes its branch with an empty commit on top whose subject starts
  with `land:` and whose body names the commit the work stands on,
  `base: COMMIT`: the work of the request is what lies between the two.
- The queue answers in the branch `landing`, in a file named as the branch
  with `-` for `/`. The first line is the commit that asked. The second is
  `test: COMMIT` (test that commit and say), `landed: main is COMMIT`, or
  `refused: ...` with the reason under it.
- A session says what a test gave with an empty commit on top of its
  request: `tested: COMMIT passed` or `tested: COMMIT failed`, with the
  lines of the failure as its body.

So a request with none ahead of it lands on the test it came with, and
the stack tests only what a session could not test alone: its work with
the work of others.

A request that does not rebase on the top of the stack is refused at
once, with the files in conflict: its session rebases on `round`, where
the requests it conflicts with are, and asks again, so it tests beside
them and does not wait for them to land. Where a request ahead of it is
refused later, its work is rebased without that request's, since the
queue takes only what lies above its base.

`main` is checked out in $MAIN, where other sessions commit documents on
it. A test of a commit stands for another commit as long as the two differ
only by paths no test reads.

A rebase gives the same commit each time it is done, so a queue that
starts again builds the stack the sessions are testing.

Cost of a turn of the loop: one fetch, and a few git commands for each
branch of a unit on origin.
"""

import os
import re
import subprocess
import time
import traceback

HOME = os.path.expanduser("~")
MAIN = os.environ.get("MAIN", HOME + "/dev/luminus2")
LAND = os.environ.get("LAND", HOME + "/dev/luminus2-wt/land")
STATE = os.environ.get("STATE", HOME + "/dev/luminus2-wt/queue")
ANSWERS = STATE + "/answers"
# Seconds between two looks at origin.
PAUSE = int(os.environ.get("PAUSE", "15"))
# Seconds the request at the bottom of the stack may take to say what its
# test gave, before the queue takes its session for gone.
PATIENCE = int(os.environ.get("PATIENCE", "2700"))
# The paths a test or `check.sh` reads, which the commit hook also keeps
# off a commit made on `main` by hand.
with open(MAIN + "/.githooks/tested") as tested:
    READ = re.compile(tested.read().strip())


def git(where, *arguments):
    """Runs git in `where`; the result has `returncode` and `stdout`."""
    return subprocess.run(
        ["git", "-C", where, *arguments], capture_output=True, text=True
    )


def read(where, *arguments):
    """What git prints, stripped; a failure of git is a failure of the turn."""
    result = git(where, *arguments)
    if result.returncode:
        raise RuntimeError(f"git {' '.join(arguments)}: {result.stderr.strip()}")
    return result.stdout.strip()


def say(text):
    with open(STATE + "/log", "a") as log:
        log.write(time.strftime("%H:%M:%S ") + text + "\n")


def lines_of(path):
    if not os.path.exists(path):
        return []
    with open(path) as file:
        return file.read().split()


class Request:
    """A branch whose top asks to land: `asked` is the commit that asks,
    `base` the commit its work stands on, or None where it is whatever
    `main` does not hold, and `results` what its session said of each
    commit it tested."""

    def __init__(self, branch, asked, base, date, results):
        self.branch = branch
        self.asked = asked
        self.base = base
        self.date = date
        self.results = results


class Place:
    """A request in the stack: `commit` is its work rebased on the place
    under it, `alone` whether a test of the work stands for it, and
    `since` when it was given that commit."""

    def __init__(self, request):
        self.branch = request.branch
        self.asked = request.asked
        self.base = request.base
        self.commit = None
        self.alone = False
        self.since = time.time()


class Queue:
    def __init__(self):
        os.makedirs(STATE, exist_ok=True)
        # The requests answered for good.
        self.settled = set(lines_of(STATE + "/done"))
        self.stack = []
        # The answers of this turn, by file, written and pushed at its end.
        self.answers = {}
        self.round = None
        if not os.path.isdir(LAND):
            read(MAIN, "worktree", "add", "-q", "--detach", LAND, "main")
        if not os.path.isdir(ANSWERS):
            if git(MAIN, "rev-parse", "-q", "--verify", "origin/landing").returncode:
                read(MAIN, "worktree", "add", "-q", "--orphan", "-b", "landing", ANSWERS)
            else:
                read(MAIN, "worktree", "add", "-q", "-B", "landing", ANSWERS, "origin/landing")

    def main(self):
        return read(MAIN, "rev-parse", "main")

    def top(self):
        return self.stack[-1].commit if self.stack else self.main()

    # What origin holds.

    def requests(self):
        found = {}
        refs = read(
            MAIN, "for-each-ref", "--format=%(refname:short) %(objectname)",
            "refs/remotes/origin/unit",
        )
        for line in refs.splitlines():
            ref, commit = line.split()
            results = {}
            while True:
                subject, _, body = read(MAIN, "log", "-1", "--format=%s%n%b", commit).partition("\n")
                words = subject.split()
                if len(words) == 3 and words[0] == "tested:":
                    results.setdefault(words[1], (words[2] == "passed", body.strip()))
                    commit = read(MAIN, "rev-parse", commit + "^")
                else:
                    break
            if subject.startswith("land:") and commit not in self.settled:
                date = int(read(MAIN, "log", "-1", "--format=%ct", commit))
                branch = ref[len("origin/"):]
                found[branch] = Request(branch, commit, self.base(commit, body), date, results)
        return found

    def base(self, asked, body):
        """The commit the work of a request stands on: the one it names
        where that is under it, or the last commit `ask.sh --stand` made
        under it, which marks where a session rebased on the stack."""
        named = re.search(r"^base: ([0-9a-f]{40})$", body, re.MULTILINE)
        if named and not git(MAIN, "merge-base", "--is-ancestor", named.group(1), asked).returncode:
            return named.group(1)
        marker = git(MAIN, "rev-list", "-1", "--grep=^stand: ", asked, "^main")
        return marker.stdout.strip() or None

    # Answers.

    def answer(self, place, *lines):
        self.answers[place.branch.replace("/", "-")] = "\n".join([place.asked, *lines]) + "\n"

    def settle(self, place, *lines):
        self.answer(place, *lines)
        self.settled.add(place.asked)
        with open(STATE + "/done", "a") as done:
            done.write(place.asked + "\n")
        say(f"{place.branch}: {lines[0]}")

    def publish(self):
        if self.round != self.top():
            read(MAIN, "push", "-q", "-f", "origin", self.top() + ":refs/heads/round")
            self.round = self.top()
        for place in self.stack:
            self.answer(place, f"test: {place.commit}")
        for file, text in self.answers.items():
            path = os.path.join(ANSWERS, file)
            old = open(path).read() if os.path.exists(path) else None
            if old != text:
                with open(path, "w") as out:
                    out.write(text)
                read(ANSWERS, "add", file)
        self.answers = {}
        if read(ANSWERS, "status", "--porcelain"):
            read(ANSWERS, "commit", "-q", "-m", "landing")
        here = git(ANSWERS, "rev-parse", "-q", "--verify", "HEAD").stdout.strip()
        there = git(MAIN, "rev-parse", "-q", "--verify", "origin/landing").stdout.strip()
        if here and here != there:
            read(ANSWERS, "push", "-q", "origin", "landing")

    # The stack.

    def rebase(self, work, onto, base=None):
        """`work` rebased on `onto`, only what lies above `base` where one
        is given: its commit, or None and the files in conflict."""
        git(LAND, "rebase", "--abort")
        read(LAND, "checkout", "-q", "--detach", work)
        # The date of the commits it makes is the date of the work, so the
        # same rebase gives the same commit.
        date = read(MAIN, "log", "-1", "--format=%cI", work)
        where = ["--onto", onto, base] if base else [onto]
        done = subprocess.run(
            ["git", "-C", LAND, "rebase", "-q", *where],
            capture_output=True, env={**os.environ, "GIT_COMMITTER_DATE": date},
        )
        if done.returncode == 0:
            return read(LAND, "rev-parse", "HEAD"), ""
        files = read(LAND, "diff", "--name-only", "--diff-filter=U").split()
        git(LAND, "rebase", "--abort")
        return None, " ".join(files)

    def put(self, place, onto):
        """Gives the place its commit on `onto`; where the work does not
        rebase there, the files in conflict."""
        work = place.asked + "^"
        commit, files = self.rebase(work, onto, place.base)
        if commit and commit != place.commit:
            place.commit = commit
            place.alone = self.stands_for(work, commit)
            place.since = time.time()
        return "" if commit else files or "?"

    def stands_for(self, one, other):
        """Whether a test of `one` is a test of `other`."""
        differ = read(MAIN, "diff", "--name-only", one, other).splitlines()
        return not any(READ.search(path) for path in differ)

    def stack_again(self, keep, rest):
        """The stack is `keep` and, above it, each of `rest` that still
        rebases there. One that does not is a request again, which the
        turn refuses for its conflict."""
        self.stack = list(keep)
        for place in rest:
            if not self.put(place, self.top()):
                self.stack.append(place)

    def leave(self, requests):
        """A place whose request is gone from origin leaves the stack."""
        while True:
            gone = [
                index for index, place in enumerate(self.stack)
                if place.branch not in requests or requests[place.branch].asked != place.asked
            ]
            if not gone:
                return
            place = self.stack[gone[0]]
            say(f"{place.branch}: its request is gone, and what is above it is stacked again")
            self.stack_again(self.stack[:gone[0]], self.stack[gone[0] + 1:])

    def land(self, count):
        """Moves `main` to the place `count - 1` of the stack. False where
        it could not, for now."""
        tested = self.stack[count - 1].commit
        commit, _ = self.rebase(tested, self.main())
        if commit is None or not self.stands_for(tested, commit):
            say("main moved by what a test reads: the stack is built again on it")
            self.stack_again([], self.stack)
            return False
        if git(MAIN, "merge", "-q", "--ff-only", commit).returncode:
            # A file in work in $MAIN is one the stack changes: wait for it.
            return False
        pushed = git(MAIN, "push", "-q", "origin", "main")
        if pushed.returncode:
            say(f"main is at {commit} here and its push failed: {pushed.stderr.strip()}")
        for place in self.stack[:count]:
            self.settle(place, f"landed: main is {commit}")
        del self.stack[:count]
        return True

    def result(self, request, place):
        """What the session said of the place: whether it passed, and the
        lines of a failure."""
        said = request.results.get(place.commit)
        if said is None and place.alone:
            said = request.results.get(read(MAIN, "rev-parse", place.asked + "^"))
        return said

    def settle_results(self, requests):
        while self.stack:
            results = [self.result(requests[place.branch], place) for place in self.stack]
            passed = [index for index, result in enumerate(results) if result and result[0]]
            if passed:
                if not self.land(passed[-1] + 1):
                    return
                continue
            bottom = self.stack[0]
            if results[0]:
                self.settle(bottom, "refused: its test fails, over main and nothing else", results[0][1])
            elif time.time() - bottom.since > PATIENCE:
                self.settle(bottom, f"refused: no result came for the test of {bottom.commit}")
            else:
                return
            self.stack_again([], self.stack[1:])

    def enter(self, requests):
        placed = {place.branch for place in self.stack}
        waiting = [
            request for request in requests.values()
            if request.branch not in placed and request.asked not in self.settled
        ]
        waiting.sort(key=lambda request: request.date)
        for request in waiting:
            place = Place(request)
            if git(MAIN, "rev-parse", "-q", "--verify", request.asked + "^").returncode:
                self.settle(place, "refused: the commit under the request is not there")
                continue
            files = self.put(place, self.top())
            if not files:
                self.stack.append(place)
                say(f"{place.branch}: place {len(self.stack)} of the stack, {place.commit}")
            elif self.stack:
                ahead = " ".join(other.branch for other in self.stack)
                self.settle(
                    place,
                    f"refused: it does not rebase on the stack as it stands ({ahead})",
                    f"conflicts: {files}",
                    "they are in origin/round: `sh scratchpad/foundation/ask.sh --stand` "
                    "rebases your branch there; resolve, and ask again",
                )
            else:
                self.settle(
                    place,
                    f"refused: it does not rebase on main at {self.main()}",
                    f"conflicts: {files}",
                )

    def turn(self):
        fetched = git(MAIN, "fetch", "-q", "--prune", "origin")
        if fetched.returncode:
            raise RuntimeError(f"fetch: {fetched.stderr.strip()}")
        requests = self.requests()
        self.leave(requests)
        self.settle_results(requests)
        self.enter(requests)
        # A request that came with the test of its place lands in the turn
        # it enters.
        self.settle_results(requests)
        self.publish()


if __name__ == "__main__":
    queue = Queue()
    say("the queue starts")
    while True:
        try:
            queue.turn()
        except Exception:
            say("a turn failed:\n" + traceback.format_exc())
        time.sleep(PAUSE)
