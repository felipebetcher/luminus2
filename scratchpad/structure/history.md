# The fixes since 11-29, read by their diffs

What broke in the compiler between the end of the old faults file
(`32d53532b`, 11-29 18:28) and `5720a014a` (12-05), and which rule of
`conventions.md` would have refused it at compile time. Every count can
be repeated with `python3 scratchpad/structure/history.py` from the root
of the repository. It reads the table at the end of this file and git,
and runs in under a minute.

## Bottom line

- 187 fixes, read by their diffs: 184 commits whose subject says `fix`,
  and 3 more labelled `refactor` or `feat` that hold one. 177 are
  defects of the compiler. 7 are of the library, 2 close a missing part
  of the language, and 1 fixes nothing.
- The rules of `conventions.md`, with their mechanisms built, would
  have refused 4 of the 187 at compile time. All 4 are rule 1, the
  opaque `Value`, and all 4 are the readers its section already names.
  No other rule refused one. The ranking of `conventions.md` is right
  about its first rule. For the rest, this window holds no evidence for
  it or against it: the defects of the window are of other kinds.
- The defects are of four kinds the inventory has no rule for. 47 are a
  rule written for the programs at hand. 40 are a second reader of
  something one place decides (a1, a2, a3). 26 are a wait handled wrong,
  of which rule 1 refuses 4. 17 are an answer that follows the order
  the work was done in.
- Two rules nobody wrote stand out. "Every wait has a keeper": 8 fixes
  were a wait passed up where no one takes it up, found as LUS9003 at
  the end of a statement. "The checker reads what is spent and what is
  live from the count": 7 fixes held a token twice or dropped one, and
  8 fixes changed the search's own index of the count
  (`path_index.rs`).
- The common thread of what no rule covers: the checker keeps its own
  copy of what the rules or the count decide (a reading of a hole, an
  index of what was spent, the tokens a loop carries, the order of
  events), and the copy drifts. What found them was the refusals at run
  time: 31 of the commit messages name LUS9003, LUS7001, `PartDropped`
  or `Misplaced`.
- SZZ places 168 of the 177: 117 changed a line written in the window,
  and 53 a line written by a fix of the window. It agrees with my reading on 4 of the
  6 fixes where I named the commit that made the defect.
- Fixes concentrate in `luminus_writer` (3.6 per thousand lines) and
  `luminus_checker_tokens` (3.2, 55 fix commits), and in files that are
  thin interfaces: `luminus_count/logged.rs` (25 per thousand lines),
  `luminus_count/for_rules.rs`, `luminus_conversion/for_rules.rs`.
- Of the pairs of files that change together, three do not name each
  other. `luminus_checker/writes.rs` and `luminus_count/replay.rs`: the
  checker writes events whose meaning the replay gives, and the three
  commits that changed both were fixes. `luminus_checker/local.rs` and
  `measure.rs`: each restates the rules' end of a member.
  `luminus_checker_asking/token_requests.rs` and
  `luminus_checker_tokens/called.rs`: two functions named
  `holds_unknown` that answer differently on a proof. All three have a
  confidence under 50%, weak by the measures of the literature.

## How this was made, and how it can be wrong

**The set.** Every commit in `32d53532b..5720a014a` that is not a merge:
606 commits, 33 merges left out. Of those, the 184 whose subject starts
with `fix`. That word is chosen by the session that wrote the commit, so I also
searched the bodies of the other commits for words that name a wrong
outcome (a code said where another was due, a fault, a program
accepted), and read the 7 that matched. 3 hold a fix: `e4c515038` and
`4abf4f81f` (`refactor`) and `bb3e1e45c` (`feat`). The other 4 fix
nothing: a guard added (`be1892a02`), the library (`b71c36507`), a type
that makes a class of fixes not compile (`1bba9230f`), and the text of
LUS9003 (`0869a944f`). A fix in a commit whose body names no wrong
outcome is not here.

**What I read.** Each of the 191 commits by its diff: the subject, the
body, the files and their counts of lines, and the first changed lines
of code. Where those did not show the defect, I read the whole diff.
The class, the module where the defect was made and the rule are my
reading. The totals, the files and the pairs are counted by the
script.

**The classes.** Those of the old faults file
(`scratchpad/health/faults.md`, deleted in `f8a0c2820`) where they fit.
Five new ones, said plainly below: `unkept`, `linear`, `scope`,
`effect`, and a wait where an answer was due. A fix that only closes a
missing part of the language is its own class, `missing`, and counts for
no rule.

**The rule.** A rule is credited only where its mechanism, as
`conventions.md` describes it, would have made the code that held the
defect fail to compile. Rule 1's mechanism is a `Value` whose variants
no crate above `luminus_conversion` can name, its head read only through
`Settled` or `as_it_stands`. So a fix is rule 1's only where the defect
was a reader above conversion that matched a variant of `Value` or
read its head off `weak_head`. A wait mapped to a wrong answer through
an enum of the checker's own is not rule 1's: the mechanism allows that
code. A fix whose defect a refusal at run time found (rules 24 to 30)
counts for no rule: the question is compile time.

**Tangled commits.** 6 commits fix more than one defect: four fix two
and two fix three. I found them by the lists and the words "two
readers" or "two places" in their bodies, then read them. Each is one
row, under its first defect. In 4 of the 6 the other defects are of the
same class.

**Where a defect was made.** The diff shows it in 25 rows: 17 in
another module than the fix, 6 in an earlier commit (4 of those are a
fix of a fix in this window), and 2 in an earlier change I did not find.
A row with no place of making means the diff showed the defect in the
module it fixed, or showed nothing. The script also runs SZZ over every
fix (below), which finds when a line was written, but only in the file
the fix changed.

**What the counts can get wrong.** A row has one class. Several rows
could take two, as a second reader that also reads a wait; I gave the
one the fix removed. The files a fix touched count a file only where
the fix changed code in it: a changed line that is no comment, no blank
and no part of a `use` list. A re-exported name does not count. The
sizes are the lines at `5720a014a`, not over the window.

## Fixes by class

The share in the faults file is of its 379 defects of the compiler, up
to 11-29. The share here is of the 177 defects of the compiler.

| Class | Fixes | Share here | Share in faults |
|---|---|---|---|
| fits none: the rule was written for the programs at hand (`case`) | 47 | 27% | 17% |
| a2: several readers of one question on one side | 29 | 16% | 18% |
| answered where it should wait (`wait`) | 17 | 10% | 7% |
| the answer follows the order work is done in (`order`) | 17 | 10% | 4% |
| a1: the checker and the rules each run it | 10 | 6% | 7% |
| (b) known by shape, name or position | 9 | 5% | 11% |
| a type or a default admits what the rule tells apart (`flag` 5, `default` 4) | 9 | 5% | 8% |
| new: a wait no one keeps (`unkept`) | 8 | 5% | — |
| the algorithm repeats work (`cost`) | 7 | 4% | 4% |
| new: a token held twice or dropped (`linear`) | 7 | 4% | — |
| state that outlives what it rests on (`state`) | 5 | 3% | 6% |
| (c) a guard that holds because of something elsewhere | 3 | 2% | 6% |
| new: a value read where its variables do not stand (`scope`) | 3 | 2% | — |
| (d) and (f): values one by a relation, taken apart by constructors | 2 | 1% | 2% |
| a3: the term written back is not the term checked | 1 | 1% | 3% |
| a limit that answers (`limit`) | 1 | 1% | 5% |
| new: waited where it should answer (`wait (reverse)`) | 1 | 1% | — |
| new: a search whose reading changes what it reads (`effect`) | 1 | 1% | — |
| a missing part of the language (`missing`) | 2 | | |
| the library (`library`) | 7 | | |
| no defect (`hardening`) | 1 | | |
| all | 187 | | |

The new classes:

- **`unkept`, a wait no one keeps.** A step met an unknown and passed
  its wait up, past the last place that could keep it and take it up.
  The statement ended with the wait open, and the compiler said
  LUS9003. It is not "answered where it should wait": nothing answered.
- **`linear`, a token held twice or dropped.** The checker's own view
  of what is live (the tokens a loop carries, what crosses a meeting,
  the search's index) disagreed with the count. The count refused
  (LUS4001, LUS4018, `PartDropped`), or a token answered two requests.
- **`scope`.** A value was read in a scope where a variable it holds
  does not stand: a log read off the type at a meeting's first end, a
  hypothesis that names a binder the goal opened.
- **`effect`.** The search decided arguments no answer needed, and
  deciding kept parts of a loop's head at their entry values
  (`cce41a09b`).
- **`wait (reverse)`.** A wait passed up where the text has the stages
  read the value as it stands (`2b0ba4257`).

Against the faults file, `case` and `order` grew and (b), (c) and
`limit` shrank. Waits, counted together (`wait`,
`unkept`, `wait (reverse)`), are 26 here against 26 in the faults file,
in less than half the fixes.

## The rules ranked by what their mechanism would have refused

| Rule | Fixes refused | Place in `conventions.md` |
|---|---|---|
| 1. A wait is not read as "no" | 4 | first |
| 2 to 34 | 0 each | — |
| none | 183 | — |

The 4 are `56b16f537`, `f9e870a42`, `c55114841` and `044cbccc6`, the
readers the section of rule 1 names. All are from 12-02 and 12-03.
After `044cbccc6`, no fix in the window was a raw read of a head above
conversion.

Where the two rankings differ:

- **Rules 2 to 5, the "four cheap changes".** `conventions.md` ranks
  them second to fifth by the mistakes they prevent per effort. In this
  window they would have refused nothing. Their record is older: a code
  that named the wrong section, a mark past its table, a destructuring
  that lost a field. Those classes did not recur. They are cheap, and
  this history gives no reason to build them sooner.
- **Rule 9, one question answered in one place.** `conventions.md`
  keeps it as a list and proposes private answers in the lower crate.
  It is the rule nearest to a2, the second class here (29 fixes, 40
  with a1 and a3). By the diffs, at least 8 of the 29 a2 fixes had
  their two readers in two crates; the others in one crate, which
  privacy between crates cannot see. In the 8, by my reading, the
  second reader read public views (a head, a type, an event of the log)
  it also needs for other work, so hiding them would refuse more than
  the defect. I credit none. So the second largest class has a rule in the inventory, and
  the rule's mechanism does not reach it.
- **Rules 24 to 30, refusals at run time.** They score 0 here by
  definition, and they are what found the defects of the uncovered
  group: 31 fix messages name LUS9003, LUS7001, `PartDropped` or
  `Misplaced`. `PartDropped` found `cdee004c1`, a part dropped;
  `46bacb6a4` made `Misplaced` for a subject taken out of its turn.
- **Rule 8, every walk that nests passes a guard.** One fix ran to the
  stack budget (`945f8764c`, a cost): the guard refused, as it should.
  No overflow in the window.

## The fixes no rule covers

183 rows, 173 of them defects of the compiler. By what they have in
common:

- **The rule was written for the programs at hand: 47.** A reader that
  takes one shape and not the next (`match` and not a block,
  `4ac6286c6`), a mend that finds a local and not a field
  (`6dc1186d3`), a printer that writes a branch the grammar has no row
  for (`85cdcb6a0`). No structure refuses these. 9 of the 47 name a
  program of the library (`array_list.lus`, `arc.lus`, `stream.lus`)
  as where they were found.
- **A second reader of what one place decides: 40** (a1 10, a2 29, a3
  1). The closure proposes a call the rules then refuse (`804c48175`,
  `228e864d2`, `17bfdaa43`); the search reads a hole one way and the
  rule another (`4d38c3e66`); two functions of one crate answer one
  question (`b121117f3`, `830ea9ac7`, `57191ecc5`). Most end with "now
  one function".
- **A wait handled wrong: 26**, of which rule 1 refuses 4. Of the other
  22: 8 passed a wait up where no one keeps it (`unkept`); 6 turned a
  wait into an answer of the checker's own (`doubt`, "not known",
  `Undecided`); 5 waited on the wrong unknowns or at the wrong time; 2
  are inside the machine or conversion, below rule 1's line; 1 waited
  where it should not.
- **Order: 17.** A question asked before what it rests on was walked
  (`befd8479c`, `bd871d228`), events logged after the branch they belong
  to had ended (`f128cd92f`), names listed in the order written and not
  bound (`b94fb364b`), a default given before the statement's end
  (`364cd50be`).
- **A token held twice or dropped: 7.** A loop carried a record whole
  beside a field taken out of it (`7cfe937a6`), a written variable
  entered a loop as written and carried (`da6d3703b`, `3d6c566fa`), a
  token answered two requests at a meeting (`aebe2c208`). Beside them,
  8 fixes changed `luminus_checker_state/path_index.rs`, the search's
  own index of what the count spends.
- **A flag or a default with two meanings: 9.** "Erased" asked where "in
  a type" or "code runs" was meant (`e830598bf`, `7af6a461a`,
  `55831b053`, the last a fix of the second); `find(.., false)` where a
  move was due, twice (`34f91cfef`, `b121117f3`); a mark each giver set
  that the type already says (`b07ae3aa3`).
- **The rest: 31.** Shape, name or position (9), cost (7), state (5),
  scope (3), guards (3), (d)/(f) (2), limit (1), effect (1). Beside
  them stand the 10 that are no defect of the compiler: the library
  (7), `missing` (2) and `hardening` (1).

Two rules that nobody wrote cover parts of this group, and I name them:

- **Every wait has a keeper.** A function that passes a wait up does so
  only to a caller that keeps it and takes it up. Nothing says where
  the keepers are; the 8 `unkept` fixes each added one. A type could
  carry it: a wait as a value the walk must hand to a keeper, with no
  way to drop it. That is a linear value, which Rust cannot force, so it
  would be a refusal at run time at the end of the statement, as
  LUS9003 already is, but named at the place that dropped it.
- **The checker reads what is spent and what is live from the count.**
  The search keeps its own index of the count's log, and the loops and
  the meetings keep their own lists of live tokens. 7 `linear` fixes
  and 8 fixes of the index are the two disagreeing. The structure that
  removes it is the count answering "is this path live" by one
  function, and the checker holding no copy.

The thread through the whole group is the same: the checker keeps its
own copy of something the rules or the count decide, and the copy
drifts. That is "One implementation of each thing", broken at the line
between the search and the rules. A list cannot keep it, since the
copy has another name and another shape. What keeps it is the rules
and the count exposing the answer, and the checker having nothing else
to read.

## When the lines a fix changed were written

SZZ (Śliwerski, Zimmermann and Zeller, "When do changes induce
fixes?", MSR 2005) takes the lines a fix removed or changed, and asks
`blame` at the fix's parent which commit last wrote each. That commit
is a candidate for the one that made the defect. The paper also names
a candidate that is itself a fix a "partial fix". I read the paper. The
script runs it over the 177 defects of the compiler, with white space
ignored and blank lines, comments and `use` lists left out. There is no
bug database here, so the paper's filter of candidates written after
the report does not apply.

| | Fixes |
|---|---|
| changed or removed a line of code | 168 |
| only added lines: SZZ cannot place them | 9 |
| changed a line written in the window | 117 of 168 |
| changed a line written by a fix of the window | 53 of 168 |

The median from the commit that wrote most of the changed lines to the
fix is 4.7 days. Against my reading: of the 6 rows where I named the
commit that made the defect, SZZ names the same commit in 4
(`55831b053`, `48aecb8d8`, `abefd2e0f`, `798482141`). It misses
`9e01575b1` and `eca4bfa1e`, where the defect was a line not written,
which `blame` cannot see.

Among the commits of the window that changed code, 51 of 180 fixes (28%)
wrote a line a later fix changed, and 68 of 183 other commits (37%). The
paper found fixes three times as likely as other changes to induce a
fix in Eclipse, and no difference in Mozilla. Here the fixes are less
likely, but the window is six days and the fixes cluster at its end,
where a defect has had less time to be found. I would not read a
difference into it.

SZZ cannot see what this history most needs: a defect made in another
module than the one fixed (17 rows by the diff), or a shape a reader
never covered. The first is how a second reader (a2) shows; the second
is most of `case`.

## What the literature says of this method

I read four sources and used each for one thing.

- **SZZ** (above), for when a defect was made as against when it was
  fixed.
- **Orthogonal Defect Classification** (Chillarege et al., IEEE TSE
  1992; I read the text on Chillarege's site, not the journal PDF). Its
  defect type is "implied by the eventual correction": the meaning of
  the fix. I chose each row's class the same way. ODC also asks that
  the classes be mutually exclusive, and splits each type into
  "missing" and "incorrect". My classes are not orthogonal: they are
  causes in the structure (a second reader, a wait, an order), and a
  fix can be two of them, as a second reader that also reads a wait. I
  gave the one the fix removed, and did not record "missing" against
  "incorrect".
- **Tangled changes** (Herzig and Zeller, MSR 2013). In five Java
  projects, 7% to 20% of bug fixes were tangled (harmonic mean 11.9%),
  counted by hand from messages and diffs, and only where there was no
  doubt; most commits stayed undecided, so theirs is a lower bound.
  They count a fix with a cleanup or a refactoring beside it as
  tangled. I counted only commits that fix more than one defect: 6 of
  187 (3%). By their definition the count could only be higher; I did
  not look for cleanups beside a fix.
- **Modularity violations** (Wong, Cai, Kim and Dalton, "Detecting
  software modularity violations", ICSE 2011, the tool Clio). Files
  that change together but whose structure says they should not are
  violations; the kind no other tool finds they call "unnamed
  coupling", files that "often change together, but … do not explicitly
  depend on each other". That is the question of the last part, and
  their measures (support, confidence, recurrence) are the ones I used.
  They left out commits of one file or more than 30; I left out those
  of more than 10.

## Where the fixes land

A fix counts for a crate or a file where it changed code there. The
sizes are the lines of source at `5720a014a`; "commits" counts every
commit of the window that touched the file or the crate.

| Crate | Fix commits | Lines | Per 1000 lines | Commits |
|---|---|---|---|---|
| `luminus_writer` | 14 | 3870 | 3.62 | 42 |
| `luminus_checker_tokens` | 55 | 17078 | 3.22 | 107 |
| `luminus_checker_asking` | 21 | 7538 | 2.79 | 61 |
| `luminus_checker_report` | 9 | 3340 | 2.69 | 40 |
| `luminus_count` | 29 | 12011 | 2.41 | 66 |
| `luminus_checker` | 66 | 31115 | 2.12 | 160 |
| `luminus_checker_state` | 16 | 7725 | 2.07 | 64 |
| `luminus_checker_search` | 25 | 15272 | 1.64 | 64 |
| `luminus_rules` | 11 | 7830 | 1.40 | 69 |
| `luminus_names` | 5 | 3651 | 1.37 | 32 |
| `luminus_typing` | 38 | 27981 | 1.36 | 106 |
| `luminus_conversion` | 30 | 28895 | 1.04 | 75 |
| `luminus_work` | 4 | 3879 | 1.03 | 28 |
| `luminus_reduced` | 4 | 3885 | 1.03 | 23 |
| `luminus_diagnostics` | 1 | 1010 | 0.99 | 7 |
| `luminus_values` | 10 | 12612 | 0.79 | 53 |
| `luminus_terms` | 5 | 11585 | 0.43 | 31 |

The twenty files with the most fix commits per thousand lines, among
those three or more fixes changed:

| File | Fix commits | Lines | Per 1000 lines | Commits |
|---|---|---|---|---|
| `luminus_count/logged.rs` | 6 | 238 | 25.2 | 8 |
| `luminus_checker_tokens/facts.rs` | 3 | 179 | 16.8 | 6 |
| `luminus_checker_tokens/mend.rs` | 9 | 629 | 14.3 | 13 |
| `luminus_count/for_rules.rs` | 8 | 630 | 12.7 | 16 |
| `luminus_typing/writes.rs` | 6 | 476 | 12.6 | 16 |
| `luminus_checker/steps.rs` | 9 | 739 | 12.2 | 26 |
| `luminus_checker_search/judgment.rs` | 3 | 250 | 12.0 | 9 |
| `luminus_conversion/checked.rs` | 3 | 265 | 11.3 | 13 |
| `luminus_checker/statements.rs` | 11 | 1046 | 10.5 | 40 |
| `luminus_checker_tokens/request.rs` | 6 | 586 | 10.2 | 10 |
| `luminus_checker/ends.rs` | 5 | 496 | 10.1 | 21 |
| `luminus_checker_tokens/proof_casts.rs` | 9 | 895 | 10.1 | 21 |
| `luminus_checker_tokens/called.rs` | 9 | 920 | 9.8 | 25 |
| `luminus_checker_tokens/pieces.rs` | 10 | 1060 | 9.4 | 22 |
| `luminus_writer/applied.rs` | 5 | 536 | 9.3 | 12 |
| `luminus_count/layer.rs` | 3 | 342 | 8.8 | 9 |
| `luminus_checker_report/blame.rs` | 4 | 467 | 8.6 | 15 |
| `luminus_checker_state/path_index.rs` | 8 | 939 | 8.5 | 14 |
| `luminus_conversion/for_rules.rs` | 5 | 592 | 8.4 | 9 |
| `luminus_checker_tokens/address.rs` | 9 | 1129 | 8.0 | 18 |

Two kinds of file lead. Thin interfaces (`logged.rs`, the two
`for_rules.rs`, `count/layer.rs`) change with a fix because a fix asks
a new question through them; the defect was rarely made there. And the
mend of the tokens: `mend.rs` and `pieces.rs`, 19 fixes in 1,689
lines, which changed together in 7 commits.
Where a fix landed is not where the defect was made: the diff
shows another module in 17 rows.

## What changes together

Pairs of source files of the compiler that changed in the same commits,
merges left out. A commit that changed code in more than 10 source
files is left out (69 commits), as are those that changed none (243).
294 commits remain. A pair is shown where it changed together in 3
commits or more, the least support Zimmermann et al. (ICSE 2004) use.
Lift is how many times more often the pair changed together than if the
two files changed independently. Confidence is the share of the
commits of the file that changes less in which the other changed too.

"Named" was found by the script where one file writes a path to the
other's module or calls a function only the other defines. The script
said "neither" for 8 of the 40 pairs it shows; I read those 8 by eye.
"Names it" is a path to the module; "calls" counts the functions only
the other file defines that this one calls.

| One | Other | Together | One alone | Other alone | Lift | Confidence | Named |
|---|---|---|---|---|---|---|---|
| `luminus_checker_tokens/cases.rs` | `luminus_checker_tokens/motives.rs` | 3 | 4 | 3 | 73.5 | 100% | cases.rs names it |
| `luminus_terms/bytes.rs` | `luminus_terms/form.rs` | 3 | 3 | 6 | 49.0 | 100% | bytes.rs names it |
| `luminus_values/collect.rs` | `luminus_values/evaluate.rs` | 3 | 3 | 8 | 36.8 | 100% | collect.rs names it; evaluate.rs names it |
| `luminus_values/collect.rs` | `luminus_values/value.rs` | 3 | 3 | 9 | 32.7 | 100% | collect.rs names it; value.rs names it |
| `luminus_checker_state/path_index.rs` | `luminus_count/logged.rs` | 4 | 8 | 5 | 29.4 | 80% | path_index.rs calls 11 |
| `luminus_checker_tokens/address.rs` | `luminus_checker_tokens/facts.rs` | 3 | 10 | 3 | 29.4 | 100% | facts.rs calls 1 |
| `luminus_checker/layer.rs` | `luminus_rules/ends.rs` | 3 | 4 | 8 | 27.6 | 75% | by eye: yes, `MemberOwed` through the re-export of the rules |
| `luminus_typing/quote.rs` | `luminus_typing/shape.rs` | 5 | 12 | 5 | 24.5 | 100% | quote.rs names it |
| `luminus_count/here.rs` | `luminus_count/replay.rs` | 3 | 4 | 9 | 24.5 | 75% | replay.rs names it |
| `luminus_checker_search/deciders.rs` | `luminus_checker_search/judgment.rs` | 4 | 14 | 4 | 21.0 | 100% | deciders.rs names it; judgment.rs names it |
| `luminus_checker/local.rs` | `luminus_rules/ends.rs` | 4 | 7 | 8 | 21.0 | 57% | local.rs calls 1 |
| `luminus_writer/proof.rs` | `luminus_writer/writes.rs` | 5 | 9 | 8 | 20.4 | 62% | proof.rs names it; writes.rs names it |
| `luminus_checker_tokens/address.rs` | `luminus_checker_tokens/request.rs` | 4 | 10 | 6 | 19.6 | 67% | address.rs names it; request.rs calls 1 |
| `luminus_reduced/form.rs` | `luminus_reduced/nodes.rs` | 6 | 12 | 9 | 16.3 | 67% | form.rs names it; nodes.rs names it |
| `luminus_values/evaluate.rs` | `luminus_values/value.rs` | 4 | 8 | 9 | 16.3 | 50% | evaluate.rs names it; value.rs names it |
| `luminus_checker_search/decided.rs` | `luminus_writer/proof.rs` | 3 | 6 | 9 | 16.3 | 50% | by eye: yes, `ProofPart` and `closed_goal`, since `4d38c3e66` |
| `luminus_writer/applied.rs` | `luminus_writer/writes.rs` | 3 | 7 | 8 | 15.8 | 43% | by eye: yes, methods of one type |
| `luminus_checker_search/cases.rs` | `luminus_checker_search/deciders.rs` | 3 | 4 | 14 | 15.8 | 75% | cases.rs names it; deciders.rs names it |
| `luminus_checker/local.rs` | `luminus_checker/measure.rs` | 3 | 7 | 8 | 15.8 | 43% | by eye: **no** |
| `luminus_checker_tokens/mend.rs` | `luminus_checker_tokens/pieces.rs` | 7 | 11 | 12 | 15.6 | 64% | mend.rs names it; pieces.rs names it |
| `luminus_typing/forms.rs` | `luminus_typing/matching.rs` | 3 | 10 | 6 | 14.7 | 50% | forms.rs names it; matching.rs names it |
| `luminus_names/blocks.rs` | `luminus_reduced/form.rs` | 4 | 7 | 12 | 14.0 | 57% | blocks.rs calls 7 |
| `luminus_checker_search/decided.rs` | `luminus_checker_search/deciders.rs` | 4 | 6 | 14 | 14.0 | 67% | decided.rs names it; deciders.rs names it |
| `luminus_names/blocks.rs` | `luminus_reduced/nodes.rs` | 3 | 7 | 9 | 14.0 | 43% | by eye: yes, through `luminus_reduced::{..}` |
| `luminus_count/for_rules.rs` | `luminus_typing/forms.rs` | 4 | 9 | 10 | 13.1 | 44% | forms.rs names it |
| `luminus_count/log.rs` | `luminus_typing/brackets.rs` | 3 | 17 | 4 | 13.0 | 75% | brackets.rs names it |
| `luminus_count/here.rs` | `luminus_count/log.rs` | 3 | 4 | 17 | 13.0 | 75% | here.rs names it; log.rs names it |
| `luminus_checker_asking/token_requests.rs` | `luminus_checker_tokens/called.rs` | 3 | 7 | 10 | 12.6 | 43% | by eye: **no**, see below |
| `luminus_checker_tokens/called.rs` | `luminus_checker_tokens/waiting.rs` | 4 | 10 | 10 | 11.8 | 40% | called.rs names it; waiting.rs names it |
| `luminus_count/log.rs` | `luminus_count/replay.rs` | 6 | 17 | 9 | 11.5 | 67% | log.rs names it; replay.rs names it |
| `luminus_count/for_rules.rs` | `luminus_count/log.rs` | 6 | 9 | 17 | 11.5 | 67% | for_rules.rs names it |
| `luminus_checker_tokens/lib.rs` | `luminus_checker_tokens/request.rs` | 4 | 18 | 6 | 10.9 | 67% | lib.rs calls 2; request.rs calls 1 |
| `luminus_checker_asking/heads.rs` | `luminus_checker_asking/unify.rs` | 5 | 11 | 13 | 10.3 | 45% | heads.rs names it; unify.rs names it |
| `luminus_checker/definition.rs` | `luminus_checker/layer.rs` | 4 | 29 | 4 | 10.1 | 100% | definition.rs names it; layer.rs names it |
| `luminus_rules/ends.rs` | `luminus_typing/declarations.rs` | 3 | 8 | 11 | 10.0 | 38% | ends.rs names it |
| `luminus_conversion/convert.rs` | `luminus_values/evaluate.rs` | 3 | 11 | 8 | 10.0 | 38% | convert.rs calls 16 |
| `luminus_checker_tokens/lib.rs` | `luminus_checker_tokens/waiting.rs` | 6 | 18 | 10 | 9.8 | 60% | lib.rs names it |
| `luminus_checker_tokens/address.rs` | `luminus_checker_tokens/lib.rs` | 6 | 10 | 18 | 9.8 | 60% | address.rs calls 3; lib.rs calls 2 |
| `luminus_checker/writes.rs` | `luminus_count/replay.rs` | 3 | 10 | 9 | 9.8 | 33% | by eye: **no** |
| `luminus_checker/operators.rs` | `luminus_reduced/nodes.rs` | 3 | 10 | 9 | 9.8 | 33% | by eye: yes, through `luminus_reduced::{..}` |

These are the 40 with the highest lift. At a support of 5 there are 21
pairs, and every one names the other.

The three that change together and do not name each other:

These three are weak by the measures of the literature. Their
confidence is 33% to 43%; Herzig and Zeller take a coupling at 70%, and
Clio reports a pair only where it recurs across releases. Three commits
in six days is little evidence. What makes them worth naming is what
the commits were:

- **`luminus_checker/writes.rs` and `luminus_count/replay.rs`.** All
  three commits that changed both were fixes: `b1e396ffc` (a write where
  nothing runs), `46bacb6a4` (a subject taken out of its turn) and
  `ab4a30620` (a part the checker computes, read by the replay as one
  that meets). The checker writes events, and the replay gives them
  their meaning. What an event means and the order it must stand in are
  in no type between them. This is the `order` class seen from the
  files.
- **`luminus_checker/local.rs` and `luminus_checker/measure.rs`.** Three
  refactors of how a member ends changed both. Neither calls the other.
  Each restates the rules' end of a member: `failed(member)` and
  `body_at_declared` are called at 10 places in 4 files of the checker
  (`definition.rs`, `expression.rs`, `local.rs`, `measure.rs`).
- **`luminus_checker_asking/token_requests.rs` and
  `luminus_checker_tokens/called.rs`.** Two functions have the name
  `holds_unknown`. `token_requests::holds_unknown` says whether a value
  holds an unknown that is no proof. `Converting::holds_unknown` says
  whether it holds any unknown without a solution, and `called.rs`
  reaches that one through the chain of layers. `bb8eec506` fixed a
  defect of exactly that difference. Rule 15 keeps one name for one
  method along the chain, but a free function of the same name is not
  on the chain, and nothing sees it.

## What I did not get to

- The kind of each row (accepted what the text refuses, refused what it
  accepts, faulted, said the wrong code), which the faults file gave.
  The messages say it for most; I did not write it down.
- The commits not labelled `fix` whose bodies name no wrong outcome.
  About 415 commits of other labels were not read for a hidden fix.
- The weighting of each commit by one over its pairs. I used the cap of
  10 files instead, and did not run both.
- Whether the duplicate `holds_unknown` is a defect today. I read that
  `called.rs` asks the one of conversion where it asks whether a
  proposition is closed; I did not build a program that tells the two
  apart.
- The structure tool of the other session landed while I finished
  (`tools/structure/`, on `main` before this file). Its fact base
  (`compiler/target/structure/facts.sqlite`, tables `names` and `uses`)
  holds the compiler's own account of which item names which, through
  re-exports. That is the exact answer to the "Named" column, which this
  script guesses from the text and I corrected by eye in 8 pairs. So
  `history.py` would fit as a measure of that tool that joins the pairs
  from git with the names of the fact base, as Clio joins change
  coupling with the design structure. I did not run the tool or change
  its files.

## The rows

One row per fix, oldest first by the order of the window. "Landed" is
where the fix changed code, by crate and file. "Made" is where the diff
shows the defect was made, where that is another place. "Rule" is the
rule of `conventions.md` whose mechanism would have refused the defect
at compile time. "Tangled" says how many defects the commit fixes,
where more than one. "How read": the diff, and the subject's label where
it is not `fix`.

| Commit | Day | What was wrong | Class | Landed | Made | Rule | Tangled | How read |
|---|---|---|---|---|---|---|---|---|
| `2131923e0` | 11-29 | the token a request's moves give was bound in the block as a value the program must have | case | checker_tokens/waiting |  | — |  | diff |
| `e830598bf` | 11-30 | a request where nothing runs pressed its wait: the position asked `erased()` where it meant "in a type" | flag | checker_tokens/in_front |  | — |  | diff |
| `1c6d69858` | 11-30 | a relation of two addresses over a hypothesis with an unknown answered "in doubt" in place of waiting | wait | checker_tokens/address |  | — |  | diff |
| `7af6a461a` | 11-30 | LUS2016 asked "erased" where the text means "code runs" | flag | checker/operators |  | — |  | diff |
| `005ad2a72` | 11-30 | the proof of a move was decided where the move was written and pressed what it waited on before a later statement could fix it | order | checker_tokens/lib |  | — |  | diff |
| `08a2c94de` | 11-30 | the replay set a statement in front aside by a copy of every position, and put the copy back over a label opened since | state | count/replay |  | — |  | diff |
| `142148927` | 11-30 | "not known inside a loop" read in `prove`, so every decision of the search read a wait as not proved | wait | checker_tokens/address | an earlier change | — |  | diff |
| `2b0ba4257` | 11-30 | a wait on the class passed up where the stages read the value as it stands | wait (reverse) | checker_tokens/stages | 9e01575b1 | — |  | diff |
| `57a7b37c0` | 11-30 | the type of a field that waits was read through `record`, which has no index; the count had its own reader of fields | a2 | conversion/telescope | count/records | — |  | diff |
| `2ea39fb67` | 11-30 | the closure compared a constructor's fields at indices its head does not hold | d/f | checker_search/equality |  | — |  | diff |
| `a8339ebbf` | 11-30 | a statement's faults and the leans reached admission only as what the checker said of them | c | rules/ends | checker_asking/actions | — |  | diff |
| `b1e396ffc` | 11-30 | `may_write` was asked only of a write of a local whole; a write through a field where nothing runs was accepted | c | checker/writes |  | — |  | diff |
| `46bacb6a4` | 11-30 | a subject was any event index, so a rule took one asked for another part, out of turn | b | count/log |  | — |  | diff |
| `3c0d0d6e9` | 11-30 | `read` put `.Read` on the trace where no bytes came | library | library |  | — |  | message |
| `40df916e4` | 11-30 | the reader took the sort of a fact from its first unknown; with none, it negated a strict fact by the integer rule | b | conversion/reading |  | — |  | diff |
| `62f17c4db` | 12-01 | the parameters of a `type` were read only from results written `Self(..)`, not with the label | case | checker/definition |  | — |  | diff |
| `74e3ff6ac` | 12-01 | `T.Name(..)` was a constructor only at the first step, `T.(..)` at any: two readings of one rule | a2 | checker/places | checker/expression | — |  | diff |
| `79ac2e064` | 12-01 | the printer wrote a binding's constructors by number once a rewrite hid the type | case | checker_report/printer | an earlier change | — |  | diff |
| `a841a92c0` | 12-01 | `p as whole = e` took a scrutinee that is no local twice (LUS9003, `Misplaced`) | case | checker/rows |  | — |  | diff |
| `c14e8916f` | 12-01 | a binding read a tuple pattern on an operation as result and equation, a `match` as the result only | a2 | checker/statements |  | — |  | diff |
| `b669fbba9` | 12-01 | a `match` pressed the type of its scrutinee before its rows, where no row splits it | order | checker/rows |  | — |  | diff |
| `a5fae532d` | 12-01 | an or-pattern's label read the result of a meeting before its ends were walked | order | checker/rows |  | — |  | diff |
| `4309497cf` | 12-01 | what the scrutinee's statement fixes was fixed after the rows, for a `match` only | order | checker/rows |  | — |  | diff |
| `1562631e6` | 12-01 | quote wrote a case that waits one way for a binding with `else` and another for its `match` | a2 | typing/quote |  | — |  | diff |
| `72c39ee8e` | 12-01 | the candidates of a measure were read off the written scrutinee, not through a name | b | checker/measure |  | — |  | diff |
| `758b38778` | 12-01 | two constructors of a proposition were one only by the shortcut; with shortcuts off, apart (a proof of `Empty` accepted) | a2 | conversion/convert |  | — |  | diff |
| `56b16f537` | 12-02 | `acts_of` matched the weak head of a type and read `Value::Unknown` as no action, and kept it; `type_chooses_at_compile_time` read a wait as `false` | wait | count/action, typing/keys |  | 1 (the first of two) | two | diff |
| `bd3ffb090` | 12-02 | `member_at` made a value of the wrong count of arguments where it should refuse; a constructor of no binder judged by the written form of its type | default | conversion/built and 7 more |  | — |  | diff |
| `f9e870a42` | 12-02 | eleven rules read `weak_head(t)?.function_type()` (or `tuple_type`, `sort`) and refused an unknown at the head with a wrong of their own | wait | typing/cells and 5 more, writer/applied, rules/copies |  | 1 |  | diff |
| `3f5d447d8` | 12-02 | a constructor past 28 bits of a primitive's word was an `assert!`, a panic, not a refusal | limit | terms/store |  | — |  | diff |
| `dfbf5a48b` | 12-02 | a binding with `else` on an address stated `in_cell: false` where its `match` stated true | a2 | typing/matching |  | — |  | diff |
| `669fbe453` | 12-02 | the top level read a written type by `type_form`, not `written_type` as a binding does | a2 | checker/definition |  | — |  | diff |
| `b0b772639` | 12-02 | the decider of `Valid` read a constructor's fields by a copy of its own, which refused a constructor of no binder | a2 | checker_search/valid |  | — |  | diff |
| `bf277308b` | 12-02 | `constructor_fields` opened the binders again at each field, n²/2 fits for n fields, in six readers | cost | writer/applied | eca4bfa1e | — |  | diff |
| `8ea3ae1be` | 12-02 | a constructor's result not its type was refused with a wrong the report read as a fault (LUS9003) | case | typing/declarations, checker_report/blame |  | — |  | diff |
| `18fe70873` | 12-02 | the shape of a role written before a forward declaration was checked where the declaration ended, before its body | order | checker/definition |  | — |  | diff |
| `561817852` | 12-02 | `Plain` read a `type` at the one constructor its indices leave; the layout laid it out another way (a proof of `Empty`) | a2 | conversion/layout | conversion/judgment | — |  | diff |
| `78b570d28` | 12-02 | a walk a stage's solution woke at the end of a statement was taken up by no one | unkept | checker/ends |  | — |  | diff |
| `e71851781` | 12-02 | each round of the stages offered every unknown of the statement again: rounds × unknowns | cost | checker_tokens/stages |  | — |  | diff |
| `9c0e6a8c7` | 12-03 | the declared type of a `type` ended alone, that of a definition before its value | a2 | checker/definition |  | — |  | diff |
| `c55114841` | 12-03 | `gives_a_sort` matched `weak_head(t)` and read `Value::Unknown` as no sort | wait | checker_tokens/proof_casts |  | 1 |  | diff |
| `044cbccc6` | 12-03 | `fitted_waiting` matched `weak_head(binder)` and refused `Value::Unknown` as unfitted | wait | writer/applied |  | 1 |  | diff |
| `55831b053` | 12-03 | an operator in a function the checker runs read `compiled_code()`, which says no for it | flag | checker/operators, count/here | 7af6a461a | — |  | diff |
| `45ed64e2a` | 12-03 | a type whose own type is an unknown was refused with a wait no one kept (LUS9003) | unkept | checker/expression |  | — |  | diff |
| `c2d34010b` | 12-03 | a jump to a loop walked before its first exit read the loop's result unsolved (LUS9003) | wait | checker/loops |  | — |  | diff |
| `22663dda9` | 12-03 | the proof of a congruence of two calls was a lambda that captured every other argument, which `Capturable` refused | a1 | checker_search/equality |  | — |  | diff |
| `6c4707962` | 12-03 | the decider of `Filled` handed the list of an array's cells to a binder of the array's type, which the rules refused (LUS9003) | a1 | checker_search/contents |  | — |  | diff |
| `bcf5d4b8f` | 12-03 | the search cut and mended an access whatever its content held, and the rules refused what it wrote (LUS9003) | a1 | checker_tokens/address |  | — | three | diff |
| `e555d232b` | 12-03 | the rows offered a proof whose type converts with the goal; the rule takes only one headed by `Equal` (LUS9003) | a1 | checker/rows |  | — |  | diff |
| `fde874d3e` | 12-03 | the shortcut `types` kept a type for a term and skipped its walk, and with it the captures it logs | state | typing/forms |  | — |  | diff |
| `3fa309250` | 12-03 | `compiled.rs` read the type of a constant standing off `EnterConstant` only, not off the `EnterSubject` the replay treats alike | a2 | count/replay/compiled |  | — |  | diff |
| `bbdea1e1f` | 12-03 | an index the stages left open stopped the rule of a `match` with a wait no one kept (LUS9003) | unkept | checker/rows |  | — |  | diff |
| `3d83c708b` | 12-03 | the obligation of what is chosen at compile time held only where the kind was known; a kind that waited owed nothing | wait | typing/binders, conversion/kinds |  | — |  | diff |
| `38a7891ca` | 12-03 | a value given to an entry was checked aside and what that check logged taken back, so a capture under a lambda was accepted | state | typing/entries |  | — |  | diff |
| `a530db3ce` | 12-03 | no defect: a reading that cannot be cut short now refuses where it would be | hardening | typing/entries |  | — |  | diff |
| `13919b868` | 12-03 | the walk again with a fuel named the function's binders by the binders the source writes, by place | b | checker/measure |  | — |  | diff |
| `5aee05e6b` | 12-03 | positivity read a stuck `match` by every arm where conversion computes its scrutinee to one constructor | a2 | rules/positive |  | — |  | diff |
| `8fa219119` | 12-03 | a loop's type nothing makes was said at the loop, not at its first exit | case | checker/loops |  | — |  | diff |
| `582c1ee5f` | 12-03 | the stage answered every proposition left out or none | case | checker_tokens/stages |  | — |  | diff |
| `e7c4b366e` | 12-03 | a name standing unapplied gave the binders that write no default, by place | b | checker/expression |  | — |  | diff |
| `436770761` | 12-03 | a lambda's environment closed where its body ended, before its end met the result | order | checker/environment |  | — |  | diff |
| `9fc365c27` | 12-03 | `Valid` compared the bytes of a value as they stand, where they are `to_bytes(item)` only at their weak head | b | checker_search/valid |  | — |  | diff |
| `b7cc432e7` | 12-03 | a default branch's name mentioned the scrutinee again only where it was a local as it stands, not a path | b | checker/rows |  | — |  | diff |
| `3caccb6ff` | 12-03 | `failing` gave up the attempt of a part whose walk passed a wait up, in place of keeping it where it stopped | unkept | checker_state/checker |  | — |  | diff |
| `04ba6503c` | 12-03 | what a statement decides for the rest of its block passed its wait up where no step kept it (LUS9003) | unkept | checker/places, checker/loops |  | — |  | diff |
| `7a4db8465` | 12-03 | the door of a binding by a pattern read the head of its type alone; the rows read past it and a wait fell (LUS9003) | unkept | checker/rows |  | — |  | diff |
| `aef584d45` | 12-03 | `.dereference` and `decide` read an unknown at the head as "no"; `GoalHead::Waits` was mapped to `Undecided` | wait | checker/places, checker/decide |  | — |  | diff |
| `1c3c7608a` | 12-03 | the rule of a call read a refused `linear` mark as none only where the class was known as the argument was walked; the count decides it | a2 | typing/call |  | — |  | diff |
| `06ce1623e` | 12-03 | the value written into a local's cell was written back as a term that counts nothing | default | checker/cells |  | — |  | diff |
| `75f38d07a` | 12-03 | a step at a cell asked for an address of the cell's type, not of the value its some-type holds | case | checker/places |  | — |  | diff |
| `bb5f1f7ab` | 12-03 | a view at an access waited on a value nothing fixed, where the content states it | case | checker_tokens/checked |  | — |  | diff |
| `e7dc15d67` | 12-03 | the door of a step that cannot wait kept every part its reading met, so three answers rested on a part they did not read | state | checker_asking/heads |  | — | three | diff |
| `8a2211fb4` | 12-03 | the machine unfolded a call whose list waits where the argument was an unknown, and kept what it gave | wait | values/evaluate |  | — |  | diff |
| `7c9e164cd` | 12-03 | the walk of a copy took the parameters of a constructor's former as arguments it computes; the rule of a call does not | a2 | rules/copies | typing/call | — |  | diff |
| `5129fd40f` | 12-03 | a `match` written as a type was inferred, not checked against a sort | case | checker/expression |  | — |  | diff |
| `da798b299` | 12-03 | a call through a field of an instance opened to the member's body, never to the call of the member | case | conversion/convert |  | — |  | diff |
| `8f8d27bc4` | 12-03 | the driver took no hypothesis of a goal's type where the head has no decider; a stage did | a2 | checker_search/deciders |  | — |  | diff |
| `1bd7ccd32` | 12-03 | the closure told two constructors of a proposition apart and proposed taking one apart (LUS2014, LUS2008) | d/f | checker_search/equality |  | — |  | diff |
| `a832989c7` | 12-03 | an `#[instance]` that did not fit failed its forward declaration, and the definition then faulted (LUS9003) | case | checker/definition |  | — |  | diff |
| `25e95fc68` | 12-03 | a binder left out whose type is headed by a binder the call gives last was searched as if its type were known | wait | checker_tokens/lib |  | — |  | diff |
| `ee1884c27` | 12-03 | the search's index of uses read a use in a branch no value reaches as a use after the `match`; the count joins no such branch | a1 | checker_state/path_index |  | — |  | diff |
| `1e4de4959` | 12-03 | the end of a definition pressed an unknown before the unknowns its type holds were fixed | order | checker/ends |  | — |  | diff |
| `dbfe25ce8` | 12-03 | a `tracked` field of a mended record was answered only by the token the shell names | case | checker_tokens/mend |  | — |  | diff |
| `8c74cd3bb` | 12-03 | the writer gave the callee itself where it was given no value, so a lemma of no binders was applied as the function | case | writer/applied |  | — |  | diff |
| `7cda67bad` | 12-03 | the count read a local a `match` took apart, used whole in a branch, as a second use | case | count/replay |  | — |  | diff |
| `207b952e2` | 12-03 | a binder declared `tracked` whose class waited was made a binder, not a request | wait | checker_tokens/stages |  | — |  | diff |
| `dc6088cc5` | 12-03 | the cut read "tracked" off the class by hand, which a type bounded only by its sort answers neither way; `held` answers it | a2 | typing/cells |  | — |  | diff |
| `9957e1333` | 12-03 | an operator in tracked code: its operation is erased there, which nothing wrote yet | missing | checker/operators |  | — |  | diff |
| `46c25aa6d` | 12-03 | `arithmetic` made a `Began` and dropped it untaken on one path; taken up elsewhere it blocked the place's own (LUS9003) | linear | checker/operators |  | — |  | diff |
| `b040044db` | 12-03 | where a definition writes no type, whether a function inside its value is code was read before the type was found | order | checker/definition, count/here |  | — |  | diff |
| `8516be0fd` | 12-03 | which argument the checker computes said "closed" or not; a type argument is computed up to the variables it mentions | case | conversion/checked, count/constant |  | — |  | diff |
| `605d73f16` | 12-03 | a `free type` with a field used once was said with the fault of a mark, naming another section | case | checker_report/usage |  | — |  | diff |
| `afd81f02b` | 12-03 | a mismatch named Conversion and equality whatever rule asked the comparison | case | checker_report/blame |  | — |  | diff |
| `945f8764c` | 12-03 | quote wrote a case that computes as its weak head and opened a recursive definition in each branch, to the stack budget | cost | typing/quote |  | — |  | diff |
| `604fa13fd` | 12-03 | the machine gave `truncated_difference(a, 0)` as `a`'s weak head, not as the call held it, so conversion never met the call | b | values/numbers |  | — |  | diff |
| `02e19391a` | 12-04 | an unknown that quote prunes to a shallower scope was made with the role `Made`, and lost its stages | default | checker_state/unknowns |  | — |  | diff |
| `56ba7294a` | 12-03 | a request waited for its statement's end only in two shapes; an unknown in another argument was searched at the call | wait | checker_tokens/lib |  | — |  | diff |
| `4c3af1cde` | 12-03 | several tokens that answer as they stand were refused with another code | case | checker_tokens/address |  | — |  | diff |
| `bb8eec506` | 12-04 | `given_last_in` read any unknown as naming every binder given last, proofs too, which `holds_unknown` does not | a2 | checker_asking/token_requests |  | — |  | diff |
| `76b377128` | 12-04 | a proposition a mend owes was always left to the end of its statement | case | checker_tokens/pieces |  | — |  | diff |
| `1c1903cfb` | 12-04 | the mend was given no content where the content asked was open in part, and built the record at the shell's fields | case | checker_tokens/pieces, mend |  | — |  | diff |
| `34f91cfef` | 12-04 | the search for a field's token ran with the flag of no move, so decided equality needed a cast it refused | flag | checker_tokens/pieces |  | — |  | diff |
| `4ac6286c6` | 12-04 | where a type is written only a `match` was checked against a sort; a block under a mark was inferred | case | checker/expression |  | — |  | diff |
| `ab93127e6` | 12-04 | a default of an invariant of `clone` did not fit under the loop's binders | library | std |  | — |  | diff |
| `5faa83c94` | 12-04 | a record mended at other parameters of a some-type took each field as the shell's | case | checker_tokens/mend, pieces |  | — |  | diff |
| `fb86556bc` | 12-04 | a field read before its record was opened was not spent in the pattern's name: one token held twice | linear | checker_state/path_index |  | — |  | diff |
| `7cfe937a6` | 12-04 | a loop carried each local whole, a record beside the field taken out of it: one Stake joined to itself | linear | checker/loops | checker_asking/unify | — |  | diff |
| `b6564dad5` | 12-04 | a proof decided equality writes out, a bare tuple, was written back with no type | case | checker_tokens/proof_casts |  | — |  | diff |
| `bce0799ba` | 12-04 | `is_fact` read the class of the applied type, which for `Array(T, n)` is `T`'s, and waited on `T` | a2 | conversion/equality |  | — |  | diff |
| `aebe2c208` | 12-04 | at the end of a path a token that answered one request stayed a candidate of the next | linear | checker/meetings | checker_tokens | — |  | diff |
| `2a90e07c9` | 12-04 | a written entry whose type a later entry fixes was read in its turn, before its type was known | order | checker/call, checker_tokens/called |  | — |  | diff |
| `804c48175` | 12-04 | the closure proposed a call at another argument that a later binder's type reads; the rules refused it (LUS9003) | a1 | checker_search/equality |  | — |  | diff |
| `228e864d2` | 12-04 | the value read over a case's variable was typed only where the types differed; the closure built a call the rules refused (LUS9003) | a1 | writer/proof | checker_search/cases | — |  | diff |
| `bf1f0fc86` | 12-04 | two readers asked less than the text: a candidate of another root put in doubt unasked; a content taken as it was | case | checker_tokens/address, moves |  | — | two | diff |
| `befd8479c` | 12-04 | a `match` began its meeting before it walked its scrutinee | order | checker/expression, writes |  | — |  | diff |
| `2af0a2e6c` | 12-04 | decided equality had no rule of take or drop over append | library | std prelude |  | — |  | diff |
| `f60b31a89` | 12-04 | the decider of Full read a content only as it stood, not by the rules of Contents | case | checker_search/contents, equality |  | — |  | diff |
| `b3c10fb82` | 12-04 | a content asked empty was read only as `.Uninitialized` as it stood | case | checker_tokens/moves |  | — |  | diff |
| `2735f3652` | 12-04 | `clone` entered an `unbounded` loop holding no `Obligations` | library | std |  | — |  | diff |
| `7fbaf7e1c` | 12-04 | a binder read by a written entry given last was made in its turn, before the moves that fix it | order | typing/call |  | — |  | diff |
| `3d6ab0df9` | 12-04 | the type of a value headed by an unknown was read by no one in conversion, and by typing only under one application | a2 | conversion/convert | typing/writes | — |  | diff |
| `2ed7fde87` | 12-04 | the search's index read a `Placed` event as nothing where the replay ends the path there | a2 | checker_state/path_index | count/logged | — |  | diff |
| `94190b484` | 12-04 | an arm that is the same `match` again was dropped as "the same case", so `2 <= n` read as `Never` | wait | conversion/walk |  | — |  | diff |
| `cb028415d` | 12-04 | a move's instance was written before its call was announced, and the count read it as a value | order | checker_tokens/called |  | — |  | diff |
| `57191ecc5` | 12-04 | `occurs_as` left out only what `single` reads as a proof, less than conversion takes as equal | a2 | conversion/convert |  | — |  | diff |
| `23b4f1ff7` | 12-04 | `lend` did not bring the lemma of lists its cut reads | library | std |  | — |  | diff |
| `830ea9ac7` | 12-04 | `found_in_scope` read every ghost external as looked for in scope, `is_fact` only one that takes a value | a2 | conversion/equality |  | — |  | diff |
| `83a463708` | 12-04 | a request whose type holds a binder a default fixes was not answered with its moves | case | checker_tokens/stages, waiting |  | — |  | diff |
| `b121117f3` | 12-04 | the mend asked a field's token with no move in one place and with moves in another | a2 | checker_tokens/mend |  | — |  | diff |
| `ba537df42` | 12-04 | two pieces whose parts did not convert as they stand were read as no, where they wait on an unknown | wait | checker_tokens/sliced |  | — |  | diff |
| `187d43f69` | 12-04 | the matcher of a fact gave up at a call that reads a field of a variable, and conversion decided | case | conversion/judgment |  | — |  | diff |
| `6dc1186d3` | 12-04 | the mend read the token a shell names only where it is a local | case | checker_tokens/mend |  | — |  | diff |
| `da6d3703b` | 12-04 | a token the body writes entered a loop as a written variable and as carried too | linear | checker/loops |  | — |  | diff |
| `06307e358` | 12-04 | the search's index read a use as spending a path only on a prefix, the count on any part: `_` taken twice | a2 | checker_state/path_index |  | — |  | diff |
| `2e30274d7` | 12-04 | the mend found no token for a piece once a use took a field of the token the shell names | case | checker_tokens/mend |  | — |  | diff |
| `f128cd92f` | 12-04 | the refutation of an end that contradicts was logged after its branch had ended | order | checker/meetings |  | — |  | diff |
| `200f52653` | 12-04 | a scrutinee found at its weak head, the hypothesis read over it by quote, which keeps the call | a2 | checker_search/cases | typing/quote | — |  | diff |
| `7849e5231` | 12-04 | `drop` left open the Seen that `one_less` asks, and two tokens answered it | library | std |  | — |  | diff |
| `235a836ae` | 12-04 | the depth of a type made an atom of any bound under a binder, and a second reader in the search applied facts only outside | a2 | conversion/judgment, reading | checker_search/judgment | — |  | diff |
| `48aecb8d8` | 12-04 | the mend asked a spent named token at the field's type at the cut, before the writes | case | checker_tokens/mend | `2e30274d7` | — |  | diff |
| `ad1d9d937` | 12-04 | a crossing token's log was read off its type at the first end, which holds a variable of that end's scope | scope | checker/meetings | checker_asking/log_entries | — |  | diff |
| `134bb1e44` | 12-04 | a cell kept the step of a call that unfolded past a variable with no value, after a refinement gave it one | state | values/value, answers |  | — |  | diff |
| `1d5ac60a7` | 12-04 | a capture was judged by the locals whose type is a fact, not by facts in the fields of a record in scope | case | conversion/judgment |  | — |  | diff |
| `1d1707ec3` | 12-04 | what rests on a part that failed read every error of the statement, not only those on its path | case | checker_state/checker, path_index |  | — |  | diff |
| `9e8f389db` | 12-04 | a request left to defaults was kept on one binder, though its answer reads several | wait | checker_tokens/waiting |  | — |  | diff |
| `a8f2fa28f` | 12-04 | a local in hand at a hole's site was not in hand in the decided goal | case | checker (8 files), writer |  | — |  | diff |
| `f6c958ec8` | 12-04 | the rules did not know `with_address`, so an address it gave was not of its allocation | missing | conversion/addresses, rules/known |  | — |  | diff |
| `cdee004c1` | 12-04 | `written_fitted` dropped the part it typed; the replay refused it (PartDropped) | linear | writer/applied |  | — |  | diff |
| `1d5d88b81` | 12-04 | a call in a decided goal that asks how its site holds a local was judged again where no local stands | scope | typing/quote, writer/writes |  | — |  | diff |
| `abefd2e0f` | 12-04 | the goal lifted a call of a tracked function where it runs, not only where it is erased | case | typing/quote | `1d5d88b81` | — |  | diff |
| `b07ae3aa3` | 12-04 | whether a fact is over parameters was a mark each giver set (`Fact::over`), not read off its type | flag | conversion/judgment | checker_asking/unify, typing | — |  | diff |
| `2262fd3d6` | 12-04 | a range was cut at a count conversion alone compared, where arithmetic decides it | a2 | checker_tokens/relation, sliced |  | — |  | diff |
| `17bfdaa43` | 12-04 | unification wrote a solution at another type than its unknown's; the rules refused it (LUS9003) | a1 | checker_asking/unify |  | — |  | diff |
| `5a7a56fac` | 12-04 | `stream.lus` read its places through a cut access, then gave the whole back | library | std |  | — |  | diff |
| `b94fb364b` | 12-04 | the names a part writes were listed in the order first written, not in binding order | order | checker/writes |  | — |  | diff |
| `96609c6b8` | 12-04 | the fuel of a measure was entered by the default way, as a hypothesis, and every reader of hypotheses met it | default | checker_state/checker, checker/measure |  | — |  | diff |
| `bd871d228` | 12-04 | a call met its result after its entries were checked; the text says before | order | checker/expression, typing/call |  | — | two | diff |
| `5996a14b2` | 12-04 | the head of a loop wrote a kept value to be inferred, which the rules refuse of a function or a tuple | a3 | checker_asking/heads | writer/writes | — |  | diff |
| `0087b1c50` | 12-04 | a float literal took its word as it stands, not through the binding that names it | b | values/floats |  | — |  | diff |
| `4d38c3e66` | 12-04 | the checker searched a hole as the scope reads it, the rule read the goal the writer wrote later | a1 | checker_search/decided, writer/writes |  | — |  | diff |
| `cce41a09b` | 12-04 | the search decided arguments no answer needed, and a decision kept each part of a loop's head it met at its entry value | effect | checker_tokens/request | checker_asking/heads | — |  | diff |
| `4f4c3f685` | 12-04 | a piece's cast asked decided equality at `Array(T, k)`, not at the lists where `take` and `append` hold | case | checker_tokens/sliced, proof_casts |  | — |  | diff |
| `4394b55e8` | 12-04 | a `match` that waits was opened before it was compared, and waited on its scrutinee's body | case | conversion/convert |  | — |  | diff |
| `99cef2d44` | 12-04 | a declared call computed by its equation got its value at one step; every other holder read it as waiting | case | conversion/equation, spine |  | — |  | diff |
| `b5213775c` | 12-04 | a product or a quotient with an open part fell to its definition: 10^9 steps | cost | values/numbers |  | — |  | diff |
| `ab4a30620` | 12-04 | the walk of what stops a constant read every stuck `match` as an undecided path: LUS2034 for LUS2029 | case | count/constant |  | — |  | diff |
| `b4d4e91d0` | 12-04 | the replay read every function's body as reached, one written past a value no constructor builds too | case | count/replay |  | — |  | diff |
| `b80a45595` | 12-04 | a request the contradiction answers fixed an argument only where it was wholly an unknown | case | checker_tokens/lib |  | — | two | diff |
| `f855f02ea` | 12-04 | a loop in a loop read the address it hands out bare; the wait reached the statement's end (LUS9003) | unkept | checker/loops |  | — |  | diff |
| `61a41f511` | 12-04 | inside a loop a decision that waited was read as not known: doubt, no contradiction | wait | checker_tokens/request, address |  | — |  | diff |
| `9a1bbae1a` | 12-04 | a request taken up after it waited was read for a token alone; where it stands a fact answers it (LUS9003) | a2 | checker_tokens/waiting |  | — |  | diff |
| `3d6c566fa` | 12-04 | a loop's written variable entered by its name alone; the local outside still read as a live token | linear | checker/loops |  | — |  | diff |
| `580cdebc2` | 12-04 | a chain of rules that came back to its goal asked it again, until the budget | cost | checker_search/conditional |  | — |  | diff |
| `eb63271c6` | 12-04 | a condition with no decision was asked of the whole driver: one level of cases per rule, on one budget | cost | checker_search/conditional, cases |  | — |  | diff |
| `41fde6750` | 12-04 | a local function that is a definition of its own was closed only where the top-level statement ended | order | checker/definition, rules/ends |  | — |  | diff |
| `cda60a289` | 12-04 | a message wrote a binding with `else` by its constructors' numbers, a `match` without its field names | case | checker_report/printer |  | — |  | diff |
| `bf32445ca` | 12-04 | a step that read a refinement kept no cell, and every value over it was computed again at each read | cost | values/value |  | — |  | diff |
| `5865608b7` | 12-05 | the head of `constant e`'s type was asked as soon as `e` was walked; where a later part fixes it, it waited where nothing kept it | unkept | checker/expression, statements |  | — |  | diff |
| `798482141` | 12-05 | a local function in a block walked inside an attempt did not end at its statement | case | checker/definition, rules/ends | `41fde6750` | — |  | diff |
| `364cd50be` | 12-05 | a request waiting for its statement's end was pressed where a part of the statement ended, and gave its default early | order | checker_tokens/waiting |  | — |  | diff |
| `c85c191d6` | 12-05 | a meeting opened every part of a token's type that named a local inside, a local bound to a value too | case | checker/meetings |  | — |  | diff |
| `a721aece3` | 12-05 | the index checked whether a search stands in a dead branch only where it stands at a marked part | case | checker_state/path_index |  | — |  | diff |
| `21289e2c2` | 12-05 | a hypothesis that read a binder the goal opened escaped its scope in a proof by cases | scope | checker_search/cases, writer/proof |  | — |  | diff |
| `85cdcb6a0` | 12-05 | the printer wrote a default branch after `else`, which is no row | case | checker_report/printer |  | — |  | diff |
| `e4c515038` | 12-02 | the table of roles read only a definition's attributes, so a role before a forward declaration was declared twice | a2 | reduced/form | names | — |  | diff; subject `refactor` |
| `4abf4f81f` | 11-30 | a refusal of a declaration's class that the checker dropped left the block admitted | c | rules/ends, typing/declarations |  | — |  | diff; subject `refactor` |
| `bb3e1e45c` | 11-30 | the congruence of two records was written over the constructor as a function; the rules refused it (LUS9003) | a1 | checker_search/equality |  | — |  | diff; subject `feat` |

