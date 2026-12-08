# Where the cost of `library/stream.lus` and `std.array_list` goes

Row K.4 of `scratchpad/plan.md`. Counted on `box-node-815f9e98ec73ba53`,
8 December, at `0a8a10913`, with `perf stat -e instructions:u` on the
test binary, `perf record --call-graph dwarf`, and probes that print a
line at each event, not landed.

## Which checks

- `library/stream.lus` alone: 189.7 G instructions.
- `constants/key_copy_of_a_library_call.lus` alone: 126.8 G. The test is
  15 lines. Its run checks the modules `std.array_list`, `std.orders`
  and `std.trade`, and the cost is the check of `std.array_list`: in a
  run, a module is checked once, by the first program that reaches it,
  so this test pays for `library/array_list.lus` in the quick run.

Not the cause of `tagged.lus` (`tagged.md`): 5,830 and 3,373 decided
terms were read again at quotes, now skipped (`94396fdea`), with no
change in their cost; and K.2, which keeps the type of a closed term
whose walk began a lambda, takes `stream.lus` to 174.3 G and leaves
`array_list`.

## Where the samples are

| | `stream.lus` | `array_list` |
|---|---|---|
| Decided arithmetic (`checker_theories`, `decided::arithmetic`) | 66% | 62% |
| The rules with a condition (`conditional.rs`, `instances`, `applied`) | 54% | 56% |
| Each condition asked as a part of the goal (`Goal::part_asked`, `driver::part`) | 54% | 53% |
| Proof by cases (`checker_search`, `cases::split`) | 43% | 37% |
| A contradiction in scope (`contradiction::refuted`) | 53% | 45% |

## What repeats

A rule of computation with a condition is met at a call, and each of
its conditions is asked as a goal of its own (`conditional.rs`,
`decided`): the condition, and where that fails its negation. Where a
condition is neither proved nor refuted the goal is split on it
(`cases.rs`), and in each branch the goal is asked again, its rounds,
its instances and their conditions with it.

The conditions asked, by their text as a message prints them
(`printer::printed`), with the goal they are asked for:

| | `stream.lus` | `array_list` |
|---|---|---|
| Rules applied (`applied`) | 772, of 21 lemmas | 2,675, of 17 lemmas |
| Conditions asked | 802 | 2,680 |
| Distinct within each goal | 358 | 557 |
| Distinct by condition and goal text, across goals | 238 | 256 |
| Distinct conditions | 111 | 75 |
| Goals asking | 76 | 66 |
| Proved, refuted, undecided | 317, 409, 54 | 1,116, 1,440, 124 |

So most of what is asked is asked again for the same goal, in its
branches. Of the 2,123 repeats within a goal in `array_list`, 1,967
give the answer the first ask gave (796 proved again, 1,171 refuted
again); 92 undecided first are proved in a branch, as a split means
them to be; 2 refuted first are proved in another branch. In
`stream.lus`, 414 of the 437 repeats whose answer the probe paired. The most asked: `length(contents(held.items))
<= natural(index)` 353 times in `array_list`, `length(_) <=
natural(_.sum)` 81 times in `stream.lus`; in the goal of
`array_list` that asks most, each of its conditions 16 times. 1,512 of the 2,680 are
asked for a goal `Empty`, a contradiction looked for in scope.

Across goals: in `array_list`, 8 goals ask the same sequence of
questions, condition by condition, and 4, 3, 3, 3, 3 others; in
`stream.lus`, 6, 5 and 4.

A condition refuted first and proved later is of two sibling branches:
an answer found in one branch does not hold in another. What does hold
is an answer found further out: a branch adds a hypothesis and keeps
every one it is split under.

## The structure that is right

A condition decided under a set of hypotheses is decided under every
branch below it, which only adds to them: its answer belongs to the
level of the split where it was found, and is dropped when the search
leaves that level, not when it enters a branch. Asked again in a
branch, a condition that converts with one decided further out is read
there, its proof the one found, and only one undecided there is asked
again, where the branch's hypothesis may decide it.

z3 keeps each instance of a quantifier at the scope level it was made at
and every level below it: `push_scope` marks how many instances there
are, `pop_scope` drops those made since, and nothing else drops one
(`src/smt/qi_queue.cpp`, `push_scope`, `pop_scope`, `m_instances`,
`m_instantiated_trail`; read). Here the branches are attempts of the
driver given up and asked again, so what a level found is lost with
the attempt of the branch below it.

A branch reads the goal under its refinement, so a condition that
names the variable split is another value there, and converts with
the outer one only through the refinement. The answers kept are
therefore read by conversion, where the branch stands, not by equal
values.

## K.5: the answers kept at their level

A design; no code yet.

**What is kept, keyed by what, dropped where.** A level is the extent of
one goal the driver asks (`driver::proved`), with its scope (`in_work.rs`,
`Scope`: the hypotheses and the refinement in force). `SearchKept` holds
a stack of levels beside `in_work`; `proved` pushes one on entry and
truncates the stack to it on every path out, as `qi_queue` pops a scope.
`decided` in `conditional.rs` keeps in the innermost level each
condition it proved, with the proof step `named_part_of_procedures`
made, and each it refuted. It keeps no undecided one, which is what a
branch's hypothesis may decide, and no answer of a search that stopped,
which is no answer. A condition is found by its head, then by
`converts_where_it_stands` against each kept one of that head.

**Why an answer holds below.** A goal asked at level L reads its
conditions over L's hypotheses only (module top of `conditional.rs`,
What a condition is decided over). Each level below L is a part or a
branch of L's goal, and only adds to them: `Within` is cloned from the
level above and extended. A proof under some hypotheses is a proof under
more, and so is a proof of a negation. So a lookup reads the levels
whose scope the asking scope extends (hypotheses beginning with the
level's, and the same refinement or one that refines it further),
innermost first. It finds this once for each goal, not once for each
condition. The levels of a sibling branch are gone by then: the
2 answers in `array_list` that a sibling turns are never read.

**The refinement.** A split of a variable refines it in the branch. A
condition that names it is another value there, so it is read against a
kept one by conversion where the branch stands. The rule of `match`
checks the branch's term by the same conversion, so the kept proof
stands in it. A split on a decision, which is how a condition is split,
refines only its own decision variable, which no condition names: the
condition is the same shape, and the conversion answers on its first
comparison. Each lookup converts with the kept conditions of its
head at its levels, about 8 for a goal in
`array_list` (557 distinct over 66 goals). That makes at most about
20,000 conversions of a condition, against about 2,000 asks saved.
Each ask is one run of the procedures, about 25 M instructions here
(the asks are 53% of 126.8 G over 2,680 asks).

**It changes no answer.** A proved answer read where it does not hold
puts its proof in the term, and the rule that checks the term refuses
it: the check faults; it never accepts. A refuted answer read where it
does not hold leaves a rule out where it holds, so a goal is not proved:
a refusal the plain path does not make. A kept answer spends no budget
of splits, so near a bound the plain path may stop where the kept one
proves: a refusal by a limit, as `tagged.lus` stops on its steps with no
shortcut. The switch is `Shortcuts::conditions`; off, `decided` asks
every condition where it is met, as now. The whole run checks every
program under the tunings with and without shortcuts against the same
marks, so either wrong entry fails that program in the tuning with the
shortcut.

**Not starting the branch over.** A branch is a probe (`Typing::probing`
in `split_decision`), given up after. Only what held under its own
hypothesis is lost with it, and that is right to drop. What it does
again that was already done is the asks of the conditions at the level
above it, 53% of the samples. Reading the goal again, its rounds and
the matching of its rules is about 2% (the rules with a condition, 54
to 56%, less the asks). So the levels of answers are the branch not
started over, for the work the count shows repeating: the answer is
kept where it was found, and the branch takes it up. Carrying the same
levels to the closure and the arithmetic, so that a branch pushes its
literal on the goal's state as z3 does, would mean stating the
refinement to the closure as an equation, in place of computing the
goal under it. Every decider would then read the levels. Nothing the
count shows needs that.

**Size, and what it ends at.** About 150 to 250 lines: the levels in
`SearchKept` and their push and truncation in `proved`, the lookup and
the keeping in `decided`, the switch, and two test programs: one
whose goal is split on a condition, where both branches read an answer
found above them; and one accepted only if an answer found in one
branch is not read in its sibling, where it is false. Counted before
any code, by a probe that prints each ask's level and the level of its
first ask, so the estimates below become counts.
The asks go from 2,680 to about 700 in `array_list` and from 802 to
about 400 in `stream.lus`. In instructions, at the share of the asks:
`constants/key_copy_of_a_library_call.lus` from 126.5 G to about 80 G,
`stream.lus` from 174.3 G to about 125 G, and the quick run from
765.6 G to about 670 G.

## The rows that follow

| Row | Size | Ends at |
|---|---|---|
| K.5: the answers of the conditions of a goal kept at the level of its split | Designed, above, no code | the probe counted, then the code; the whole run and the closing run say what they say now |
| K.6: the same sequence of questions at several goals (up to 8 in `array_list`) read to the statements they come from | A reading | the statements named, and whether the questions are one by shape |
