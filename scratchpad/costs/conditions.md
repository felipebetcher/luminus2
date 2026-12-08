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

Across the goals of one statement the same questions are asked again
too: K.6, below.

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

Landed: `luminus_checker_goals`, `conditions_kept.rs`, read and kept by
`decided` in `conditional.rs`, its switch `Shortcuts::conditions`.

**What is kept, keyed by what, dropped where.** A level is the extent
of one goal the driver asks (`driver::proved`). `decided` keeps at the
innermost level each condition it proved, with its proof, and each it
refuted, with the hypotheses of the goal that asked and the refinement
in force; the stack is taken back to its mark when the level ends and
when an attempt is given up. It keeps no undecided condition, no answer
of a search that stopped, and no condition that names a local made
since its level began, as the proof of a condition before it in a
lemma's telescope. A lookup takes the answers of the condition's head
whose refinement is in force and whose hypotheses begin the asking
goal's, and converts each with the condition where the walk stands.

**Why an answer holds below.** A condition is decided over its goal's
hypotheses alone, and a part or a branch below only adds to them, so a
proof under some hypotheses is one under more, and so is a proof of a
negation. A sibling's answers are dropped before it is asked.

**A refuted answer answers only the negation's question.** A branch
whose hypotheses contradict those above it proves anything, a condition
refuted above among them, and the plain path then reads the rule it
gives. Read whole, a refutation would leave the rule out there. A probe
over the quick run, asking the plain path beside every answer that
would have been read:

| Kept | Plain path | Asks |
|---|---|---|
| proved | proved | 1,455 |
| refuted | refuted | 1,757 |
| proved | not proved | 0 |
| refuted | proved | 9: `computation/conditional.lus` 2 (`stepped_first`), `memory/cells.lus` 5, `memory/content_cases.lus` 2 |

The 9 are all of this case: in `stepped_first`, a branch under
`Not(10 <= 1)` proves `10 <= 1`. The branch is not closed before its
rules are met, since the driver asks the head's decider, whose rounds
ask the conditions, before the contradiction (`driver.rs`,
`proved_from`). Giving the refutation to the contradiction of the
branch would not make the answers one either: the contradiction asks
the arithmetic and the closure only, a condition may be proved by
another decider, and a branch closed so may prove a goal the plain path
does not. So the condition is asked where a refutation is read, and only
its negation is not: the branch reads the rule exactly where the plain
path does. Program: `computation/conditions_in_branches.lus`,
`refuted_above`, accepted with the shortcut on and off.

**What it gives.** Counted with `perf stat -e instructions:u` and a
probe at each ask of the procedures, a condition or its negation:

| | Before | Refuted for the negation only (landed) | Proved only | Every answer read whole |
|---|---|---|---|---|
| `array_list` (`constants/key_copy_of_a_library_call.lus`) | 126.4 G, 4,244 asks | 112.6 G, 2,107 asks | 128.9 G, 3,309 asks | 71.9 G, 905 asks |
| `library/stream.lus` | 174.5 G, 1,271 asks | 137.3 G, 861 asks | 166.7 G, 1,124 asks | 106.5 G, 598 asks |
| The quick run | 765.6 G, 8,373 asks | 711.8 G, 5,156 asks | | |

The asks a condition refuted above makes again, which fail before its
negation is asked, are most of the cost: answered whole, they would take
`array_list` from 112.6 G to 71.9 G. The lookup is 2% of the samples of
`array_list`, half of it the hypotheses of the asking goal.

## K.6: the same questions at several goals

Counted with a probe at each condition asked, printing the statement in
work, the goal and the condition, with the shortcut off:

| | Asks | Distinct by statement and condition | Asked again by another goal of the statement | Asked again by the same goal |
|---|---|---|---|---|
| `array_list` | 2,680 | 98 | 1,151 | 1,431 |
| `stream.lus` | 802 | 147 | 457 | 198 |

The questions asked again by other goals come from a few statements: in
`array_list`, `lend` 868 and `resize_to` 171; in `stream.lus`,
`write_memory` 176, `read_memory` 145 and `copy` 77. A statement asks
many goals, a hole and a decided proof at each step of its body, and
each goal is read with the hypotheses of its scope: the closure meets
the same calls of those hypotheses, and each match asks the same
conditions. In `lend` three goals ask the same 104 conditions in the
same order. So they are one by shape where the hypotheses are, and the
levels of K.5 do not reach them: the goals stand one after another, not
one under another, and a level's answers are dropped when its goal
ends. An answer found under some hypotheses holds for a later goal whose
hypotheses begin with them, as it does for a branch.

## K.7: the answers of the statement

Landed: the outermost level of each goal keeps its answers until the
next statement starts (`conditions_kept.rs`, `ConditionsKept::end`,
`statement_starts`), and a later goal of the statement reads them.

**What is compared.** A goal reads two things of its scope: the list of
its hypotheses (`Goal::hypotheses`, each a proof and its type, the
scope's outermost first, then a branch's, then the binders the goal
opened), and the tokens of the scope with their facts, through the
index of the scope (`luminus_checker_asking`, `unify.rs`,
`Hypotheses`), which no list shows. Between two goals of a statement a
block or a branch ends, a token is used up, a fact is given back, a
local is written. An answer of the statement is read where:

- the list it was found under begins the asking goal's: a slice
  compared, O(the hypotheses it was found under), O(1) where the two
  share their list; the asking goal's list is read once for each
  lookup, O(its scope), where an answer of the head is in force;
- the binders of the scope it was found in still stand under the
  numbers they were entered under: the binder at its last place still
  holds its number, one lookup (`scope_begins_with`), since a binder that
  leaves the scope or is entered again takes every binder after it.

A fact of one token holds of any token held, and one of two where they
were in hand together, which the uses before the later binding decide
(`token_facts.rs`): the same at every goal where both binders stand. A
local written is a new local. The answers on the path of the goal in
work are read with no lookup of the scope: they were found in it.

The answers are kept by head (`ConditionsKept::by_head`), so a lookup
reads the answers of its condition's head and no other.

**The probe**, over the quick run, before the scope was compared: for
each ask an answer of the statement would have answered, the answer
kept and the plain path's.

| Kept | Plain path | Asks |
|---|---|---|
| proved | proved | 188 |
| refuted | refuted | 248 |
| proved | not proved | 0 |
| refuted | proved | 0 |

Program: `computation/conditions_of_the_statement.lus`. `lost` proves a
condition in a block from a hypothesis of the block, and asks it again
after the block: refused, LUS3001, with the shortcut on and off; `kept`
asks it twice in one scope and is accepted.

**What it gives.**

| | K.5 | K.7 |
|---|---|---|
| `array_list` | 112.6 G, 2,107 asks | 112.4 G, 2,046 asks |
| `library/stream.lus` | 137.3 G, 861 asks | 133.4 G, 783 asks |
| The quick run | 712.4 G, 5,156 asks | 706.4 G, 4,726 asks |

Less than K.6 promised, for two causes, counted with probes:

- An answer of the statement is found under hypotheses the later goal
  does not have. Of the asks in `array_list` where an answer of the
  same head and condition stood, 86 failed the comparison, every one
  missing hypotheses it was found under (the fields of `held.self`
  opened by an earlier goal, an initialized cell); none had them all in
  another order. In `stream.lus`, 229, missing 5 to 10 each.
- Most of the asks left are of K.8. The conditions decided in the quick
  run: 770 proved, 561 refuted, 407 undecided, and 2,008 refuted before
  and asked again, since a refutation answers only its negation's
  question. In `array_list`, 1,241 of 1,723.

## K.8: a refutation read where nothing was added

Of the 2,019 refutations read in the quick run, 749 are read by a goal
whose hypotheses are exactly those the refutation was found under (the
same length, once the list begins with them) under the same refinement.
The plain path asks the condition there again, the question that failed
when the refutation was found: all 749 fail again. The 11 the plain
path proves are all read under more hypotheses, the branches of K.5. So
a refutation read where the list has its length and the refinement is
its own answers the condition whole, two comparisons of O(1).

## The rows that follow

| Row | Size | Ends at |
|---|---|---|
| K.5: the answers of the conditions of a goal kept at the level of its split | Done, above | — |
| K.6: the same sequence of questions at several goals read to the statements it comes from | Done, above | — |
| K.7: the answers of conditions kept for the statement, read by every later goal whose hypotheses begin with those they were found under, dropped where the statement ends | Done, above | — |
| K.8: a refutation read whole where the asking goal's hypotheses and refinement are those it was found under | Above: two comparisons of O(1); 749 asks of the quick run | the quick run from 4,726 asks toward 3,977, counted in instructions; the whole run says what it says now |
| K.8b: a refutation read whole in a branch that contradicts nothing above it | A design first: what tells it before the branch's rules are read | the 1,259 refutations read under more hypotheses, and the 11 of them the plain path proves answered as it answers them |
