# The reference

The programs the engine is checked against, and what the model says of
each. The model is `scratchpad/proof/Engine.v`; its search
(`scratchpad/proof/search/holes.sh`) runs each program here in every
order, and the Rust's tests run the same files.

- `programs/<what it is about>/<name>.program`: one program each, written
  by hand, with what the engine must say of it as a mark;
- `model/`: what the model says of each program, one file for each at
  the same path, `.model` for `.program`. `model/drawn/` holds the
  programs the search draws too, each beside its model. Nothing in
  `model/` is written by hand: `MODEL=1 ./holes.sh` writes all of it
  again, and nothing in `programs/`. A program added or changed is
  written by hand and its model by that run.

## A program

A file is S-expressions; `;` begins a comment to the end of the line.
Its first line is a comment that says what the program is. A line
`;~ MARK` says how block 0 must end, in every order:

```text
;~ ANSWER 5           block 0 answers the value 5
;~ ANSWER (next 3)    any value, written as below
;~ REFUSED            block 0 is refused, by the engine or by its rule
;~ FAULT              the run ends at a fault of the rules
;~ UNDECIDED          block 0 never ends
```

A program that is refused may add marks `;~ ROOT R`, each a root of
block 0's error, written as the model writes it (below): the search and
the engine check that the error holds each.

The rest is rules, `(rule CODE PATTERN RUN)`: the rule of the question
or action of that code, its arguments bound by the pattern. Code 10 is
block 0's question; a program with a rule 11 has a second block, whose
question it is, and one with 12 a third. What a code is, an action, a
choice and its stage, a question that asks itself from 0, a fact's join,
is the language's, written once on each side: `holes.ml` ("the
language") and `language.rs` here. In Rust a rule cannot give the
engine's refusal itself, `(taken-back)`; a program that does is read
and not run there.

### Values

| Written | The value |
|---|---|
| `5` | the atom 5 (a head with no parts) |
| `Nat`, `Bool` | the atoms 3 and 4 |
| `(List v)`, `(Pair a b)` | the heads 7 and 8 over parts |
| `(node h v ...)` | the head `h` over the parts; with none, the atom `h` |
| `(nest n h v)` | `v` under the head `h`, `n` times |
| `(next v)` `(thr v ...)` `(loop k)` `(sel v)` `(wrap v)` `(checked k)` `(asking k)` `(whole k v)` `(settled v)` `(rounding k)` | the values no head takes apart (`holes.ml`, "values") |
| `name` | what a pattern bound |
| `(list e ...)` | a list |
| `(nth l i)`, `(length l)` | the item `i` of a list, its length as an atom |
| `(decided d)` | the hole a decided hole is |

A pattern is a name, `_` (binds nothing), or a list of patterns, which
binds the items of a list, the atom 0 for an item the list lacks.

### Runs

Each form is a verb of Engine.v's `prog`, its last part what runs after.

| Form | The verb |
|---|---|
| `(ret v)`, `(refuse v)`, `(taken-back)` | `Ret`: an answer, the rule's refusal, the engine's |
| `(give r)` | `Ret` of the result `r` as it came |
| `(tell x v RUN)` | `Tell`: hole `x` is `v` |
| `(head x h RUN)` | `HeadOf`: `h` the head of `x`'s class as an atom, or the value where no head takes it apart |
| `(parts x ps RUN)` | `HeadOf`: `ps` the parts of `x`'s imitation |
| `(settled x v FOUND OPEN)` | `SettledValue` in a frame (`KnownBy`) of the rule's own stage: `v` the value `x` is settled at, else OPEN, where nothing gives `x` one by the stage of the choice the rule is, or after every choice where the rule is no choice's |
| `(known-by CODE BODY v FOUND OPEN)` | `KnownBy`: FOUND with `v` what BODY gives, else OPEN, where a barrier finds BODY still waiting at the stage of CODE |
| `(hole CODE ARGS x RUN)` | `MakeHole`: `x` the hole described by the code over the list ARGS |
| `(holes SITE ARGS (x ...) RUN)` | a `hole` for each name, the `i`-th described by SITE over ARGS and `i` |
| `(giving (x ...) (CODE ...) RUN)` | `(holes 0 (list) (x ...) (checks (CODE ...) (list x ...) RUN))` |
| `(check CODE ARGS RUN)` | `Post` where the code is an action, else `Require` of the answer 0 |
| `(checks (CODE ...) ARGS RUN)` | a `check` of each code, in turn |
| `(make-decided ARGS d RUN)` | `MakeDecided`: `d` the decided hole described by code 103 over ARGS |
| `(decide d v RUN)`, `(bound d v RUN)` | `Decide`, `Bound` |
| `(as-decided v d YES NO)` | YES with `d` the decided hole `v` is, else NO |
| `(attempt BODY v OK d NO)` | `Attempt`: OK with its answer, NO with its refusal, the engine's as 0 |
| `(try BODY)` | `Attempt`, its result given as it came: as a block's first step, its try |
| `(asks Q ARGS v RUN)` | `Ask`: a refusal given on as the refusal 0, the engine's as the engine's |
| `(ruled Q ARGS v OK r OTHER)` | `Ask`: OK with its answer, else OTHER with the result |
| `(fact-tell f v RUN)`, `(fact-at-least f v RUN)` | `TellFact`, `AtLeast` |
| `(fact-final f v RUN)`, `(fact-whole f v RUN)` | `FinalValue`, `WholeValue` |
| `(if (= a b) YES NO)`, `(if (hole? v) YES NO)` | a choice of the rule's own |
| `(let PATTERN e RUN)` | binds `e` |
| `(case v h ps YES NO)` | YES where `v` is a head `h` over the parts `ps`, else NO |

## What the model says

A `.model` file is S-expressions, one a line, values written as a
program writes them, with three more for holes: `(hole B (CODE ARG ...))`,
the hole of block `B` its maker described by that code over those
arguments; `(decided B (CODE ARG ...))`, a hole its rule decides; and
`(part HOLE HEAD INDEX)`, a part of a hole's imitation.

What every order ends with:
- `(block B VERDICT)` for each block, the verdict `(answer V)`,
  `refused` (the engine's refusal), `(refused-by V)` (the rule's) or
  `undecided`; or `(fault NAME)` alone, where the run ends at a fault;
- `(settled HOLE V)` for each hole Root made, `open` where it leads to
  no value;
- `(fact F V)` for each fact Root holds;
- `(left B (settled HOLE V) ...)` for each block that answers: each hole
  its group made, settled, at the step it leaves.

What the explanation comes to, the run that takes one step at a time by
the engine's names, for each block `B`:
- `(explanation B ROOT ...)`: the roots of the block's own work, each
  what it met and the places it rests on, the statement of each, `-` for
  a run of no place: `((clash 5) (- 60))`, `(unequal (-))`,
  `((unanswered (51 HOLE)) (-))`, `(cycle (…))`, `(unmet (…))`,
  `(stuck ())`, `(given-up (…))`; none for a block that answers;
- `(error B ROOT ...)`: the block's error, where it has roots: the roots
  at the least place, a run of no place after every place, of which the
  engine's order by structure takes one.

Or `(explanation (fault NAME))` alone, where the explanation ends at a
fault.

What is counted over the states that every order reaches, states alike
taken as one:
- `(states N)`: the states;
- `(meetings N)`: the meetings asked, a tell's or a decision's hole and
  value in its group, each once over all the states;
- `(equations N)`: the runs of the language's equation, each group and
  pair once;
- `(parts N)`: the part holes made, each group and hole once;
- `(barriers N)`: the barriers' decisions, one for each state and each
  group whose decision there is its barrier's.

## The store's cases

`store.cases` is what `Engine.v`'s store does on the states the search
reaches: each state's groups, the classes, canonical members, heads and
settled values of each view, and each tell, decision, read of a head,
fact told and equation kept that a task of the state could take, with
what it leaves. `scratchpad/proof/search/checks_store.ml` says each
line and writes the file (`STORE=1 CHECKS=0 EXPLAIN=0 DRAWS=0
./holes.sh`); the store's test reads it (`src/model_states.rs`).
