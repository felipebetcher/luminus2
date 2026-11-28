# Unit 35: the facts of tokens and apartness

Branch `unit/35-arithmetic`, from `origin/main` at `9b984114`.

## Rows and where each stands at the start

| Row | Program | Today |
|---|---|---|
| a5.18 | `a5/m2/checker_facts.lus` | LUS3001 at both holes: no fact is stated |
| a4.1 | `a4/m2/address_bound.lus` | LUS3001: `Bounded(p)` of a `Pointer` binder |
| a6.21 | two cells of one array apart, below | LUS3001: no law reads `at_cell` apart |
| #965 | `library/programs/allocations_apart.lus` | accepted already, by the type and by the `Frozen` each literal takes; it goes into `tests/` |

The program of a6.21, which I write:

```
(Pointer, at_cell) = std.memory;
cells = function (n: Natural, at: Pointer(Array(u64, n)), i: Natural, j: Natural,
                  first: i < n, second: j < n, differ: i != j)
    -> Not(Equal(at_cell(at, i), at_cell(at, j))) { _ };
```

## The mechanism

**A fact is a look at tokens, made where a hole reads what it speaks
of.** Three pieces:

1. **The look (kernel).** As built, below (Part 2, as built).
2. **The five roles.** `bounded`, `apart`, `agree`, `below_frozen` and
   `placed` of `memory.lus` become roles, each checked against its
   expected type (`roles.rs`). Their declarations do not change: each
   already takes its tokens and gives them back with the fact.
3. **Triggers (elaborator).** No fact is bound into the scope. A decider
   asks for the facts of the terms its reading meets. They come from
   the index of tokens that the scope already keeps (`unify.rs`,
   `Hypotheses`: `by_root`, `by_token_head`). This is the shape that
   `ranges` of views already has (`decided.rs`):
   - the arithmetic: an atom that is the part of a token in hand gives
     `bounded`, and `below_frozen` where a `Frozen` is at its address;
     an atom `address(at)` gives `placed` for each token at `at`, and
     `held_bounded` where `at` is a `Pointer` in hand (a4.1, which
     needs no look). Each is read again with the rest until a reading
     brings nothing new, as `ranges` is;
   - the closure: two address nodes it reads, each the address of a
     token of one type whose parts sum above 1, give `apart`; two
     contents of tokens at one address give `agree`; and the
     contradiction the driver asks of any goal looks at the tokens of
     one root (`by_root`), so that two whole accesses at one address
     contradict.
   A fact is stated of a token in the index of the scope where the
   statement begins. It is never stated of a token reached through a
   path, of an access `thaw` gave (`frozen.rs` marks it), or of a
   binder held at `ghost`, as `tokens.md` says. The premises `sized`
   and `above` are decided quietly (`tokens::prove`), and a fact whose
   premise fails is not stated.

**Apartness by the laws.** `addresses::relation` stays the one place
that tells two addresses apart. Today each kind of step gives three
things there (its relation, its cut, its mend). It gains a fourth: the
law that proves two such steps apart. The decider of `Equal` at a
`Pointer` type, where the driver opened `Not(Equal(p, q))`, reads the
two addresses (`addresses::read`) and asks `relation`. Where it answers
`Apart` at a step under a common prefix, the proof is that step's law.
A field is apart by the closure as today. A cell and a range are apart
by `offsets_apart` (below), whose premises are what `relation` decided
by the arithmetic.

## Library and model

- `memory.lus`: the five fact functions get `#[role(..)]`, and
  `offsets_apart` is added: two ranges of one array, at one count, at
  two starts, are two addresses. Its premises are `sized`, the bounds
  `i + k <= n` and `j + k <= n`, and `i != j`. It is a definition
  proved in the language from `address_offset` and `address_retype`
  (both externals, both with their row): equal addresses have equal
  numbers, by congruence through `address`. Two cells follow from it
  through `at_cell`. So no new external.
- `model/README.md`: the counts of `sh model/rows.sh --count` are 380
  externals and 49 rows owed at the start. The plan leaves both the
  same, since the five facts already have their rows. If the proof of
  `offsets_apart` needs the cancellation of a product by a positive
  size that the arithmetic does not decide, that is a lemma proved
  over `Natural`, not an external.

## Parts, each landing alone

1. **`Bounded` of a `Pointer` in hand (a4.1).** `held_bounded` as a
   hypothesis where the arithmetic reads `address(p)` of a local in
   hand. Also `allocations_apart` into `tests/memory/`, once I know what
   accepts it.
2. **The look and the facts (a5.18).** The kernel's rule, the five
   roles, the triggers. It is a change in how rules meet (a fact read
   where paths meet), so the meetings with every pair run before it
   lands.
3. **The laws of apartness (a6.21).** `offsets_apart`, and the fourth
   thing of each step kind in `relation`.

## Research: what I took and what differs

- Lean's `omega` adds facts of the atoms it meets: for each `↑(n : Nat)`
  it adds `0 ≤ ↑n`, and for `x / k` and `x % k` their bounds. It reads
  the hypotheses of the local context, but only those of its types.
  `simp` finds its lemmas through a discrimination tree keyed by the
  head of a term, so a lemma whose head never appears is never tried.
  SMT solvers instantiate a quantified axiom only when a term matching
  its trigger is in the e-graph (E-matching). **Taken:** the facts are
  keyed by the terms that set them off (a part, an address, a pair of
  addresses), and a hole pays for the terms it reads. This is already
  how views give their ranges here.
- Viper's Silicon assumes, when it inhales a chunk, that its permission
  is at most 1, and that it is apart from every chunk of the same field
  whose permission would sum above 1. VeriFast's auto-lemmas fire when
  a chunk is produced (`points_to` gives `p != 0`). Both do it eagerly,
  as path conditions that an SMT solver takes on trust. The separation
  facts are quadratic in the chunks, and nothing checks them. **Taken:**
  a fact comes from a token held, never from a name. **Differs:** here
  each fact is a term that the kernel checks, so a fact cannot be an
  assumption. Stated eagerly, `apart` costs every pair in scope, which
  is why it is made on demand.
- Iris states the same facts as lemmas that consume and give back
  (`pointsto_valid`, `pointsto_ne`) inside a proof that threads its
  resources. **Differs:** a hole here is a term in an erased position,
  so the look is what lets the lemma be read there without threading:
  the kernel checks by lookup that the tokens were in hand together.

## The coordinator's questions

1. **Where do the facts live?** Nowhere ahead of time. They are derived
   from the index of tokens that the scope already keeps for the
   search, keyed by the root of the address and by the former. A
   decider asks for them by the terms its reading meets. A hole that
   reads no part, no address and no pair of addresses pays nothing,
   whatever the number of tokens in scope. The cost is one lookup for
   each term read, and a fact made for each lookup that answers. What I
   took and what differs is under Research, above.
2. **What makes each fact true?**
   - `bounded`, `apart`, `agree`, `below_frozen` and `placed`: externals
     of `memory.lus` with their rows in `model/` (`access.v` proves
     `apart` and `apart_ranges`). Whether the tokens were held together
     is the kernel's own rule, the look.
   - The bound of a `Pointer` in hand: `held_bounded`, an external with
     its row; the kernel checks that the value is in hand
     (`Known::Held`).
   - Cells and ranges of one array apart: `offsets_apart`, a definition
     proved in the language.
   - Two allocations apart (the frame, a constant, a string): I will
     say which rule accepts `allocations_apart` today when part 1
     lands. If it is a law with no row, it gets its row there.

   Counts: 380 and 49 at the start; I expect 380 and 49 after.
3. **One reader or two?** One. `relation` is the only place that tells
   two addresses apart. Each kind of step gains its law, and the
   equality decider asks `relation`, writing the law where it answers
   `Apart`. Where the roots do not convert, the closure decides, and
   the token facts (`apart`) are what it reads there.
4. **What refuses each new mistake?**
   - A fact of a token not held, held at `ghost`, or reached through a
     path: the look's rule in the kernel. Each token is a variable held
     `tracked` and in hand.
   - The same token twice in one look (`apart(h, h)`): the look's rule,
     a different variable at each binder.
   - A fact read after its token moved: the look's rule, since the token
     must be in hand where the statement begins. The kernel reads the
     statement where the token's slot was filled.
   - A fact that outlives its token is no mistake. A fact is of values
     (a part, two addresses, two contents) and stays true once its
     tokens were held together: an address outlives its cell, and two
     allocations are never one address (`memory.md`, Addresses).

## Where it stands: open, part 1 landed, part 2 built and not passing

Landed: a4.1 and the arithmetic (part 1). Part 2 (a5.18) is built on the
branch `unit/35-the-look` and not landed. Left: finishing part 2, then
a6.21 (part 3).

### What fails on the branch, and what to do next

- The kernel's look (first commit of the branch) passed the net of
  programs over every program alone (475, 0 failed). The meetings with
  every pair were not run on it: run them before landing.
- With the triggers, `memory/bytes.lus` and `memory/index_record.lus` do
  not end in two minutes, and `memory/locals.lus` fails (LUS4031 at a
  branch of `known_branch`). Both come from the closure's triggers
  (`token_facts.rs`, `of_addresses`): with them off, each passes in the
  time of the base. On `locals.lus` it states 30 `agree` facts, of
  accesses that are not two tokens (a token seen twice in the index, or
  the access of a local's cell and a path into it); `looked_in_hand` now
  refuses a token whose type holds a frame mark, and that was not
  enough. On the other two no fact is stated before the limit: the scan
  itself is the cost, every question the search asks the closure
  quietly paying the accesses in scope squared.
- Next: state `agree` only from what is read, not from a scan of the
  accesses in scope: an index of the tokens of the scope by their
  content (beside `by_root` in `unify.rs`, `Hypotheses`), or `agree`
  only at two accesses found at one `Pointer` side; skip two tokens of
  one local where one path is a prefix of the other; and ask nothing of
  the closure's triggers on a question asked quietly by the search
  (`deciders.rs`, `Quietly`). Then the net of programs, the oracle over
  every program (baseline below), the meetings with every pair, and
  land.
- Oracle baseline on `main` before the unit: 693436 mutants, 0 failed;
  `UsedTwice` 11, `NoTermWhereNothingRuns` 44, `ErasedUsed` 175 refused.
  On the two programs of the look: `DoubleLook` 20 of 20, `UnheldToken`
  10 of 10, `LookedNotHeld` 2, `LookedTwice` 2.
- This machine lost `/tmp` and `~/.cache` (the build directory
  `compiler/target` links into it) at each restart of its server, and a
  run in the background with them: build with `CARGO_TARGET_DIR` under
  the home folder, and run each net in the foreground.

### Part 2, as built

- **One look in the kernel** (`luminus_kernel`, `looks.rs`). A tracked
  function whose type gives back each token it takes at its type, and
  nothing else counted, is a term where nothing runs (`Check::looks`, read
  at the call's arguments). The load of a tag is the same look where code
  runs (`tags.rs`). Both log one `Event::Look`; `Given::looked` and its
  arm in the replay are gone. The replay reads a look even inside a part
  where nothing runs (`owed_only`) and judges it in `replay/uses.rs`,
  `looked`: each token a place held in the program (`LookedNotHeld`,
  LUS4021), each once (`LookedTwice`, LUS4001), none used before the
  point the look needs them together (`UsedTwice`): where it runs, or the
  last of their bindings, by a clock of bindings and uses on the slots.
- **The rule** (`language/tokens.md`, A look): a look where nothing runs
  needs its tokens in hand together at some point of its path before it,
  not where its statement began. The last binding among them is that
  point whenever there is one, so this is the most a check can accept.
- **The facts** (`luminus_elaborator`, `token_facts.rs`): the five roles,
  stated as looks where a decider reads what they speak of (the
  arithmetic at a part or the number of an address, the closure at two
  addresses or a content). A fact of two tokens is stated where neither
  was used before the statement in work began (`index::spent_before`).
  A premise is stated only where it computes to a type of one value
  (`Check::one_value`): with `T` generic, or symbolic parts for `above`,
  the fact is not stated and the program calls the function itself.
- **A defect fixed**: the tag of a `match` on an address was read through
  a token held `ghost` where code runs, and the kernel took it (the
  arm `At::Looked` asked nothing of a binder not used once). The look's
  rule refuses it, `LookedNotHeld`; the oracle's `UnheldToken` writes it.
- **Oracle**: `DoubleLook` (a tracked call given one token variable at two
  binders) and `UnheldToken` (a token binder a tracked call reads made
  `ghost`). No refusal was narrowed. Counts over every program are in
  the landing report.
- **Model**: a row of "The forms the checker has built in" owes
  `look_earlier`. Counts unchanged, 379 externals and 49 owed.

### The coordinator's questions on part 2

1. One look. The tag read is a look where code runs. It gains the check
   that its token is held in the program (the defect above) and loses
   nothing: where nothing runs it reads the value its token's type names,
   and logs no look.
2. The rule is the section A look of `tokens.md`. Soundness: a move is
   `R ⊢ |={E}=> R ∗ P`; with `P` persistent (held `ghost` or `free`), the
   move may be taken at the last point `R` was held together and `□P`
   framed to the look (Iris `fupd_wp`, frame). Iris keeps the points-to in
   `pointsto_valid`; RustBelt's `&` reborrow gives the owner back;
   Viper's heap-dependent functions and VeriFast's lemmas read a
   permission and leave it. Here a hole threads nothing, so the kernel
   takes the step by a lookup in the count.
3. Accepted: a token given away earlier in the same statement or in an
   earlier one, a field of a record at any depth, two looks at one
   token. Refused, each with a way to write it: a token made in the same
   statement (bind it first: where nothing runs no token is made), a
   token inside a content (it is the access's, not held), a part of a
   token (cut it first; the cut is a move that costs nothing), one token
   at two binders (one token is not two). None is refused for ease.
4. Mutants: `UnheldToken` (a token from nothing), `DoubleLook` (one token
   twice), and the existing `UsedTwice` mutants with `after_split` of
   `tests/tokens/looks.lus` (a token kept after it was taken).
5. Facts live nowhere: derived from the index of tokens of the scope at
   the terms a reading meets. Apartness by the laws is part 3, below, a
   fourth thing of each step kind in `addresses::relation`, no second
   decider.

## Part 3, the laws of apartness (a6.21): not started

As planned above: `offsets_apart` in `memory.lus`, proved in the
language from `address_offset` and `address_retype`, with
`natural_positive_factor_cancels_from_equality` for its last step; and in
`addresses::relation` (elaborator), the law that proves two steps apart,
which the decider of `Equal` at a `Pointer` writes where `relation`
answers `Apart` under a common prefix. Its program is the one of a6.21 at
the top of this file. A session is changing `equality.rs`: merge first.
