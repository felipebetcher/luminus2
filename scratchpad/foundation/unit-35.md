# Unit 35: the facts of tokens and apartness

Branch `unit/35-facts-of-tokens`, from `origin/main` at `2125c17b`.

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

1. **The look (kernel).** A `tracked function` whose counted results
   give back each counted binder at its type, and give nothing else
   that is counted, changes no token. A call of it is a *look*, and a
   look is a term. Where nothing runs it counts nothing. It is
   admitted only where each token it takes is a variable held
   `tracked`, a different one at each binder, still in hand where the
   statement holding the look begins. The kernel checks this in the
   replay of the count, by a lookup on the slot of each local: the
   statement where its slot was filled, if any. So a hole can hold
   `bounded(.., access = h).fact` as a hypothesis, and the token `h`
   stays where it is. Nothing is written in front, nothing is renamed,
   and the same statement may still give `h` away (`(h = _, fact = _)`).
   Today such a call is LUS4021 (no term where nothing runs). The rule
   is read off the type, so any lemma of that shape a program writes is
   a look too. This extends what `held` does for a value in hand
   (`Known::Held`, `call.rs`, `held_in_hand`): a statement the kernel
   checks by lookup, not a move.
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

## Where it stands: not finished

Landed with this file: `tests/memory/allocations_apart.lus` (#965,
which `main` accepted already), and `memory.md`, Addresses, saying
"of every `Pointer` that runs", since `at_offset` names addresses at
any number.

Left, in order, for the next session of this unit:

1. **a4.1, on the branch `unit/35-held-bounded`** (`89f733fd`):
   `held_bounded` is stated where the arithmetic reads the number of an
   address in hand (`decided.rs`, `in_hand_bounds`), with
   `tests/memory/address_bound.lus`. The row's own program was wrong: an
   erased function, whose binder is held at `ghost`, so nothing is in
   hand; the test writes a function that runs. That branch passes every
   program of `arithmetic/` and `computation/`, and all of `memory/`
   but `bytes.lus`: `frozen_piece` gains a LUS2057 at line 101, at the
   tuple entry `low`. The proof of `value_piece`'s `below` now names
   `held_bounded(of)`, and the decided term written for it holds a
   binder of a type used once with no mark (`binders.rs`, `answer`,
   `Obligation::NotCounted`). Find which local `read_locals`
   (`decided.rs`) closes over there, and fix that at its cause. The
   warning's site and its fix (`ghost low` in an expression) are wrong
   too.
2. **Part 2, the look**, below.
3. **Part 3, the laws of apartness**, as planned above. The proof of
   `offsets_apart` has `natural_positive_factor_cancels_from_equality`
   in the prelude for its last step.

## Two defects met, owed by this unit

1. **`type_of_waiting` (kernel, `convert.rs`) matches a value it was
   not given forced.** An argument the elaborator left out is a solved
   unknown, and where a collection has written the solution in place
   the match succeeds; elsewhere it does not. So the range of the
   number of a fixed integer (`views.rs`, `range_of`) is stated under
   one tuning and not under the others, and the message of LUS3001
   names it or not. Program, which fails under
   `cargo test -p luminus_cli --test programs -- net=programs NAME`,
   which checks every tuning when a program is named:

   ```
   (Pointer, address) = std.memory;
   above_zero = function (p: Pointer(u64)) -> 0 < natural(address(at = p)) { _ }; //~ ERROR LUS3001
   ```

   The fix is one line, `let waiting = self.state.force(&self.work,
   waiting)?;` at its top (commit `4820802d`, reverted by `b8cb060d`),
   with that program in `tests/computation/`, which `check.sh` checks
   with collections at every turn. It waits on defect 2.
2. **The search of decided arithmetic does not end** on
   `tests/memory/aligned.lus`, `tagged`, once the range
   `natural(address(at)) < 2^64` is among its hypotheses, as the fix of
   defect 1 makes it. Even `--budget operations=10000000` is LUS9002.
   The problem is `n = 8q + r`, `r = 0`, `n + 1 = 8q' + r'`,
   `0 <= r' < 8`, `r' != 1` and `n < 2^64`. On the branch `r' >= 2` the
   one split that refutes is on `q - q'`. With every unknown bounded,
   branch and bound (`luminus_decide`, `bounded.rs`) may split `n` or
   `q` instead, one value at a time over 2^61. Where to look: the order
   of the bounded directions in `bounded.rs`, and whether the equality
   `n - 8q = 0` is used to eliminate `n` before any split, as the omega
   test does. Fix this, then land defect 1's fix.

## What part 2 needs in the kernel (read, not built)

- A `tracked` callee is no term: `action.rs`, `callee_verdict`, arm
  `Kind::Tracked`. A look (every counted result gives back a counted
  binder at its type, nothing else counted) is a term there.
- A call that is no term where nothing runs is LUS4021 in `count.rs`,
  `called`, and in `replay/runs.rs`.
- The kernel already has a look: `Given::looked` (`count.rs`), used by
  the tag of a `match` on an address (`tags.rs`). The replay
  (`replay.rs`, `held_position`) answers `At::Erased` before it reads
  `is_looked`, so a look where nothing runs is not checked today. In
  `replay/uses.rs`, `At::Looked` refuses where any use on the path took
  the token (`first_use`). A fact needs "in hand where its statement
  began", so that `(h = _, fact = _)` stands: a second kind of look,
  which compares the event of the use with the `Event::Begins` of the
  innermost statement around it.
- Distinct tokens (`apart(h, h)` proves `Empty`): check this in the rule
  of the call, beside `held_in_hand` (`call.rs`). Each argument at a
  counted binder of a look is a `Value::Local` held `tracked`, all
  different. `held_in_hand` is the shape to follow (`Known::Held`).
- The oracle: a new reason in `FaultKind` does not compile in
  `refusals.rs` until its mutant is said.

## Open

- How a look inside a lambda's body is read (part 2).
