# The model

The library of Luminus assumes facts about memory and about concurrency, each
an `external` of `library/`. This folder proves them: a development in Rocq
over Iris where each assumed fact is a lemma. This file is the trust
statement of those externals. For each one it gives its lemma and says where
the lemma states less than the `external`, and it says what the model itself
assumes. What each file of `theories/` holds is at the top of that file.
`CLAUDE.md` says how the model builds.

The logical root is `luminus`: `theories/a/b.v` is the module `luminus.a.b`.

## What the model assumes

**What it stands on.** Rocq, std++, Iris and Flocq, at the versions of
`luminus-model.opam`. Of gpfsl, the memory model ORC11 (`gpfsl.orc11`) and the
algebras (`gpfsl.algebra`), as the package installs them. The language and the
logic of gpfsl, iRC11, are copied into `theories/gpfsl/` from the commit
`48b7183f`, under the BSD licence of gpfsl (`theories/gpfsl/LICENSE`), and
changed there. The top of each file there says what it changed. Every rule
of the logic is a lemma over the steps of the machine: nothing is assumed of
the machine.

**What the machine is.** The language of gpfsl over ORC11, with six things
that the language of Luminus has and gpfsl lacks. A layer over the machine
of gpfsl could not say any of them, so the copy is changed:

- a compare-and-exchange that gives the value it found;
- an update in place, one instruction, that never fails;
- an access at `SeqCst` that reads the last write at that order;
- prophecies, as steps, with a proof that they cost nothing (`erasure.v`);
- a number for each address: blocks placed once, an allocation that may
  fail, and the addresses the machine exposed;
- bytes: a cell of ORC11 holds one byte, an access of several bytes is a
  step over several cells, and an atomic access of 2, 4 or 8 bytes is one
  step over them.

`theories/gpfsl/lang/lang.v` says what each step does.

**Where the machine is stronger than C11.** A store at `SeqCst` is put after
every store at `SeqCst` of the cell that was made before it, and a load at
`SeqCst` reads the last of them or a later write. RC11, and `stlr` and `ldar`
on Arm, allow two more outcomes. Thread 1 stores 1 in `x` at `SeqCst`, then 1
in `y` at `Relaxed`; thread 2 loads that write of `y` at `Relaxed`, then:

- stores 2 in `x` at `SeqCst`. RC11 lets the store of 2 be before the store
  of 1 in the order of `x`. This machine puts it after.
- or loads `x` at `SeqCst`. RC11 lets it read 0. This machine reads 1.

A proof sees both, through a token that the write of `y` carries. So:

- An instruction over a `SequentialCell` is the machine's access at
  `SeqCst`, and the target pays for the two cases: on arm64 `dmb ishld`
  before its read and `dmb ish` after its write
  ([Compilation](../language/compilation.md)). With both, `herd7` finds
  neither case on `aarch64.cat`. On x86 nothing is added.
- An access at `.Sequential` to a `Cell` is the machine's access at
  `AcqRel`: [Atomics](../language/concurrency.md#atomics) gives it what
  `.Acquire` gives of a read and `.Release` of a write, and nothing more. An
  access at `AcqRel` of ORC11 has every behaviour of one at `seq_cst` of
  RC11, so the target compiles it to `ldar`, `stlr` and their updates with no
  barrier.

The two cases are litmus tests for `herd7`, against `aarch64.cat`, against
`rc11.cat`, and against RC11 with its axiom of `seq_cst` replaced by
`acyclic (sb | rf | [SC]; (mo | rb); [SC])`.

**Soundness.** The lemmas are tied to the machine by one theorem,
`soundness_invariants` of `threads/soundness.v`:

```
Theorem soundness_invariants (A : Type) (e : expr) (φ : val → Prop) :
  (∀ Σ (Hm : memG Σ) (Ha : atomicG Σ) (Hc : cellG Σ) (Hl : levGS Σ code),
    mem_atom = A →
    ∀ tid, heap -∗ closed (Thread 0) -∗ vlwp tid ⊤ e (λ v, ⌜φ v⌝)) →
  safe e φ.
```

The premise is a proof of the program from the `Heap` and the `Mask` at
`.Top` of the first thread, with the lemmas of the model and the rules of the
logic. `safe e φ` says: start the machine with the one thread `e`, a memory
with no cell and no prophecy; after any number of steps of any thread, in
any order, no thread is stuck, and where the first thread has ended its value
satisfies `φ`. `soundness_threads` of `std/invariant.v` is the same with the
thread named, `soundness` of `adequacy.v` the same for a proof with no
invariant, and `soundness_erased` of `erasure.v` the same for the program
with its prophecies taken out. A stuck thread is undefined behaviour:

- a load, a store or a free of a cell that no allocation made, or of a block
  that was freed;
- a load that is not atomic and races with a store, and a store or a free
  that races with any access;
- an operator, a branch or a call on poison, the byte of a cell never
  written;
- an operator on words it is not defined on.

A cell that a value moved out of still holds its byte, so the machine does
not see that it is empty. That no program reads it is what the logic says:
`read` and `move_out` ask a full content.

**Axioms.** `assumptions.v`, `atomics/assumptions.v`, `threads/assumptions.v`,
`std/assumptions.v` and `waits/assumptions.v` run `Print Assumptions` on each lemma named in this
file. Each prints "Closed under the global context", but eight lemmas of
`rounding.v`, the seven of the arithmetic of floats and `root_bits_spec`
under the square root, which stand on the axioms of the real numbers of
Rocq's library, as Flocq does: `Classical_Prop.classic`,
`FunctionalExtensionality.functional_extensionality_dep`,
`ClassicalDedekindReals.sig_forall_dec` and
`ClassicalDedekindReals.sig_not_dec`.

**What a reading assumes.** The model reads a value of a type as a well
formed one: an integer of the model is a `Z` with a range, and an array value
has its length. Bytes alone do not fix that: `Reads` holds of the bytes of
`256` at `u8` as of those of `0`, and an array value of the wrong length does
not lie apart. A value of the library is a value of its type, as
`length_of_bytes_is_size` of `bytes.lus` reads it.

**The rule of waits.** `waits/` proves the rule of a turn that waits
([Waits](../language/concurrency.md#waits)) over an abstract system of
threads, frames, activations and signals, and then over a machine that
carries that system as its ghost state.

- `no_fair_infinite_run` of `waits/termination.v`: no run of the system that
  is fair, and in which every set signal becomes visible, is infinite. A turn
  that waits gives the next turn of its loop a rank below the ceiling of the
  loop: the rank of the frame that entered it.
- `rule_as_written_does_not_end` of `waits/counterexample.v`: where the next
  turn of a wait has no bound, a run is fair, waits only on unset signals,
  and never ends.
- `machine_no_fair_infinite_run` of `waits/bridge.v`: the machine of
  `waits/machine.v` has no fair infinite run from a program in which a
  thread that ends has no frame left. It is the machine of `lang.v` with the
  ghost state of the system beside its state; each ghost step is a step of
  the system, and the ghost steps of a run, in order, are a run of the
  system. Every other step of a thread makes the weight of its program go
  down. A turn that waits spends an observation of its signal: a load that
  read the signal unset when it was. So once a signal is set, waits on it
  stop, and the theorem assumes no visibility of stores.

- `waits_end` of `waits/adequacy.v`: a program proved in the logic of
  `waits/logic.v`, from one thread with its frame and ending with no frame,
  has no fair run that is infinite. `waits_safe` gives what
  `machine_no_fair_infinite_run` asks: the program is safe, and a thread
  that has ended has no frame left. A proof in gpfsl of plain code, code
  with no ghost operation, is a proof in that logic (`wp_plain`).

The ghost operations are an expression of the machine, `Ghost` of `lang.v`,
because the run of the system has to be read off a run of the machine with
no choice left. A refinement carried by the weakest precondition, as Trillium
does it, asks that a step of the program be related to finitely many steps of
the model, and a call here takes its rank from an infinite order; and it
builds the infinite run with König's lemma, which needs an axiom. The machine
of `lang.v` has no step for `Ghost`, so its logic and the erasure of
prophecies stand as they are, for every program.

**What the rule of waits asks of the code the compiler emits.** A program of
`waits/machine.v` ([`program`](theories/waits/machine.v)) applies a closure,
makes a thread, leaves a function, and makes, sets and observes a signal only
by a ghost operation. An `App` applies only a function written where it is,
as `let` does. Each ghost operation has its rule in `waits/logic.v`, and what
the rule asks is what the code must make true where it emits the operation.
A rank and a level are lists of naturals that the program computes, compared
by `shortlex`. A signal is named by the location of its flag, so that every
value the program holds is one it holds with its ghost operations taken out. Each operation but a return names `rest`, the rank the turn of
the current frame goes on with, and `rest` is below the rank of that frame.

- A call, `wp_call`, names the rank `r` of the callee and the flags of the
  signals of the loop it enters, each of them made. `r` is below the rank of the caller.
  The callee's frame starts an activation whose ceiling is the caller's
  rank.
- A turn of a loop that goes down, `wp_self_call`, names a rank `r` below
  the rank of its frame.
- A turn that waits, `wp_wait`, names the flag of a signal of the activation
  of its loop and spends an observation of it. The level of the signal is below
  the level of every signal the thread owes. Its rank `r` is below the
  ceiling of the activation: the rank of the frame that entered the loop,
  not that of the turn.
- A return, `wp_return`: the last frame of a thread returns only when the
  thread owes no signal.
- A spawn, `wp_spawn`, names signals the parent owes and gives them to the
  child, which starts with one frame of a rank `r` below the parent's and
  ends with no frame.
- A make, `wp_make`, names a flag the program allocated and the level of
  the new signal, which the thread then owes, unset. It spends the metadata
  token of the flag for `waitsN`, which the allocation gave, so that no flag
  names two signals; it returns the flag.
- A set, `wp_set`, names the flag and carries one atomic instruction of
  memory, the store that sets it, so that the store and the set are one
  step.
  The thread owes the signal, which is unset, and owes it no more.
- An observation, `wp_observe`, names the flag and carries one atomic
  instruction of memory, the load of it, and the value that says the signal
  is unset. Where
  the load gives that value, the code proves the signal unset, and gets an
  observation for one wait. A load that gives another value gets nothing.

**What the model does not cover.**

- Liveness of the machine of `lang.v`: that a loop of a program ends, that a
  wait comes back. A wait on another agent is no step of the machine. What
  stands between it and `waits_end` is not proved: that a run of a program
  of `lang.v` is a run of `waits/machine.v` with its ghost operations taken
  out. The erasure takes a call, a turn and a wait to `App`, a spawn to
  `Fork`, a make to its flag, a set and an observation to their
  instruction, and a return to its operand, a step the run of `lang.v`
  does not take. Two things make the proof longer than the erasure of
  prophecies in `erasure.v`:
  - the memory may hold a closure whose body has ghost operations, so the
    erasure maps values and the memory too, as `erasure.v` does with
    `erase_val` and `map_global`;
  - `waits_end` reads a run as a function from the step to the
    configuration, and Rocq gives that function with no axiom only where
    each configuration is computed. So the lift is a function: from a
    configuration of `waits/machine.v` and the step of `lang.v` of its
    erasure, it finds the redex, takes the ghost steps before it, and takes
    the step of the redex with the outcome of the step of `lang.v`; a lemma
    shows that this is a step of `waits/machine.v`. That a next
    configuration exists, or is unique, gives no function.

  The logic of `waits/logic.v` is that of the machine's base steps, with
  views written out.
  An observation must read the flag of an unset signal only while it is
  unset, which a load at `.Sequential` gives; a load at `.Acquire` may read a
  stale value, and gives it only where stores become visible.
- A thread that runs without end owing nothing: in `unbounded` code, or in
  a server loop, whose turns each do an observable event or make a limit go
  down (`language/values.md`, How it ends, 4). Every thread of
  `waits/system.v` ends. That such a thread stops no wait of another, since
  it owes no signal, is not proved, nor that a server loop's events are
  events of the machine: the model keeps no trace, and only a function that
  runs makes an event `Observable` holds of, which the library says and
  nothing checks.
- The system: no descriptor, no clock, no environment, no step the system
  or the kernel takes. The externals of `system.lus` have no lemma; its
  section says what each owes.
- Choice of `classical.lus`.
- A type that holds itself through a `positive` argument, as through the
  `Get` of a `Trade`. Its reading is not the union of its approximations
  (`trade_reading_not_chain`). The least fixpoint of Iris asks only that
  the reading keep entailment inside the logic, which it does, but it is
  not known to be timeless, which `ty_rep_timeless` asks; and the `Get` of a
  trade is a code, which is a finite tree.
- A type that mentions itself through an invariant. `recursive.v` proves the
  reading of a type that mentions itself through a token, but a code of a
  type in `invariants/tokens.v` is a finite tree, so an invariant whose
  content holds an access to a cell of such a type has no code.

## How a row is read

Every `external` of `library/` has one row, in the section of its file, and
`rows.sh` holds it: it fails where an external has no row or a row names one
that is gone, and the hook in `.githooks/` runs it on what each commit
stages. An `external` is of one of these kinds:

- **a name**: a type, a token or an erased function. It has no statement to
  prove. The model gives it a reading, a definition, which the column
  "Lemma" of its row gives.
- **an instruction**: it runs, and the backend emits it.
- **a call to C**.
- **a fact**: an erased function whose result is an equation or an order.
- **a move**: a tracked function, which takes tokens and gives tokens.
- **the checker**: it runs in the checker only.

An instruction, a call to C, a fact and a move are assumed, and each owes a
lemma. The column "Statement" says how the lemma stands against the
external:

- **same**: the binders, the premises and the result of the external, read as
  below. A premise that the proof does not use is in the column "Not used".
- **less**: a lemma is there and its statement is not the external's. The
  note says what differs.
- **none**: no lemma.

**The form of a statement.** A binder of the signature that is in the
program or erased is a variable of the lemma. A token taken is on the left
and a token given on the right. A proof the signature takes, such as
`inside: i < n`, is a hypothesis of the lemma. An equation the signature
gives is in what the lemma concludes.

- **An instruction** is a specification of its steps, for every thread `tid`
  and every mask `E` that holds `histN`:
  `tokens taken -∗ (∀ result, tokens given -∗ Φ result) -∗ WP e @ tid; E {{ Φ }}`.
  An instruction on a value of several cells has `loads` or `stores` in the
  place of the `WP`. The lemma says that the steps are not stuck.
- **A move** is an update with no step, `tokens taken ⊢ |={E}=> tokens given`,
  for every mask `E` that holds `memN`. Most are proved as the entailment
  `tokens taken ⊢ tokens given`, and the moves of the whole access that
  change its marks or its erased part as `⊢ |==>`: both are stronger. A cut
  and its mend are the two directions of one `⊣⊢`. A move on an invariant
  that any thread opens holds the mask that a step lends (see the thread
  that runs, below).
- **A fact** is an entailment into the fact, `tokens ⊢ ⌜fact⌝`, which keeps
  the tokens. An instance of a judgment at a declared former
  (`language/theory.md`, What a type is made of) is a fact of the class of
  the model at the reading of the former: `Objective` is Iris's
  `Objective` of the reading, and a premise the instance takes is the
  class at the reading of the argument. `below_frozen` opens an invariant, so it is an update that
  gives the access back with the fact.

A value of `T` that a function takes or gives is its words `ws`, with
`ty_rep v 1 ws`, and is filled, `ty_filled v`: `held` of the prelude says it.
A lemma that gives a value gives a filled one: `read`, `move_out`, `read_at`
and `move_out_at` give the value of a content that `Full` makes filled;
`device.read` gives `ty_filled`; every other instruction and call to C gives a
run of bytes, whose `ty_filled` holds of every value. `threads.join` gives the
words the thread left with its family `Q`. A lemma that does not use that a
value it takes is filled does not ask it, which is stronger.

A lemma has the premises of its signature, all of them and no other. The
logic is affine: a lemma may drop a token. So a premise that is there only to
keep a token from being dropped is in the lemma and is not used. The same of
a bound that keeps an address inside its array: the machine adds any offset.

## Data of the library that the model reads

`Part`, `View`, `Write`, `Region`, `Heap` and `Device` are data of the
library, with the functions over them. A reading of data is sound only where
it agrees with the functions the library defines:

- **`Part`** is read as the `Qp` `part_top(p) / part_bottom(p)`
  (`std/parts.v`). The reading is a bijection onto `Qp` (`part_q_inj`,
  `part_q_onto`), takes `part_sum`, `part_half` and `part_of` to `+`, `/ 2`
  and `*`, and `PartLe` and `PartLt` to `≤` and `<`.
- **`View`** and **`Write`** are read as views of ORC11 through an encoding
  into stamps (`atomics/view_data.v`): `In(v)` is `⌜canonical v⌝ ∗ ⊒(decode v)`,
  `At(P, v)` is `@{decode v} P`, `Acquires` and `Releases` are `▽{tid}` and
  `△{tid}` of `⊒(decode v)` with `⌜canonical v⌝`. A `ViewLessOrEqual` that a
  lemma takes reads as `⊑` of the decodings; one it gives is the order of
  stamps, the larger view being the encoding of a view of the model. Every
  move of `views.v` and `cell.v` is proved again over this reading, so no row
  of `atomic.lus` changes.
- **`Region`** and **`Heap`** need nothing: the machine has one allocator, so
  an `Allocation` of either region is `alloc`, and `Heap` is `True`.
- **`Device`** needs nothing: `Device(at, part)` is `device T l q`, which is
  `True` (`std/device.v`).

## The count

`sh model/rows.sh --count` prints the count of the externals of each file,
by kind and by statement, and the externals whose statement is less or none.
Each row below says why.

## Polarities

A declared former may state how its values hold the argument of a binder,
`#[polarity(T = p)]` (`language/theory.md`, What a type is made of), and
positivity reads it (`language/syntax.md`, Inductive types). A type may then
stand in its own fields through the former, so a polarity stated wrong makes
a type that proves `Empty`. Each one stated is part of the assumption of its
external, and owes a lemma on the reading of the former:

- `contained`: the reading, as a map from the reading of the argument, keeps
  entailment and goes through the union of a rising chain: `F_mono` and
  `F_chain` of `recursive.v`, which `chain_fix_unfold` turns into the
  reading of a type that holds itself through the former;
- `positive`: the reading keeps entailment, also inside the logic, as a
  function type keeps its result. It need not go through the union of a
  rising chain, and the wand of a `Trade` does not
  (`trade_reading_not_chain`), so `chain_fix_unfold` reads no type that
  holds itself through a `positive` argument (What the model does not
  cover);
- `unused`: the reading reads the argument through its layout alone, which
  is computed before any reading, as `access_uninit_shape` of `recursive.v`
  says of an empty cell;
- `negative`: no rule reads it as more than a binder no polarity names, so
  it owes nothing.

`rows.sh` holds every `#[polarity]` of `library/` to one row here, by its
file, its former and its binder, and every row to a polarity stated.

| Former | Binder | Polarity | Lemma | File | Statement |
|---|---|---|---|---|---|
| `memory.Pointer` | `T` | unused | `ref_size` | `types.v` | same |
| `prelude.Array` | `T` | contained | `array_reading_mono`, `array_reading_chain`, with `array_reading_rep` | `types.v` | same |
| `trade.Trade` | `Give` | negative | | | |
| `trade.Trade` | `Get` | positive | `trade_reading_mono`, `trade_reading_mono_inner`, with `trade_is_reading` | `std/trade.v` | less: keeps entailment, and does not go through the union of a rising chain (`trade_reading_not_chain`) |

## `memory.lus`

`size` and `align` are definitions of the library over `layout`, read as
`ty_size` and `ty_align`. `retype` is the identity on locations: a location
has no type. `at_cell` is `retype` of the range of one cell, read as
`at_cell T l i`, `l >> (i * ty_size T)` (`at_cell_retype`, `cell_fits`).

| External | Kind | Lemma | File | Statement | Not used |
|---|---|---|---|---|---|
| `Pointer` | name | `ref T`: a location, where a cell of `T` ends below `2^64` (`fits_at`) | `types.v` | | |
| `Access` | name | `access` | `types.v` | | |
| `one_value_of_access` | fact | `token_one_value`, at the reading `access_token T l c p` of an `Access` in a content, a `token` whose carrier is `unit` | `builtin.v`, `types.v` | same | |
| `fractional_of_access` | fact | `split_part`, `join_part` | `access.v`, `types.v` | less: the instance is the pair of these two moves, `split_part` taking `Splits T`, the premise. The library states it: defined over them, it would capture `content` | |
| `Frozen` | name | `frozen` | `frozen.v` | | |
| `Shell` | name | `shell_named`, at a record, at the family of `Access`; at another family, none: its reading is what the instance of `Shelled` of that family assumes | `builtin.v` | | |
| `fractional_of_shell` | fact | `shell_split`, at a record; `variant_shell_fractional`, at a variant | `builtin.v`, `variant_cells.v` | same, at the family of `Access`, which the left side of `whole` names: Iris's `Fractional` of the reading, at every `taken` and `kept`, whatever the content holds; at another family, the right side, none: owes that a shell of a family that splits splits, which the instance of `Shelled` of that family assumes | |
| `at_offset` | name | `at_offset` | `types.v` | | |
| `Exposed` | name | `exposed`: the address is in the set the machine exposed, and its type has a size | `numbers.v` | | |
| `Allocation` | name | `alloc` | `types.v` | | |
| `one_value_of_allocation` | fact | `token_one_value`, at the reading `alloc_token T l p`, a `token` | `builtin.v`, `types.v` | same | |
| `objective_of_allocation` | fact | `block_objective`, of the `block` that `alloc` is | `invariants/tokens.v` | same | |
| `heap_instance` | name | a `gname` at which no ghost state is allocated | | | |
| `Frame` | name | `frame` | `builtin.v` | | |
| `Text` | name | `str`, the bytes before the zero that ends them; at an access `str_access`, at a `Frozen` `str_frozen` | `std/static.v` | | |
| `text_of` | name | `text_of`: the bytes before the first zero | `std/static.v` | | |
| `static` | the checker | | | | |
| `read` | instruction | `read` | `instructions.v` | same | that the value of `full` is filled |
| `move_out` | instruction | `move_out` | `instructions.v` | same | that the value of `full` is filled |
| `write` | instruction | `write` | `instructions.v` | same | |
| `read_at` | instruction | `read_at` | `instructions.v` | same | `inside`, that the value of `full` is filled |
| `move_out_at` | instruction | `move_out_at` | `instructions.v` | same | `inside`, that the value of `full` is filled |
| `write_at` | instruction | `write_at` | `instructions.v` | same | `empty` |
| `index` | instruction | `index`, with `at_cell` | `instructions.v`, `types.v` | same | `inside` |
| `slice` | instruction | `slice`, with `at_offset` | `instructions.v`, `types.v` | same | `fits` |
| `offset_of_offset` | fact | `at_offset_at_offset` | `access.v` | same | |
| `offset_whole` | fact | `at_offset_0` | `access.v` | same | |
| `offset_zero_is_retype` | fact | `at_offset_0`, with `retype` the identity on locations | `access.v` | same | `within` |
| `retype` | instruction | `retype_spec` | `std/memory.v` | same | |
| `retype_same` | fact | `retype_same` | `std/memory.v` | same | `fits` |
| `retype_retype` | fact | `retype_retype` | `std/memory.v` | same | `first`, `second`, `both` |
| `address` | instruction | `address_spec`, with `addr` | `numbers.v` | same | |
| `address_retype` | fact | `address_retype` | `std/memory.v` | same | `fits` |
| `address_as` | name | the identity | | | |
| `address_as_number` | fact | `address_as_number` | `std/bytes.v` | same | |
| `address_offset` | fact | `address_offset` | `numbers.v` | same | `within` |
| `size_word` | instruction | `size_word_spec`, with `ty_size` | `numbers.v` | less: the lemma asks that the size is below `2^64`, which the backend checks at the instance | |
| `align_word` | instruction | `align_word_spec`, with `ty_align` | `numbers.v` | same | |
| `decide_address_equal` | instruction | `eq_ref_spec`; of two live cells, `numbers_apart` | `numbers.v` | same | |
| `decide_address_not_equal` | instruction | | | none | |
| `with_address` | instruction | `with_address_spec` | `numbers.v` | same | `not_null`, `fits` |
| `outer` | instruction | `outer_spec`, with `at_field` | `numbers.v` | same, in the form `Outer` the checker writes: `at` is `at_field l o`, the field at the offset `o` of the record at `l`, and the result is `l` | `field`, `is` |
| `with_address_same` | fact | `with_address_address` | `numbers.v` | same | `not_null`, `fits` |
| `with_address_twice` | fact | `with_address_with_address` | `numbers.v` | same | `first`, `first_fits`, `second`, `second_fits` |
| `expose` | instruction | `expose_spec` | `numbers.v` | same | |
| `from_exposed` | instruction | `from_exposed_spec` | `numbers.v` | same | |
| `leak` | move | `leak` | `heap.v` | same | |
| `split_allocation` | move | `split_alloc` | `heap.v` | same | |
| `join_allocation` | move | `join_alloc` | `heap.v` | same | |
| `allocate` | call to C | `alloc_spec` | `heap.v` | same | `instance`, `fits` |
| `allocate_array` | call to C | `alloc_array` | `heap.v` | same | `instance`, `fits` |
| `resize_array` | call to C | `resize_array` | `heap.v` | same | `spare`, `instance`, `fits` |
| `deallocate` | call to C | `free` | `heap.v` | same | `instance` |
| `deallocate_array` | call to C | `free_array` | `heap.v` | same | `instance` |
| `deallocate_libc` | call to C | `free_libc` | `heap.v` | same | |
| `move_array` | call to C | `move_array` | `heap.v` | same | |
| `cell` | instruction | `local_begin` | `builtin.v` | same | |
| `end_cell` | instruction | `local_end` | `builtin.v` | same | |
| `alloca` | instruction | `alloca`: the cell of a local of `Array(T, nat(count))`, empty, ended by `local_end` | `builtin.v` | same | |
| `forget` | move | `forget` | `access.v` | same | that `T` is of class `free` |
| `spread` | move | `spread` | `access.v` | same | |
| `gather` | move | `gather` | `access.v` | same | |
| `split_part` | move | `split_part` | `access.v` | same | |
| `join_part` | move | `join_part` | `types.v` | same | |
| `cut` | move | `cut` | `access.v` | same | |
| `mend` | move | `mend` | `access.v` | same | |
| `as_cell` | move | `as_cell` | `access.v` | same | |
| `as_array` | move | `as_array` | `access.v` | same | |
| `freeze` | move | `freeze` | `frozen.v` | same | |
| `thaw` | move | `thaw` | `frozen.v` | same | |
| `bounded` | move | `bounded` | `access.v` | same | |
| `apart` | move | `apart` | `access.v` | same | |
| `agree` | move | `agree` | `access.v` | same | |
| `below_frozen` | move | `below_frozen` | `frozen.v` | same | |
| `placed` | move | `placed` | `numbers.v` | same | |
| `text_address` | instruction | `text_spec` | `std/static.v` | same | |
| `text_frozen` | fact | `text_spec` | `std/static.v` | same | |
| `constant_address` | instruction | `constant_spec` | `std/static.v` | same | |
| `constant_frozen` | fact | `constant_spec` | `std/static.v` | same | |
| `no_mask_of_access`, `no_mask_of_shell`, `no_mask_of_allocation` | fact |  |  | none: `NoMask` is `True` in the model (`prelude.lus`); `no_mask_of_shell` asks it of the token of its family |  |

- `retype` gives the word it is given, which is no step: its lemma is an
  entailment between two readings of the words. `fits` is used there: the
  bound of a `Pointer(T)`, `fits_at (ty_size T) l`, gives the bound of `U`,
  whose cell is no larger.
- The points-to of the machine has no part that is given up for ever, so
  `Frozen` is an invariant that keeps some part of the access, and `thaw`
  and `below_frozen` are updates under a mask.
- `Allocation(at, by, part)` is `alloc` at both regions: the machine has one
  allocator. `deallocate_libc` is the step of `free`, with no `Heap`.
- `join_part` of two whole accesses to a cell of no size, whose content holds
  a token with no part, gives one access at part 2 with one content: one of
  the two tokens is dropped. The logic does not see it; the count of the
  checker does, if it ever proves the two addresses equal.
- `numbers_apart` says more than [Operators](../language/values.md#operators):
  `==` on the addresses of two live cells decides whether they are one cell.
  `eq_ref_spec` is the rule of the language, which compares numbers.
- The lemmas of `index`, `slice` and `with_address` use none of the premises
  that bound a number: the machine adds any offset. The premises are what
  keeps every `Pointer(T)` such that its number plus `size(T)` is below
  `2^64`, which the reading of `Pointer(T)` carries (`fits_at`): without
  them a field of a record at `2^64 - 8` would have the number zero, and
  `.Some` of it would be the word of `.None`.
- Static data is the work of the loader before the first step. The model
  has no loader, so that work is a program: `text_spec` and `constant_spec`
  allocate the cells, store the bytes or the words, and freeze the access,
  and the address is the result. The address is a function of its key: the
  backend lays out each key once, and every mention is that one address.
  `constant_spec` takes the words of the value with `ty_rep`, as every
  value a function takes.
- `text_frozen` gives its `Frozen` for every list of bytes, a zero among
  them included. The bytes are those the program wrote, and the loader
  lays them followed by one zero, which `text_spec` stores: the string
  at the address is the bytes before the first zero, `text_of` of them.
- `split_part` and `thaw` take `Splits T`. `bounded`, `apart`, `agree` and
  `below_frozen` take a cell, `0 < ty_size T`: an access to no cell is
  nothing but the facts of its address. `unbounded_empty` gives the access to
  an empty array at every such address and part, and `frozen_empty` its
  whole access beside its `Frozen`, so `bounded` and `below_frozen` are false
  of an empty array; `disagree_empty` and `erased_any` make `agree` false
  there too.

The model owes no lemma for the laws of `memory.lus` that are proved in
Luminus from the others: `forget_at`, `held_ranges_do_not_overlap` and
`cell_of_offset_range_is_shifted_cell`, and `checker_heap` and
`close_checker_heap`, which build a `Heap`, data with one constructor. The
model keeps a lemma of the last law, `at_cell_at_offset` of `access.v`, which
`piece` and `cell_piece` use.

## `atomic.lus`

`Cell`, `Wrote` and `Turn` read their `Write` as `cell_data`, `wrote_data` and
`turn_data`. `Pending(P, thread)` and `Released(P, thread)` are tuples of the
library, read as `▽{tid} P` and `△{tid} P`: `pending_tuple_thread` and
`released_tuple_thread` prove that the tuple and the modality are the same,
both ways. `swapped` of `std/atomic.v` is the function of the library.

The lemmas of `std/atomic.v` name the thread and take the `Mask`. Each stands
on a lemma of `atomics/cell.v` or `atomics/views.v` for a free `tid`.

| External | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `In` | name | `⌜canonical v⌝ ∗ ⊒V` | `atomics/views.v` | |
| `Sees` | name | the same, as a token, `TIn`, not objective | `atomics/views.v` | |
| `Acquires`, `Releases` | name | `▽{tid}` and `△{tid}` of `⊒V` | `atomics/views.v` | |
| `At` | name | `@{V} P` | `atomics/views.v` | |
| `objective_of_at` | fact | `view_at_objective` | `gpfsl/base_logic/vprop.v` | same |
| `Cell` | name | `acell` | `atomics/cell.v` | |
| `objective_of_cell` | fact | `cell_objective` | `atomics/cell.v` | same |
| `Seen` | name | `aseen` | `atomics/cell.v` | |
| `fractional_of_seen` | fact | `aseen_split` | `atomics/cell.v` | same: Iris's `Fractional` of the reading |
| `Turn` | name | `turn` | `atomics/cell.v` | |
| `Wrote` | name | `wrote` | `atomics/cell.v` | |
| `objective_of_wrote` | fact | `wrote_objective` | `atomics/cell.v` | same |
| `SequentialCell` | name | `seqcell`, objective: `seqcell_objective`; its `Write` is the last write that `seqcell` holds, its stamp and its view | `atomics/cell.v` | |
| `objective_of_sequential_cell` | fact | `seqcell_objective` | `atomics/cell.v` | same |
| `RiseCell` | name | `rcell`, objective: `rcell_objective` | `atomics/cell.v` | |
| `in_none`, `in_mono`, `in_join` | move | the same names | `atomics/views.v` | same |
| `sees_introduction`, `sees_elimination`, `sees_forget` | move | `sees_intro`, `sees_elim`, `sees_forget` | `atomics/views.v` | same |
| `at_introduction`, `at_elimination`, `at_mono` | move | `at_intro`, `at_elim`, `at_mono` | `atomics/views.v` | same |
| `at_pair`, `at_unpair` | move | `at_sep`, the two directions | `atomics/views.v` | same |
| `at_plain`, `at_objective` | move | `at_objective`, the two directions | `atomics/views.v` | same |
| `at_step` | move | `at_step_fn`, over `at_step_capture` and `at_step` | `atomics/views.v` | same |
| `acquires_join`, `releases_join` | move | `acquires_join_thread`, `releases_join_thread`, over `acquires_join`, `releases_join` | `std/atomic.v`, `atomics/views.v` | same |
| `acquires_none` | move | `acquires_none_thread`, over `acquires_none` | `std/atomic.v`, `atomics/views.v` | same |
| `released_none` | move | `released_none_thread`, over `released_none` | `std/atomic.v`, `atomics/views.v` | same |
| `releases_in` | move | `releases_in_thread`, over `released_view` and `vlwp_rel_revert_view_at` | `std/atomic.v`, `std/invariant.v`, `invariants/weak.v` | same |
| `fence` | instruction | `fence_relaxed_thread`, `fence_acquire_thread`, `fence_release_thread`, `fence_acquire_release_thread`, `fence_sequential_thread`, over `fence_acquire`, `fence_release`, `fence_sequential` | `std/atomic.v`, `atomics/views.v` | same |
| `share` | move | `cell_make` | `atomics/cell.v` | same |
| `unshare` | move | `cell_unmake` | `atomics/cell.v` | same |
| `split_seen`, `join_seen` | move | `aseen_cut`, `aseen_join` | `atomics/cell.v` | same |
| `whole_seen` | move | `cell_whole_seen` | `atomics/cell.v` | same |
| `wrote_last` | move | `cell_wrote` | `atomics/cell.v` | same |
| `turn_last` | move | `cell_turn_last` | `atomics/cell.v` | same |
| `load` | instruction | `load_thread`, over `cell_load` | `std/atomic.v` | same |
| `store` | instruction | `store_thread`, over `cell_store` | `std/atomic.v` | same |
| `compare_exchange` | instruction | `compare_exchange_thread`, over `cell_cas` | `std/atomic.v` | same |
| `read_modify_write` | instruction | `rmw_thread`, over `cell_rmw` | `std/atomic.v` | same |
| `sequential_share` | move | `seqcell_make` | `atomics/sequential.v` | less: the lemma gives no `Write`, no `In` of its view and no `publish` under it; the model would have to give them as `cell_make` does, the first write's view being the thread's |
| `sequential_unshare` | move | `seqcell_unmake` | `atomics/sequential.v` | same: the `Write` is a variable of the lemma that it does not read |
| `sequential_load` | instruction | `seq_load_thread`, over `seqcell_load` | `std/atomic.v` | less: the lemma does not give `read`, the view of the last write below the thread's after it; `wide_load` gives `Vr ⊑ V''` at `SeqCst`, and the read is of the last write (`seq_read_last`) |
| `sequential_store` | instruction | `seq_store_thread`, over `seqcell_store` | `std/atomic.v` | less: the lemma gives no `Write` of the store, nor `carries` and `behind`, its view and the thread's after it, each below the other; a store at `SeqCst` releases as one at `AcqRel` does |
| `sequential_compare_exchange` | instruction | `seq_compare_exchange_thread`, over `seqcell_cas` | `std/atomic.v` | less: the lemma gives no `last`, nor `above`, `behind` and `wrote`: the write it puts after the last carries the view of the one it read and its thread's, and where it fails the last write stays |
| `sequential_whole_seen` | move | | | none: `seqcell` holds that the view of all the threads holds its last write, and the whole `Seen` has seen every access: the model would prove it as `cell_whole_seen` |
| `sequential_read_modify_write` | instruction | `seq_rmw_thread`, over `seqcell_rmw` | `std/atomic.v` | less: the lemma gives no `next`, nor `above`, `carries` and `behind`, as of `sequential_compare_exchange` where it writes |
| `rise_share` | move | `rcell_make` | `atomics/cell.v` | same |
| `rise_unshare` | move | `rcell_unmake` | `atomics/cell.v` | same |
| `rise_whole_seen` | move | `rcell_whole_seen` | `atomics/cell.v` | same |
| `rise_turn_last` | move | `rcell_turn_last` | `atomics/cell.v` | same |
| `rise_below` | move | `rcell_below` | `atomics/cell.v` | same |
| `risen` | move | `rcell_risen` | `atomics/cell.v` | same |
| `rise_load` | instruction | `rise_load_thread`, over `rcell_load` | `std/atomic.v` | same |
| `rise_store` | instruction | `rise_store_thread`, over `rcell_store` | `std/atomic.v` | same |
| `no_mask_of_at`, `no_mask_of_sees`, `no_mask_of_cell`, `no_mask_of_seen`, `no_mask_of_turn`, `no_mask_of_sequential_cell`, `no_mask_of_rise_cell` | fact |  |  | none: `NoMask` is `True` in the model (`prelude.lus`) |

Each order of the library is an order of the machine. An instruction takes,
beside its order, the proposition of `atomic.lus` that the order is one this
table lists for it (`LoadOrder`, `StoreOrder`, `FailureOrder`,
`RiseStoreOrder`). The lemma takes the order of the machine the table gives,
so that proposition is read as the premise on it: `Relaxed ⊑ o` of a read or
a write, and `writes_at o = AcqRel` of `rise_store`.

| External | Order | Instruction of the machine |
|---|---|---|
| `load` | `.Relaxed`; `.Acquire`, `.Sequential` | `Read Relaxed`; `Read AcqRel` |
| `store` | `.Relaxed`; `.Release`, `.Sequential` | `Write Relaxed`; `Write AcqRel` |
| `compare_exchange` | `success` `.Relaxed`, `.Acquire`, `.Release`, `.AcquireRelease`, `.Sequential` | `CAS _ Relaxed Relaxed`, `CAS _ AcqRel Relaxed`, `CAS _ Relaxed AcqRel`, `CAS _ AcqRel AcqRel`, `CAS _ AcqRel AcqRel` |
| `compare_exchange` | `failure` `.Relaxed`, `.Acquire`, `.Sequential` | the first order of `CAS`: `Relaxed`, `AcqRel`, `AcqRel` |
| `read_modify_write` | as `compare_exchange` at `success` | `Rmw op _ _` at the same orders, `op` the `PlusOp`, `PlusOp`, `MinusOp`, `OrOp` or `AndOp` of `.Sum`, `.WrappingSum`, `.Difference`, `.Or`, `.And` |
| `fence` | `.Acquire`, `.Release`, `.Sequential`; `.Relaxed`; `.AcquireRelease` | one fence of the machine; no step; `FenceAcq` then `FenceRel` |
| `rise_load` | as `load` | as `load` |
| `rise_store` | `.Release`, `.Sequential` | `Write AcqRel` |
| an instruction of a `SequentialCell` | none | the instruction at `SeqCst` |

- `compare_exchange` gives the value it found. `cell_cas` states the outcome
  by cases on whether that value is the one expected.
- `read_modify_write` takes `count_rule_is_never_held` as
  `∀ x, rule x ≠ Held`, `open` as `rule z = Open`, and `fits` as a result
  below `2^64` and not below zero: the machine writes the result modulo
  `2^64`. At `.WrappingSum`, `.Or` and `.And` that premise is `Unit`:
  `cell_rmw` asks it at `PlusOp` all the same, and the model would have to
  prove the add that wraps as `seqcell_rmw` does, whose result is modulo
  `2^64` with no premise. The rule with no `Held`
  value is needed: with the rule of the mutex a thread that has not seen the
  holder's store of 0 adds to the 1 right after it, its write is not the
  last, and it gives a value that was not the state. With no `.Held` value no
  `Turn` is left: `TurnOf` is `Unit`.
- `store` gives no `ViewLessOrEqual(view(w), view(next))`, as the external
  gives none: a store does not read, so its write does not carry the view of
  the write before it.
- `unshare` is an update under a mask, as `thaw` is: it opens the invariant
  of the memory of the machine, which `vlwp_hist_inv` hands before any step.
  `rise_unshare` takes the `Turn` and does not use it.
- A `SequentialCell` has no rule, no `Turn` and no `Wrote`: a load gives the
  value of the cell, and any thread stores. `seqcell` holds, with the last
  write, that the view of all the threads holds that write. The library
  names that write, a `Write`, so that a write publishes and a read
  acquires as one at `.AcquireRelease` does: an access at `SeqCst` of the
  machine is one at `AcqRel` with the view of all the threads beside it.
  The lemmas state the instructions with no view of a write (the rows say
  so), and `mutex.lus`, whose `P` goes from the thread that unlocks to the
  one that locks, stands on that.

The model owes no lemma for the laws of `atomic.lus` that are proved in
Luminus: `released_objective`, from `at_plain`, `released_none` and
`released_at`; `pending_at`, `pending_objective`, `pending_pair`,
`pending_unpair`, `released_at`, `released_pair`, `released_unpair` and
`released_view`, from the moves of `At` and the joins, since `Pending` and
`Released` are tuples of a view, its fact and an `At`; and
`view_less_or_equal_is_reflexive`, `natural_less_or_equal_is_transitive`,
`left_view_is_at_most_join` and `right_view_is_at_most_join`, from the order
of `Natural`. The model has a lemma of each still, which no external asks.
`library/mutex.lus` and `library/arc.lus` have no external;
`atomics/arc.v` proves the algorithm of `arc.lus` on the machine.
`atomics/mutex.v` proves a spin lock on the machine, a compare and exchange
in a loop over a flag: `mutex.lus` is a ticket lock, proved in Luminus over
the sequential cell of `atomic.lus`, and no file of the model writes it.

## `invariant.lus`

`Bound` and `Below` are definitions of the library, read as `bound` and
`Below` of `std/invariant.v`.

| External | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `ThreadId` | name | `thread`, the name of the view of a thread | `std/invariant.v` | |
| `objective_of_thread_id` | fact | | | none: a `ThreadId` is data, a `thread`, which no view reads |
| `first` | name | the `thread` whose key is 0, for which `soundness_threads` holds at every name | `std/invariant.v` | |
| `Invariant` | name | `Invariant` | `std/moves.v` | |
| `objective_of_invariant` | fact | `invariant_objective`, with the pure part of `Invariant` | `threads/local.v` | same |
| `Stake`, `Permanent` | name | `Stake`, `Permanent` | `std/moves.v` | |
| `objective_of_stake`, `objective_of_permanent` | fact | `stake_objective`, of the `stake` each is | `atomics/shared.v` | same |
| `one_value_of_stake` | fact | `token_one_value`, at the reading `token (Stake n)` of a `Stake` in a content | `builtin.v`, `types.v` | same |
| `Mask` | name | `Mask` | `std/invariant.v` | |
| `Opened` | name | `Opened` | `std/moves.v` | |
| `split_stake`, `join_stake` | move | the same names | `std/moves.v` | same |
| `create` | move | `create` | `std/moves.v` | same |
| `open` | move | `open` | `std/moves.v` | same |
| `open_permanent` | move | `open_permanent` | `std/moves.v` | same |
| `close` | move | `close` | `std/moves.v` | same |
| `cancel` | move | `cancel` | `std/moves.v` | same |
| `make_permanent` | move | `make_permanent` | `std/moves.v` | same |
| `no_mask_of_stake` | fact |  |  | none: `NoMask` is `True` in the model (`prelude.lus`) |

How these readings differ from the library is in the last section, on
concurrency.

## `logical.lus`, `trade.lus`, `prophecy.lus`, `threads.lus`

| External | Kind | Lemma | File | Statement | Not used |
|---|---|---|---|---|---|
| `Name` | name | `gname` | | | |
| `objective_of_name` | fact | | | none: a `Name` is data, a `gname`, which no view reads | |
| `Own` | name | `Own A γ a` | `std/ghost.v` | | |
| `objective_of_own` | fact | `Own_objective` | `std/ghost.v` | same | |
| `Trade` | name | the code `CTrade give get`, read as `Trade M give get` | `std/trade.v` | | |
| `Prophecy` | name | `Prophecy p vs` | `atomics/prophecy.v` | | |
| `objective_of_prophecy` | fact | `Prophecy_objective` | `atomics/prophecy.v` | same | |
| `Thread` | name | `thread ns nr h Q` | `threads/spawn.v` | | |
| `logical.make` | move | `make` | `std/ghost.v` | same | |
| `logical.cut`, `logical.join` | move | `cut`, `join` | `std/ghost.v` | same | |
| `logical.valid` | move | `valid` | `std/ghost.v` | same | `objective` |
| `logical.update` | move | `update` | `std/ghost.v` | same | |
| `logical.forget` | move | `forget` | `std/ghost.v` | same | |
| `trade.make` | move | `make` | `std/trade.v` | same | `shallow` |
| `trade.use` | move | `use` | `std/trade.v` | same | |
| `prophecy.new` | move | `new_spec`, with `prophecy_erasure` | `atomics/prophecy.v`, `erasure.v` | same | |
| `prophecy.resolve` | instruction | `resolve_valid`, over `resolve_spec` | `atomics/prophecy.v` | same | that `V` is of class `free` |
| `prophecy.end` | move | `prophecy_end` | `atomics/prophecy.v` | same | |
| `threads.spawn` | call to C | `spawn_spec` | `threads/spawn.v` | less | |
| `threads.join` | call to C | `join_spec` | `threads/spawn.v` | same | |
| `Obligations` | name | `t ↪[threads] th`, the signals the thread owes | `waits/logic.v` | | |
| `level_of` | name | the level a spawn gives the signal of the child's end | `waits/logic.v` | | |
| `make_signal` | move | `wp_make` | `waits/logic.v` | less: the lemma names the flag of the new signal, which the program allocated, and spends its metadata token; the library makes a signal of no flag. Its `Unset` is the lemma's `unset sg` | |
| `set_signal` | move | `wp_set` | `waits/logic.v` | less: the lemma carries the atomic store that sets the flag, as one step with the set; the library sets the signal with no store. It takes the `Unset`, as the lemma takes `unset sg`. The lemma asks `sg ∈ owed` and gives `filter (λ o, o ≠ sg) owed`, every place of the signal taken out; the library is given `append(before, .Prepend(signal, after))` and gives `append(before, after)`, the one place named taken out. The two are one list where the signal stands once in `owed`. In a run of the model it does: `step_make` gives the next number, made once, and `spawn` only splits what a thread owes. No lemma states that, so this part is less too | |
| `Unset` | name | `unset sg`, the status of the signal at `false`, whole | `waits/logic.v` | | |
| `no_mask_of_unset` | fact |  |  | none: `NoMask` is `True` in the model (`prelude.lus`) | |
| `objective_of_unset` | fact |  |  | none: the status of a signal is ghost state of the system, which no view reads | |
| `forget_unset` | move |  |  | none: a resource of Iris may be dropped; the library's tokens are used once, so it says so | |
| `Observed` | name | `observation t sg`, of the thread that holds it: a wait on the signal, once | `waits/logic.v` | | |
| `observe` | move | `wp_observe` | `waits/logic.v` | less: the lemma carries the atomic instruction, which reads the flag of the signal, and observes where it gives the value that says the signal is unset, with a part of `unset sg` there; the library observes after the one instruction of an atomic step, which the region places (`replay/region.rs`), of any cell, by the whole `Unset` the content of the invariant holds while the cell says so | |
| `waited` | move | `wp_wait` | `waits/logic.v` | less: the lemma is the turn, a call of the loop's function with the rank of the next turn below the ceiling of its activation, whose signals the call that entered named; the library gives the wait at the `Obligations` a call of the loop carries, the rules take that call as a turn that waits (`luminus_rules_typing`, `join.rs`), and the next turn's measure is an order of the loop's own, under the measures around it (`luminus_checker`, `waits.rs`) | |
| `no_mask_of_own`, `no_mask_of_trade`, `no_mask_of_prophecy` | fact |  |  | none: `NoMask` is `True` in the model (`prelude.lus`) |  |

- `Own A γ a` is the `own` of Iris at one camera for every algebra over `M`,
  `piecesR M` of `pieces.v`: the content of an invariant is a code, made
  before the logic, and cannot name a camera per algebra. The model has that
  camera at the erased values (`mem_piecesG` of `machine.v`), so every
  program has it.
- A `Trade` is a code, a wand from `give` to `get` after an update. The
  library adds `bound` to its depth and asks `shallow` of the kept part. The
  model needs neither, so every level the library allows the model allows
  (`trade_depth`), and `make` does not use `shallow`.
- `prophecy.new` and `prophecy.resolve` are steps of the machine, `NewProph`
  and `Resolve` around `NdInt`; the library has them with no code.
  `prophecy_erasure` proves that the program with them taken out is safe,
  with the same results, and the backend emits nothing for them.
  `prophecy_resolve` and `prophecy_resolve_atomic` resolve a prophecy around
  any atomic instruction. An atomic region admits resolutions beside its one
  instruction, any number of them, before it or after it with a value it
  gave (`language/concurrency.md`, Invariants; `replay/region.rs`): they
  stand for the instruction under a `Resolve` for each. The model has no
  lemma for that: its `Resolve` takes one instruction, not another
  `Resolve`, and the value it carries is known before the step, where a
  resolution after the step resolves with a function of what the step
  gave. `resolve` alone, with no instruction in the region, is `Resolve`
  around `NdInt`.
- `threads.spawn` and `threads.join` are programs over `Fork`, a shared cell
  and one block from the allocator, for a state of `ns` words and a result
  of `nr` words, as the backend lowers them. The allocator is the only one
  that refuses. `Effects` has no reading: `spawn_spec` holds for any reading
  of it that holds with no premise. What the thread owes is read in
  `waits/logic.v`, whose `wp_spawn` gives the child the signals the parent
  names; `spawn_spec` and `join_spec` do not state it yet. `spawn_spec` states less than `spawn`: it asks
  one level above the depth of every result, `∀ rs, below (Q rs) l`, which
  the external does not ask, and it says nothing of the trace. `run` is told
  the level of its end, `leveled`, which `wp_spawn` gives the child with the
  signal: `spawn_spec` does not state it.

## `bytes.lus`, `device.lus`, `effects.lus`

`Filled`, `Bounded`, `whole`, `laid_apart`, `to_bytes`, `Valid`, `from_bytes`
and `Kept` are definitions of the library, which `layout.v` transcribes line
against line; the lemmas read them at `ty_layout T` and `ty_view T`.
`to_bytes(item)` is `ty_bytes T item` (`ty_to_bytes`), `Valid` is
`valid_bytes`, `Kept` is `kept_bytes`. `bytes_of` and `value_at` are `retype`
of their address. `little_endian` and `from_numbers` are definitions too, over the
wrapping forms of `fixed_integers.lus`, which `widths.v` transcribes;
`from_numbers_int` says the integer is the number its values are, cut to
the width.

| External | Kind | Lemma | File | Statement | Not used |
|---|---|---|---|---|---|
| `piece` | name | `Piece`, which names an address and no type | `layout.v` | | |
| `divisible_of_device` | fact | | | none: owes `device T l p ⊣⊢ ∗ device Tᵢ (l + offᵢ) p` over the fields of a record, `os = record_offsets Ts`, the cut by field with no shell that the checker writes through it. The model has no reading of `Device`, a token of the hardware; in Luminus it holds, as any cut of a token with no field, since `device.lus` makes a `Device` of any address from `.()`, but no statement over the fields of every record can be written there | |
| `Unaligned` | name | `unaligned` | `types.v` | | |
| `Effects` | name | none: each lemma holds whatever it is | | | |
| `number` | instruction | `number` | `std/bytes.v` | same | |
| `value` | instruction | `value`, `NumOp` | `std/bytes.v` | same | |
| `value_number` | fact | `value_number` | `std/bytes.v` | same | |
| `value_piece` | fact | `value_piece`: `value_of` of a piece is the byte at its index of the number of its address | `std/bytes.v` | same | |
| `low_byte` | fact | `low_byte`, with `nat_low_byte` | `widths.v` | same | |
| `bytes_from_numbers` | fact | `bytes_from_numbers` | `widths.v` | same | |
| `address_as_pieces` | fact | `address_as_pieces` | `std/bytes.v` | same | |
| `held_bounded` | fact | `held_bounded` | `std/bytes.v` | same | that the value is filled |
| `layout_apart` | fact | `layout_apart` | `std/bytes.v` | same | that the value is filled |
| `pack`, `unpack` | instruction | `pack_spec`, `unpack_spec` | `std/bytes.v` | same | |
| `unpack_pack`, `pack_unpack` | fact | the same names | `std/bytes.v` | same | |
| `as_full_bytes` | move | `as_full_bytes` | `std/bytes.v` | same | |
| `as_value` | move | `as_value` | `std/bytes.v` | same | |
| `from_to_bytes` | fact | `from_to_bytes` | `std/bytes.v` | same | |
| `as_bytes` | move | `as_bytes` | `std/bytes.v` | same | |
| `as_uninitialized` | move | `as_uninit` | `std/bytes.v` | same | |
| `copy_bytes` | call to C | `copy_bytes`, over `copy_spec` | `std/bytes.v` | same | |
| `freeze_bytes` | instruction | `freeze_bytes`, over `freeze_cells_spec`, with `frozen` of `bytes.lus` written again: a full byte is frozen to its `value`, a piece too, the byte `FreezeOp` gives, and an empty one to `undefined` at its index | `std/bytes.v`, `layout.v` | same | |
| `device.read` | instruction | `read`, over `freezes` | `std/device.v` | same | |
| `device.write` | instruction | `write` | `std/device.v` | same | |
| `puts` | call to C | `puts_spec` | `std/effects.v` | same | |
| `exit` | call to C | `exit_spec` | `std/effects.v` | same | |
| `fork_effects` | move | `fork_effects` | `std/effects.v` | less | |
| `join_effects` | move | `join_effects` | `std/effects.v` | less | |
| `progressed` | move | | | none: it gives back the token it takes, at the type it had, so it holds for any reading of `Effects`; its proofs, that the trace is `did` in front of `done` and that `did` holds an event `Observable` holds of, are what the rules read of a turn of a server loop (`language/values.md`, How it ends, 4), and the model keeps no trace to read them | |

- `Valid(T, bytes)` is `valid_bytes T bs`: `Valid` of `layout.v` and that
  its value is well formed. `valid_reads` says what a proof of it gives: the
  value is filled, each byte it defines is that byte of `bs`, `T` keeps no
  erased level and is fixed, and words that hold its bytes are its words. At
  `Pointer(T)` the bytes are `Valid` only where a cell of `T` at their number
  ends below `2^64` ([`Valid`](../language/proofs.md#valid)); without it a
  `Pointer` read back from bytes could reach past `2^64`. A type of class
  `ghost` or `tracked` is laid out as `.Record(.Erased(.End), 0, 1)`, which is
  not whole: no bytes are `Valid` at it, so `from_bytes` builds no proof and
  no token.
- `as_value` takes `kept: Kept(T, bytes, part)`. At part 1 it is an update of
  the whole cell; below 1 it is an entailment where the bytes are those of
  the value they make. Without `Kept`, the bytes of an address taken by a
  shared access could be read back as a `Pointer` with no provenance.
- `as_bytes` and `as_uninitialized` take the whole access: an empty cell is
  `.Uninitialized` and its bytes `[.Uninitialized; size(T)]`, two contents
  with other marks, so each is an update at part 1. Below part 1 the move is
  `as_full_bytes`, which takes a full content and `filled`, and is an
  entailment at any part. `as_uninitialized` takes `whole`; without it the
  move is false in the model: cut an empty record of an erased field and a
  `u8`, take the cell of the `u8` to its bytes, and `as_uninitialized` at the
  record makes an access that holds the erased level of the record a second
  time.
- `device.read` takes `plain: Plain(T)`: every list of `size(T)` numbers is
  `Valid` at `T`. A register is not memory of the machine: `read` is one
  `FreezeOp` of poison for each byte, which gives any number below 256, and
  `Plain` makes those numbers a value. `write` is a step that touches no
  cell. The six moves of a `Device` take a `Device` apart and build the ones
  they give, as definitions; `device` is `True`.
- The machine has no output: `puts` is the loads of the bytes of its string
  up to the zero byte. It has no step that ends every thread: `exit` is a
  loop that takes no step of memory, and its `Exited`, a type of no
  constructor, is `False`. A run that ends at `exit` is the beginning of a
  run of the model that loops there, and safety is a fact of every
  beginning of a run.
- The model keeps no trace. `fork_effects` makes the child's `Effects` from
  nothing and holds for any reading of `Effects` that holds with no premise;
  `join_effects` gives the child's up. What the externals say of the trace,
  that the child's events stand between `.Spawned` and `.Joined(did)`, has
  no counterpart in the model. So the two lemmas state less than the
  externals.
- `held` of the prelude, `held_bounded` and `layout_apart` speak of a value
  the program holds: `ty_rep` makes it well formed, and `ty_view_filled`,
  `ty_view_bounded` and `ty_view_apart` give the three facts.

The model has no lemma for `value_at_of_bytes_is_itself`,
`bytes_of_value_at_is_itself`, `address_of_bytes_is_address`,
`length_of_bytes_is_size`, `unaligned_size_is_size` and
`unaligned_alignment_is_one` of `bytes.lus`: they are proved in Luminus.

## `fixed_integers.lus`, `prelude.lus`

The definition `pattern` of the library is `pattern` of `widths.v`, with
`pattern_bound` and `pattern_unsigned`. Each operation is a program over the
pure operators of the machine, generic in the sign and the width (`widths.v`).
The judgments `Splits`, `Objective`, `Capturable`, `NoMask` and `OneValue` are
propositions of the library, and each reads as a proposition of Rocq, which
holds at every view.

| External | Kind | Lemma | File | Statement | Not used |
|---|---|---|---|---|---|
| `FixedInteger` | name | `integer` | `widths.v` | | |
| `natural`, `integer` | name | `nat_of`, `int_of` | `widths.v` | | |
| `integer_natural`, `integer_range_low`, `integer_range_high`, `integer_injective` | fact | `int_nat`, `int_range_low`, `int_range_high`, `int_inj` | `widths.v` | same | |
| `fixed_integer_sum`, `fixed_integer_difference`, `fixed_integer_product` | instruction | `add_exact_spec`, `sub_exact_spec`, `mul_exact_spec` | `widths.v` | same | |
| `fixed_integer_quotient` | instruction | `div_exact_spec`, over `udiv_spec`, `sdiv_spec` | `widths.v` | same | |
| `fixed_integer_remainder` | instruction | `rem_exact_spec`, over `srem_spec` | `widths.v` | same | `divides` |
| `decide_fixed_integer_less`, `decide_fixed_integer_equal` | instruction | `lt_spec`, `eq_spec` | `widths.v` | same | |
| `decide_fixed_integer_less_or_equal`, `decide_fixed_integer_not_equal` | instruction | | | none | |
| `wrapping_sum`, `wrapping_difference`, `wrapping_product` | instruction | `add_wrap_spec`, `sub_wrap_spec`, `mul_wrap_spec` | `widths.v` | same | |
| `checked_sum`, `checked_difference`, `checked_product` | instruction | `add_checked_spec`, `sub_checked_spec`, `mul_checked_spec` | `widths.v` | same | |
| `checked_quotient`, `checked_remainder` | instruction | `div_checked_spec`, `rem_checked_spec` | `widths.v` | same | |
| `and`, `or`, `xor` | instruction | `and_spec`, `or_spec`, `xor_spec` | `widths.v` | same | |
| `shift_left` | instruction | `shl_spec` | `widths.v` | same | `shifts` |
| `shift_right` | instruction | `shr_spec` | `widths.v` | same | `shifts` |
| `checked_shift_left`, `checked_shift_right` | instruction | `shl_checked_spec`, `shr_checked_spec` | `widths.v` | same | |
| `convert`, `checked_convert`, `wrapping_convert` | instruction | `convert_spec`, `convert_checked_spec`, `convert_wrap_spec` | `widths.v` | same | |
| `not` | instruction | `not_spec` | `widths.v` | same | |
| `count_ones`, `count_leading_zeros`, `count_trailing_zeros` | instruction | `popcount_spec`, `clz_spec`, `ctz_spec` | `widths.v` | same | |
| `swap_bytes`, `reverse_bits` | instruction | `bswap_spec`, `bitreverse_spec` | `widths.v` | same | |
| `fixed_integer_minimum`, `fixed_integer_maximum` | instruction | `min_spec`, `max_spec` | `widths.v` | same | |
| `rotate_left`, `rotate_right` | instruction | `rotate_left_spec`, `rotate_right_spec` | `widths.v` | same | |
| `wide_product`, `sum_with_carry`, `difference_with_borrow` | instruction | `mul_wide_spec`, `add_carry_spec`, `sub_borrow_spec` | `widths.v` | same | |
| `Splits` | name | `Splits T` | `types.v` | | |
| `Objective` | name | `Objective P`, and `objective c` on a code | `invariants/tokens.v` | | |
| `NoMask` | name | `True`: a content of the model may hold a mask, and the rule that none is stored is the checker's | | | |
| `Capturable` | name | `True`: what a lambda captures is held at 0, which the model erases, and the rule that it is objective is the checker's | | | |
| `OneValue` | name | `∀ a b : ty_car T, a = b`, which `token_one_value` and `whole_token_one_value` prove of every token of a content | `builtin.v` | | |
| `depth` | name | `below c l` | | | |
| `nodes` | name | none: a recursion that goes down in it goes down in its fuel, which the model reads as structural | | | |
| `Array` | name | `array T n` | `types.v` | | |
| `Byte` | name | `byte_ty` | `types.v` | | |
| `layout` | name | `ty_layout T` | `layout.v` | | |
| `rep` | name | `ty_view T` | `layout.v` | | |
| `held` | fact | `held` | `std/bytes.v` | same | |
| `array_length` | fact | `array_len` | `access.v` | same | |

- A value of the machine is one word, so a `Result` is not a value: a checked
  form ends in a call of `ok` with the result or of `err` with nothing, and
  its lemma asks the weakest precondition of each call under what the
  external gives on that side. The forms of two words end in a call of `ok`
  with the two.
- The machine has no quotient: a division is a program of several steps,
  one instruction in the language.
- A word has no width, so a shift count past the width is no undefined
  behaviour on the machine; an instruction of a processor has one, which
  `shifts` rules out.
- `unsigned_value_is_below_power_of_two` and
  `equal_naturals_give_equal_unsigned` are proved in Luminus from the facts
  above; the model has a lemma of each still (`nat_bound`, `nat_inj`).

Of `prelude.lus`, `NoSize(T)` is `ty_size T = 0`, and `Plain(T)` of
`bytes.lus` is what its definition states. Each is a judgment the checker
reads off the type by its walk (`language/theory.md`, What a type is made
of), and that reading is trusted to prove the definition: a record, a tuple
and a type of one constructor that can be built have no byte where no field
in the program has one, and every list of numbers is a value of them where
it is of each field; a type with a tag has a byte and is not plain. An
instance at a declared former is proved by its body, so the trust is the
reading of `compilation.md`, Layout, alone. `Filled(value)` is
`ty_filled T v`, which is `FilledRep` of the view of a well formed value at
every type (`ty_view_filled_iff`). `Full(content)` is `Init v` with
`ty_filled T v`. One type of the model has no filled value: `word`, the
state of a thread in `threads/spawn.v`.

## `floats.lus`

A float is its bits: the word of the unsigned integer of its width. LLVM keeps
every bit of a float through a load, a store and a `bitcast`, so a float in
memory is read as that integer.

| External | Kind | Lemma | File | Statement |
|---|---|---|---|---|
| `Float` | name | `float` | `floats.v` | |
| `bits_of` | name | `bits_of` | `floats.v` | |
| `to_bits`, `from_bits` | instruction | `to_bits_spec`, `from_bits_spec` | `floats.v` | same |
| `equal_bits_give_equal_naturals` | fact | `bits_inj` | `floats.v` | same |
| `negation`, `absolute`, `copy_sign` | instruction | `negate_spec`, `abs_spec`, `copysign_spec` | `floats.v` | same |
| `is_negative` | instruction | `is_negative_spec` | `floats.v` | same |
| `is_nan`, `is_infinite`, `is_zero`, `is_subnormal` | instruction | `is_nan_spec`, `is_infinite_spec`, `is_zero_spec`, `is_subnormal_spec` | `floats.v` | same |
| `decide_before`, `decide_before_or_same`, `decide_same` | instruction | `less_spec`, `less_equal_spec`, `equal_spec` | `floats.v` | same |
| `decide_not_same` | instruction | | | none |
| `to_integer` | instruction | `to_integer_spec` | `floats.v` | same |
| `from_integer` | instruction | `from_integer_spec` | `floats.v` | same |
| `float_sum`, `float_difference` | instruction | `sum_outcome_spec`, `difference_outcome_spec` | `rounding.v` | less |
| `float_product`, `float_quotient` | instruction | `product_outcome_spec`, `quotient_outcome_spec` | `rounding.v` | less |
| `square_root` | instruction | `root_outcome_spec`, over `root_bits_spec` and `isqrt_spec` | `rounding.v` | less |
| `fused_multiply_add` | instruction | `fused_outcome_spec` | `rounding.v` | less |
| `to_precision` | instruction | `converted_outcome_spec` | `rounding.v` | less |

The arithmetic is **less**: the machine has no float. Each lemma says that
the outcome the library writes is the bits of the float Flocq's operation
gives on the floats the operands decode to, for any NaN Flocq gives. It is a
statement on bits, not on a program of the machine, and it stands on the
reading of `fadd`, `fsub`, `fmul`, `fdiv`, `llvm.sqrt`, `llvm.fma`, `fpext`
and `fptrunc` as the operations of IEEE-754, to the nearest with ties to
even, and of the conversion as CompCert writes it. These lemmas rest on the
axioms of the real numbers of Rocq's library.

## `simd.lus`

A vector is its lanes. An operation that gives a vector ends in a call of `ok`
with the words of its lanes, lane 0 first, each the program of `widths.v` for
the scalar operation on that lane, as LLVM states each instruction on a vector
lane by lane.

| External | Kind | Lemma | File | Statement | Not used |
|---|---|---|---|---|---|
| `Vector` | name | `vector` | `simd.v` | | |
| `lane` | name | `lane` | `simd.v` | | |
| `lane_bound`, `vector_injective` | fact | `lane_bound`, `vector_inj` | `simd.v` | same | |
| `splat` | instruction | `vector_splat_spec` | `simd.v` | same | |
| `extract` | instruction | `vector_extract_spec` | `simd.v` | same | |
| `insert` | instruction | `vector_insert_spec` | `simd.v` | same | |
| `shuffle` | instruction | `vector_shuffle_spec` | `simd.v` | same | |
| `wrapping_sum`, `wrapping_difference`, `wrapping_product` | instruction | `vector_add_wrap_spec`, `vector_sub_wrap_spec`, `vector_mul_wrap_spec` | `simd.v` | same | |
| `lanes_minimum`, `lanes_maximum` | instruction | `vector_min_spec`, `vector_max_spec` | `simd.v` | same | |
| `and`, `or`, `xor` | instruction | `vector_and_spec`, `vector_or_spec`, `vector_xor_spec` | `simd.v` | same | |
| `not` | instruction | `vector_not_spec` | `simd.v` | same | |
| `shift_left`, `shift_right` | instruction | `vector_shl_spec`, `vector_shr_spec` | `simd.v` | same | |
| `rotate_left`, `rotate_right` | instruction | `vector_rotate_left_spec`, `vector_rotate_right_spec` | `simd.v` | same | |
| `count_ones`, `count_leading_zeros`, `count_trailing_zeros` | instruction | `vector_popcount_spec`, `vector_clz_spec`, `vector_ctz_spec` | `simd.v` | same | |
| `swap_bytes`, `reverse_bits` | instruction | `vector_bswap_spec`, `vector_bitreverse_spec` | `simd.v` | same | |
| `lanes_less`, `lanes_equal` | instruction | `vector_lt_spec`, `vector_eq_spec` | `simd.v` | same | |
| `select` | instruction | `vector_select_spec` | `simd.v` | same | |
| `reduce_sum` | instruction | `vector_reduce_add_spec` | `simd.v` | same | |
| `reduce_and`, `reduce_or`, `reduce_xor` | instruction | `vector_reduce_and_spec`, `vector_reduce_or_spec`, `vector_reduce_xor_spec` | `simd.v` | same | |
| `reduce_minimum`, `reduce_maximum` | instruction | `vector_reduce_min_spec`, `vector_reduce_max_spec` | `simd.v` | same | |
| `load_lanes`, `load_lanes_aligned` | instruction | `vector_load_lanes_spec`, `vector_load_lanes_aligned_spec` | `simd.v` | same | `multiple`, `aligned` of the aligned form |
| `store_lanes`, `store_lanes_aligned` | instruction | `vector_store_lanes_spec`, `vector_store_lanes_aligned_spec` | `simd.v` | same | `multiple`, `aligned` of the aligned form |

The key of `shuffle` is a constant of the program. The model reads a value
as a well formed one, so the key has `count(out)` cells: the lemma takes it,
and it is no premise of the external.

## `system.lus`, `classical.lus`

No external of these files has a lemma: the model has no descriptor, no
clock, no environment, no thread's `errno` cell, and the
machine takes no step the system takes. What each owes is what its external
says it does to memory.

| External | Kind | Statement |
|---|---|---|
| `error_cell_of_macos`, `error_cell_of_linux` | call to C | none |
| `error_cell_done` | move | none |
| `system.close`, `socket`, `listen`, `fcntl`, `shutdown` | call to C | none |
| `system.open`, `getenv`, `connect`, `bind`, `setsockopt` | call to C | none |
| `system.read`, `recv` | call to C | none |
| `system.write`, `send` | call to C | none |
| `fstat`, `clock_gettime`, `nanosleep`, `clock_nanosleep`, `accept`, `accept4`, `getsockname`, `getpeername`, `getsockopt`, `poll` | call to C | none |
| `choice` | fact | none |

What each owes:

- `system.lus`: `read` and `recv` store the bytes that came into the first
  cells of the buffer and none past them, and put a `.Read` of those bytes
  on the trace only where some came: where none came, at the end of a file
  or where the read failed, `.WouldBlock` among the rest, the trace is as it
  was. The model keeps no trace, so this is assumed with no counterpart in
  it; `write` and `send` load the cells
  they send; `fstat`, `clock_gettime`, `accept`, `getsockname` and
  `getpeername` take an empty cell and, where they succeed, store a whole
  value of its type there and load nothing else, and where they fail may
  store nothing; `nanosleep` and `poll` store some value of the type of the
  cell they are given; `getsockopt` writes the option's value and its
  length; `accept4` does what `accept` does; `clock_nanosleep` is given
  `TIMER_ABSTIME` and a null rest, so it loads the time and stores nothing;
  `open`, `getenv`, `connect`, `bind` and `setsockopt` load the string or the
  record they are given; `getenv` gives a string that is `str_frozen`, as a
  literal is; `error_cell_of_macos` and `error_cell_of_linux` give an access
  to a cell of the thread, which `error_cell_done` ends; `close`, `socket`,
  `listen`, `fcntl` and `shutdown` touch no cell.
- `classical.lus`: `choice` is erased and never runs. Its lemma would be
  Hilbert's choice over an inhabited type, which Rocq's `Coq.Logic.Epsilon`
  assumes. The model does not assume it.

## The forms the checker has built in

The checker trusts these forms of memory
([Principle](../language/README.md#principle)). Each is a lemma.

| Form | Lemma | File | Not used |
|---|---|---|---|
| `size` of an array | `array_sized` | `access.v` | |
| the address of a field | `field`, with `at_field` | `builtin.v` | |
| the cut of a record by field | `record_cut_mend`, `record_uninit_cut_mend`, left to right | `builtin.v` | |
| the tokens of a record, at its cut | `accesses_token`, `accesses_whole_token`, `accesses_erased` | `builtin.v` | |
| the mend, where each field holds what it was cut with | `record_cut_mend`, `record_uninit_cut_mend`, right to left | `builtin.v` | |
| the mend at part 1 | `record_mend_whole`, `record_uninit_mend_whole` | `builtin.v` | |
| the mend that takes a token of an `external` former that the cut did not give | `token_one_value`, `whole_token_one_value` | `builtin.v` | |
| the cut of a variant in a cell, at its constructor | `variant_cut_mend`, left to right | `variant_cells.v` | |
| the mend of a variant, to the content of its shell | `variant_cut_mend`, right to left | `variant_cells.v` | |
| the mend of a variant at part 1 | `variant_mend_whole`, `variant_uninit_mend_whole` | `variant_cells.v` | |
| the start of a constructor `n` in an empty cell: the cut of `access l T Uninit 1` into a shell keeping `n` and an empty access to each field of `n`, its code the store of the tag | `variant_start`, at the tag shape: the store of the tag cuts `access l T Uninit 1` into `variant_shell` at a value `v` of `n` and the empty access to the record of `n`, which `record_uninit_cut_mend` cuts into its fields. Less: the shell of the model names a value, not a constructor alone, so the lemma asks a value of `n`; `variant_mend_whole` mends to any value of `n`, and `variant_uninit_mend_whole` back to `.Uninitialized` | `variant_cells.v` | |
| a `match` on the address of a variant, through the shell of its cut | `shell_reads_tag`, with `variant_shell_tag` | `variant_cells.v` | |
| a `match` on the address of a variant, through its access | at the tag shape, `variant_cut_mend`, then `shell_reads_tag`, then `variant_cut_mend` back; at the niche shape, none: owes the load of the niche from `access l T (Init v) q`, given back. The bytes a load reads are fixed by its number at every width (`le_num_bytes_of`, `wide.v`); what is owed is reading the cells of the niche out of `ty_rep` of the field that holds it inside the access, as `variant_shell_tag` reads the tag out of the shell, and giving them back | `variant_cells.v` | |
| the cut, the mend and the mend at part 1 of a variant with no tag | `untagged_cut_mend`, `untagged_mend_whole`, `untagged_uninit_mend_whole` | `variant_cells.v` | |
| the cut, the mend and the mend at part 1 of a variant of the niche shape | `niche_cut_mend`, `niche_mend_whole`, `niche_uninit_mend_whole` | `variant_cells.v` | |
| the cut and the mend with a shell of a token of another former than `Access`, through its instance of `Shelled` | none: an instance is an `external` of the program that writes it, and assumes its former is cut so; its reading is that of the access, the family in the place of `access` | | |
| a token inside a content | `token_out`, `access_token_out`, `alloc_token_out`, `whole_token_out` | `builtin.v` | |
| a look (`language/tokens.md`, A look): a call where nothing runs of a tracked function that gives back each token it takes at its type and nothing else counted, taken by none of its tokens, which were held together at the last of their bindings | none: owes `look_earlier`: for a move `R ⊢ \|={E}=> R ∗ P` with `P` persistent, `R ∗ (□ P -∗ R -∗ WP e @ E {{ Φ }}) ⊢ WP e @ E {{ Φ }}`, the move taken where `R` was last held together and `□ P` framed to the look. It follows from `fupd_wp` and the frame rule of the logic, given that the reading of a value of class `ghost` or `free` is persistent, which the copy of such a value rests on already | | |
| a `match` where code runs on a value not in the program, whose own value is not in the program either, whose branches run nothing (`language/theory.md`, rule 5): no code, and no tag read | none: owes that the code of no branch at all proves what the branch of the value proves. Each branch is a move or a term that ends and has no effect, so at the value `v` the logic holds it is an update with no step, `P v ⊢ \|={E}=> Q v`, and `P v ∗ (Q v -∗ WP e @ E {{ Φ }}) ⊢ WP e @ E {{ Φ }}` by `fupd_wp`. That a branch ends and runs nothing is the checker's rule (`luminus_rules`, `replay/runs.rs`); the model states the erasure of what is not in the program of no rule, and a `match` of one constructor that fits, compiled to its branch, owes the same | | |
| a piece of an array | `piece`, `piece_same`, `cell_piece` | `access.v` | |
| the address of a view of a cell of a some-type `S` at values `q`, of type `Pointer(B(q))` | none: owes that it is the address it views, as `at_field l 0` is `l`; it runs nothing | | |
| the move of a view, into it and back | none: owes `access l S (Init (q, v)) p ⊣⊢ access l (B q) (Init v) p` and `access l S Uninit p ⊣⊢ access l (B q) Uninit p`, which hold since a some-type is laid out as its value, its erased fields taking no bytes | | |

- The lemmas on a record take its layout: `os = record_offsets Ts`.
- The mend below part 1 compares the fields with the content of the shell.
  `shell_stale` cuts a whole record and writes a field: the shell still names
  the content of the cut. `mend_unchecked_false` proves `False` from a mend
  that would give back the content of a shell without asking that the fields
  are those of that content.
- A content that holds a token with no part is in an access only where the
  part is not below 1 (`whole_token_out`), which is why `split_part` asks
  `Splits T`.
- `Shell` of the library has the arguments `taken`, `kept` and `family`.
  The model reads it at the family of `Access`, its default, only: at a
  record, `shell_named Ts l c q taken`, which is `shell` at every `taken`
  (`shell_named_erased`), and at a variant in a cell by the lemmas of
  `variant_cells.v`; it names no `kept`, which the checker writes at a
  start (the row above). At another family its reading is what the
  instance of `Shelled` of that family assumes, and the checker reads no
  tag through it (`luminus_rules`, `tags.rs`). `no_mask_of_shell` takes
  the judgment of the token of the family as a premise, which holds at the
  family of `Access`. `fractional_of_shell` asks that the family is the
  family of `Access` or that its token splits, so a shell of an access
  splits whatever its content holds, as the model proves.

## Where the reading of concurrency differs from the library

**Invariants by level** (`invariants/`). The library opens an invariant to
its content itself; Iris opens one under a later. The model builds
invariants that open with no later: an invariant holds a code, fixed before
the logic, and the masks are defined by recursion on levels. So:

- The content is a code, not any proposition. No code binds a code. A type
  whose access is a content has to be a code; `invariants/tokens.v` has one
  for each former of `types.v` and for an `Own` of any algebra.
- A content reaches only masks below its level, so a function kept in an
  invariant never opens that invariant, nor one of its level or above. Two
  invariants of one level and one family are never open together, and the
  invariants of a family are opened from the higher level to the lower.
  `paradox.v` proves that the premise on depth of `create` is needed.
- The logic is affine: a `Stake` that is dropped is not seen here. The
  checker sees it.
- `create` and `cancel` take a mask whose bound is above the level and give
  it back. `Opened` carries the bound the mask goes back to. `fill` of
  `create` is an entailment with an update:
  `Stake n 1 ∗ Kept ⊢ |==> interp mask (c n) ∗ L n`.
- The content of an invariant of the kind `.Atomic` is objective: an
  `Access` enters it under a stamp, `At`, and never as it is.

**The masks** (`atomics/masks.v`, `std/moves.v`). `Mask(thread, bound)` of
the library is two masks here: the mask of the family of the thread, which
the thread holds, and the mask of the family `Shared`, which a step of the
thread lends, whole or at a bound, and takes back as it lent it. The update
of a move on an invariant is `lend kd bd bd'`: it holds the lent mask at the
bound of the `Mask` the move takes and gives it back at the bound of the one
it gives. So each move takes the tokens and the premises of the library and
no other, and the rows are "same". A tracked move on an invariant of the
family `Shared` stands at a step of its thread: an `.Atomic` invariant is
open across tracked moves and one atomic instruction at most
(`lend_instr`, `lend_tracked`, `lend_bind`), which is the rule of the checker
for its `Opened` (LUS4024). Holding the lent mask in the `Mask` instead is
false: `one_mask_twice` gives a content twice from it.

**The thread that runs** (`invariants/thread.v`, `std/`). A `ThreadId` is the
name of the view of the thread; holding its `Mask` is running as that
thread. The lemmas of the other files name a thread by a free `tid`; a
program proved for a free `tid` is a program of the thread of a `Mask`
(`thread_wp_mask`), and those programs are not stated again.

**`.Sequential(cells)`.** The model has no third family of invariants: an
invariant of the kind `.Sequential(cells)` is one of the kind `.Atomic` whose
content holds a `SequentialCell` for each of its cells, made from the whole
access by `seqcell_make`. The moves of `invariant.lus` are the same at both
kinds, and the rule that ties the one instruction to `cells` is the
checker's (LUS4029), which only takes programs away. `fence(.Sequential)` has
no history of `Seen(cell, w)`: `seqcell` keeps the one fact it needs, a lower
bound of the view of all the threads, inside the token.

**Threads.** The content of the invariant of a thread names its invariant: it
keeps half of its own stake. `create` of the library gives the name after
the content, so `spawn` is proved with `create_shared_named`.

**One state for an atomic cell.** [Atomics](../language/concurrency.md#atomics)
gives an atomic cell one state, the value of its last write. On the machine a
cell is every write it had, and a load reads any write the thread has not
seen past; one state is true of a cell whose writes follow a rule of `.Open`,
`.Held` and `.Final` values (`atomics/cell.v`), which is why the library asks
the rule. It is false of a store by a thread that has no `Turn`: a
compare-and-exchange of a thread that has not seen that store succeeds on an
older write. `threads/mutex.v` proves a mutex whose `unlock` is such a store,
over the tokens of the machine; the library has no token for a cell with no
rule.
