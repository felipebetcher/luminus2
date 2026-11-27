# Unit 26: moves through traits

The plan of the unit while it runs (`units.md`). What stays true moves
next to the code when the unit lands, and this file goes.

## What it stands on

- The table of instances: `Elaboration::instance(slot)`,
  `operators::slot_of`, `definition.rs` `state_instance`
  (`luminus_elaborator`); `Known::Instance`, `Check::instance_premises`,
  `Stating::Instance` (`luminus_kernel`, `known.rs`, `judgment.rs`).
- A call through a field of an instance with its binders left out
  (`operators.rs`, `Callee::Field`), filled at the end of the statement.
- The search (`tokens/`), its moves bound in front (`moves.rs`, `moved`),
  its account of a path (`tokens/index.rs`), the cut and the mend
  (`pieces.rs`, kernel `cells.rs`).

`Check::reserve` and `settle_reserved` exist (`writer/writes.rs`), for a
call or a `match` whose walk waits; the search does not use them (the
design that would was set aside, `README.md`, Open).

## Research, and what was taken

- **Iris** (`iris/bi/lib/fractional.v`): `Fractional (Φ : Qp → PROP)`,
  one law `Φ (p + q) ⊣⊢ Φ p ∗ Φ q`; an instance per predicate, `Φ` the
  predicate with every argument but the fraction fixed
  (`gen_heap.v:143`, `pointsto_fractional l v`); `AsFractional P Φ q`
  finds `Φ` from a concrete `P`, since higher-order unification cannot.
  Taken: the trait is over the token as a function of its part alone,
  `Fractional(Token: function (part: Part) -> tracked Type)`, and its
  instance has the former's other binders and its premises. Differs: the
  search knows the part of a token by the type of its binder (`Part`),
  so it writes `Φ` itself, abstracting that argument; no `AsFractional`
  is needed. The law is the two fields `split` and `join`, the two
  directions of Iris's equivalence.
- **VST** (`floyd/field_at.v:2161`, `field_at_share_join`): the join of
  a `field_at` by share is one lemma per token former, the data fixed;
  a struct at share `sh` is its fields each at `sh` (`field_at.v:518`).
  Taken: what the cut already does, a field at the part of the record.
- **Viper** (silicon, `ChunkSupporter.consumeGreedy`,
  `PredicateSupporter.unfold`): the rest of a chunk is the term `p - q`;
  a predicate held at `p` unfolds with every permission inside scaled
  by `p`. Taken: the cut below part 1 scales a `tracked` field by
  `part_product` where its former is fractional (as today, now read off
  the instance). Differs: the rest is `part_rest(p, q, below)`, which
  needs the proof `q < p`, since a part is positive.
- **Lean 4** (`Meta/SynthInstance.lean`, `Elab/App.lean`
  `processInstImplicitArg`): an instance argument is a metavariable the
  synthesis fills with a term, and an operation is the projection applied
  to it, `@HAdd.hAdd α β γ inst a b`; a problem whose type holds
  metavariables is postponed and retried only when one is assigned
  (`SyntheticMVars.lean`, `isStuckTCUnchanged`). A field of a class that
  is itself an instance of another class is an instance at its own
  projection (subobject instances). Taken: a move is
  `instance.split(p, q, whole)`, the instance applied with its binders
  left out, which the end of the move's statement fills (its premises
  by the deciders); and the instance of `A.Owned` is a field of the key
  `A` whose type is the trait at `A.Owned`.

## The mechanisms it adds, and their shape

1. **The three traits and the cut with no shell, in `memory.lus`**, each
   a role, each over the token as a family of the binders its moves
   change:
   - `Fractional(Token: function (part: Part) -> tracked Type)`:
     `split(p, q, whole: Token(p + q)) -> (left: Token(p), right: Token(q))`
     and `join`, the converse. An instance's binders are the former's but
     the part, then its premises, as an instance of a judgment's are.
   - `Forgettable(Token: function (T: free Type, at: Pointer(T), content: Content(T)) -> tracked Type)`:
     `forget`, to `.Uninitialized`.
   - `Freezable(Token: ..., Fact: ...)`: `freeze` and `thaw`; the
     search finds the fact of a former by the instance, not by a role.
   - The cut with no shell: `Device`'s, as an instance.
   The table finds an instance at a trait applied to a family by the
   former at the head of the family's body (`operators::slot_of`, under
   the binders of a function).
2. **`Splits` is read off `Fractional`.** The instance of `Fractional`
   at a declared former is the instance of `Splits` there
   (`Known::Instance { judgment: Splits, .. }`, its shape checked:
   binders of the former but its part, premises, then `Fractional` of
   the former abstracted at its part). `instance_premises` gives it the
   arguments but the part. The `splits_of_*` externals go: one place.
3. **One move per kind, written once over an instance**
   (`tokens/moves.rs`): `split`, `join`, `forgotten`, `thawed`, each
   finding the instance (`instance_of(trait, held)`: the table at the
   token's former, or a field of the key of a spine head) and writing
   `instance.field(...)` in front of the statement. `halved`,
   `part_taken` and `joined` call `split` and `join`; `emptied` and
   `content_taken` call `forgotten`. Later units call these four with a
   `Held`: 33 (steps), 34 (arrays: the range moves are more fields or
   traits the same way), 47 (bytes).
4. **`OneValue`** of the prelude: a judgment whose instance a declared
   former states, read by the class (`single`) in place of "every
   `tracked` external", and by the mend.
5. **Forgetting by the equation form**: a request whose call asks
   `content_at(cells, i) == .Uninitialized` of a full `free` cell forgets
   the cell first.

The move roles `split_part`, `join_part`, `forget`, `thaw`, `freeze`
leave `roles.rs`; `split_part` and the others stay externals of
`memory.lus` (with their model lemmas), called by the instances. What
refuses a former handled by name: the search reads no role of a token
former but `Access` and `Shell` (the cut built into the kernel); the
structure test lists the roles `tokens/` may name.

## Rows, in the order they are built

1. a6.35, a5.12, a5.13, a4.27, From 16b: `Fractional`, `Splits` read off
   it, the moves by instance.
2. a4.6, a4.7: `Forgettable`, one `forgotten`, the equation form;
   `tests/memory/cells.lus:22` changes.
3. a5.19: `Freezable`, a field of a frozen record, LUS4019 for `Splits`.
4. a5.14, a4.28: `OneValue`.
5. a5.16: `Device`'s cut with no shell.
6. From unit 62: a request the deciders cannot answer yet waits; an
   equation at an unknown type waits for its instance.
7. `s3 f7`: the elaborator asks the kernel's `Known` of memory formers.

## Externals

New: `split_seen`, `join_seen`, `split_shell`, `join_shell` (rows owing
the equivalence, as `splits_of_seen` and `splits_of_shell` owed it).
Gone: `splits_of_access`, `splits_of_allocation`, `splits_of_shell`,
`splits_of_stake`, `splits_of_seen`. Every instance of a trait is a
definition over externals that have their lemmas.
