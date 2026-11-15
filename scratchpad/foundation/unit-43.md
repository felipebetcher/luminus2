# Unit 43: measures for every definition

Decision 1.18; rule `language/values.md`, How it ends. Rows a2.21, a3.30,
a3.31, a3.32, a3.36/a3.57, and a7.22 from unit 10.

## Where it stands (measured on `main` at 28a33f5)

- a3.31 `measure_candidates`: `leaves_by_break` was LUS5005. The test
  `i < n` was not a candidate because `measure.rs`, `tests_of`, took any
  token of the loop's name for a call, so `walk.break()` counted as one.
  Fixed: a call is the name followed directly by `(...)`. The literal
  bound and the untyped literal already passed.
- a3.36/a3.57 `measured_word_loop_computes`: the checker accepts and
  the kernel refuses (LUS7001: `UndecidedPath` on `ten`, `Mismatch` on
  `three_word`). The same loop over `Natural` passes, and so does each
  word step alone in a constant (`decide_fixed_integer_less`,
  `fixed_integer_sum`). So the cause is in how a join point with a fuel
  over a word measure unfolds. Being found.
- a2.21, a3.30, a3.32: a top-level definition, alone or in a cycle,
  with no list is LUS5001 (`termination.rs`, `close_part`).
- a7.22: done in 005302b. `copies.rs`, `has_layout` loses its
  `stuck.holds_itself` condition and LUS6002 holds. Exactly the 21
  programs of the plan fail. A subagent rewrites them to loops over
  words, each keeping what it tests. A defect found on the way is
  reported, not dodged.

## Design

### Inferred measure for a definition of the top level, alone or in a cycle

The existing join-point path (`measure.rs`) has the fuel binder from
the start. A loop's or a body function's calls are walked under it, and
only the measure waits. That cannot serve a definition of the top level:

- a structural definition must stay the same term (1.18);
- a cycle's bodies are written in separate statements, and each
  statement's unknowns and scopes are gone when the cycle closes
  (`elaboration.rs`, `start`).

So the finished body is rewritten once, after the part closes with no
list. This is Lean's `WF.Fix` (`mkFix`, `replaceRecApps`): one walk of
the finished predefinition that rebuilds the context at each call,
match hypotheses included, and puts in the decreasing proof.

1. **The table** (`measure.rs`, after `GuessLex`). Each member's
   candidates are read from its declared binders (`candidate`) and from
   the tests of its body (`tests_of`, `gap`). The tests are walked where
   that member's binders stand, entered from its function type as
   `fueled_type` does. For each call `f → g` of the part and each pair
   (candidate of `f`, candidate of `g`), the cell is `Down` (decided),
   `Stays` (converts) or `Other`. A member's rank in the part is a
   candidate too (Lean's `MutualMeasure.func`; it is our `Measure::Rank`).
   The order is chosen greedily, one column at a time: a column gives one
   candidate to each member, every cell left is `Down` or `Stays`, and at
   least one is `Down`. Bulwahn, Krauss and Nipkow (TPHOLs 2007), Lemma 2:
   greedy is complete for a fixed choice per member. Across a cycle the
   choice of one candidate per member is NP-complete (§4.3), so the
   columns tried are bounded, and passing the bound refuses with the
   limit (a limit only refuses).
2. **Standing at a call after the fact.** The kernel's `writer/` gets a
   rewrite driver. It is the proposer's: it runs only in a run that
   writes a block (`Writes`), as quote does. `Kernel::admit` never runs
   it and cannot reach it (`luminus_cli/tests/structure.rs`). It walks a finished body of the block in work as
   `infer`/`check` do, and the rules write each node again, under the new
   binders. A call of a member of the part is answered by the run (one
   new `Run` hook). The elaborator answers it with the call of the
   member's fuel function and `fuel.below(m', p)`. Here `p` is a decided
   hole made where the walk stands, under the refinement in force, with
   the hypotheses of that scope. The driver reads the old term in an
   environment whose locals are the new binders but the fuel. So reading
   a variable gives the same local, and the writer writes it where it now
   stands. The rules stay the one writer of terms.
   - Pass 1 fills the table inside an attempt that is given up.
   - Pass 2 writes, with the chosen order.

   Each pass costs one typing of the body plus the decisions.
3. **What the block holds.**
   - Each member `f` of the part gets a member `f#fuel` (lifted, as
     `expression.rs`, `lifted`, makes one). Its type is the type of `f`
     with a last binder `fuel: Accessible(T, less, m_f(params))`, one
     `T` and one `less` for the whole part (Lean's `checkCodomains`).
     Its body is pass 2's term.
   - `f`'s body becomes `function (params) { f#fuel(params,
     maker(m_f(params))) }`. The maker is `every_natural_is_accessible`,
     or `natural_first_pairs_are_accessible` nested for an order
     (`nested_fuel`, as today).
   - The part of the `f#fuel` closes by the existing column search on
     the mentions its body logged: every call passes a piece of the fuel
     (`Passed::Piece`). So the kernel checks plain structural recursion
     on an `Accessible`, with a decided term at each `below`. The kernel
     gets nothing new for termination (1.18, What the kernel owes).
   - `f` then mentions a whole part and closes alone.
   - What is admitted is two ordinary members, `f#fuel` and `f`, and
     nothing marks them as rewritten. The kernel walks the frozen block
     and trusts none of the rewrite:
     - It types each member as it would any other.
     - It checks the list stated on `f#fuel`, the fuel parameter, by
       reading each argument as a piece (`fuel.below(...)`).
     - At each call, the evidence that the measure goes down is the
       `decided` term in `below`. It names the goal, the hypotheses with
       their types, and the certificate. The kernel reads it against the
       goal and checks the certificate by integer arithmetic
       (`certificate.rs`), with no search.
   - Callers see `f`'s type as written. It unfolds where its measure is
     closed, as a written fuel does.
4. **Errors.** Where no order is found: LUS5005, with what was tried and
   the counterexample of the candidate decided at most calls (the
   message `ends` writes now). LUS5001 stays only for a name of the
   cycle used other than as a call.

**Not changed.** A part with lists is the same term and unfolds as
today. The rewrite runs only where the lists fail.

**Costs.**
- With lists: nothing new.
- Without: two typings of each body of the part, and at most Σ over
  calls of |C_f|·|C_g| decisions for the table, then one decision per
  call.
- Space: the table, one cell per call and pair.

**Risk.** The rewrite driver is new to the kernel. Every form must read
the old term in one environment and write it in another. If a form
cannot, the first fallback is: a substitution of the finished term in
`luminus_terms` under one more binder, then the kernel's driver reading
the result as the body of `f#fuel`. Its weakness: two identical call
nodes in different branches are one `Term`, so a call is not told apart
by its node.

### Measured word loop computes

The cause is being found. It is fixed where it lies (the unfolding of a
join point whose fuel is over a view, or the kernel's reading of a
constant there).

### What others call

- `measure.rs` gains the table for a part and the rewrite. Units 44 and
  45 build on it: the measure of a member is a value over its binders,
  and the order is shared by the part.
- The kernel's `writer/` gains the rewrite driver and its hook. It is for a run
  that writes a block.
- No change to `Termination` or to `Measure`.

## Research (sources read)

- **Lean 4.** Structural first. Then `GuessLex`: a lazy table of cells
  (lt/eq/le/no) per call × caller measure × callee measure, solved
  greedily, mutual blocks by `PSum` packing with a function index as a
  measure. Then `mkFix`: one traversal of the finished body, the context
  rebuilt with `MatcherApp.addArg`, each call `F y proof`. The kernel
  sees `WellFounded.fix`. WF definitions are irreducible and get `eq_def`
  proved from `fix_eq`. Proofs from the table are thrown away and found
  again (two decisions per call).
- **Isabelle.** `lexicographic_order`: the same greedy table, and the
  cell theorems are kept and reused (`mlex`). `size_change` (SCNP, SAT
  based) accepts permuted arguments, which lexicographic orders miss.
  Its certificate is a level mapping checked by `reduction_pair_lemma`.
- **Dafny.** No search: one guess per callable (the parameters in
  order; for a loop, `B - A` from a guard `A < B`). The call graph's SCCs
  share a prefix. Z3 is trusted.
- **Agda.** Size-change on call matrices, closed under composition. The
  kernel trusts the flag. Sized types are a separate trusted mechanism.
- **Rocq.** `Fixpoint`: the guard on a structural argument, all
  combinations tried, and the kernel re-runs the guard. `Program
  Fixpoint`/`Equations by wf`: `Fix_F` over `Acc`, which computes only
  while the `Acc` proof reduces to `Acc_intro`. Hence opaque by default,
  and the `Acc_intro_generator` trick.

**What is taken.**
- Lean's two phases (table, then one rewrite) and its function index as
  a candidate.
- Isabelle's greedy completeness argument.
- Rocq's lesson that the fuel must compute on closed measures. Our
  `every_natural_is_accessible` does, which is why a definition with an
  inferred measure unfolds where its measure is closed.

**What is left.**
- Size-change beyond lexicographic orders: no row asks for it, and the
  table is already its matrix.
- Dafny's fixed guess: it refuses orders that the table finds for the
  same cost.

## Order of work

1. `.break()` side (done) and the word loop that computes.
2. LUS6002 and the 21 programs (subagent).
3. The rewrite driver in the kernel, then the table and the rewrite for
   one definition (a2.21, a3.30), then cycles (a3.32).
4. The text: `values.md` keeps what it says. `syntax.md`, Termination
   loses the paragraph of descents no list shows (1.18). The CLAUDE.md
   files and `architecture.md`, Termination, get what is true.
