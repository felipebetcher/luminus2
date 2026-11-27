# The search's account of what a path used: what was read

The search for a token needs, inside a statement not finished, what each
path used; the kernel counts over a finished statement. Settled: the
search keeps an index of its own, made only from the log the kernel
writes and taken back with it, and the kernel's count is the judge
(`README.md`). What is taken from each source goes at the top of the
module of the index. This file holds what was read, by an agent through
page summaries unless said otherwise, and what was not used.

## Read

- **Linear logic proof search.** Cervesato, Hodas and Pfenning,
  "Efficient Resource Management for Linear Logic Proof Search"
  (<https://www.cs.cmu.edu/~fp/papers/elp96.pdf>, text read): the
  prover keeps its own account, `Γ; ΔI \ ΔO ⇒ G`, what is available in
  and what is left out. The output is a function of the branch, so a
  branch that fails leaves nothing to undo. Taken: the account is the
  searcher's, and it is a function of what was done, never a state
  someone must remember to restore.
- **Granule.** The checker returns the contexts used as its output
  (`Checker.hs`, `checkExpr`), and its synthesis (LOPSTR 2020,
  <https://granule-project.github.io/papers/LOPSTR_2020_paper_post_proceedings.pdf>)
  names two accounts: subtractive (what is left) and additive (what was
  used). Ours is the additive one: the log says what was used.
- **Idris 2.** Linearity is checked on "an already checked term"
  (`Core/LinearCheck.idr`), and the search for an implicit never offers
  a linear local, since it runs before that check
  (`Core/AutoSearch.idr`, `getUsableEnv`). So no search there reads a
  count; ours has to, and no source shows a search reading the
  checker's own count inside a term not finished.
- **GHC.** Two accounts that nothing forces to agree: the type
  checker's `UsageEnv`, a mutable cell of its monad, and Core Lint's,
  an output of `lintCoreExpr`. Two warnings. The cell is outside what
  `tryTc` restores (as summarized, not verified), which is the state
  our index must not be. And Note [Linting linearity]: a binder the
  program did not write (binder swap adds `let x = z`) breaks the count
  of the term, so Lint checks linearity only on the desugarer's output.
- **Lean 4.** `Meta.SavedState` restores the context of metavariables
  whole; the caches are not restored, and the one that must not go
  stale is checked by a stamp (`Meta/Basic.lean`). Taken: a derived
  index outlives an undo only if what it was derived from says so, here
  the length of the log.

## Read and not used

- **Rust** places every intermediate value in a temporary of MIR and
  checks moves after the body is finished: the other design. It fits
  there because a temporary is a real place at run time and no search
  needs the answer inside a body. Here a binder the elaborator adds is
  one that runs and needs a layout, which is what moved an answer
  (`wave4.md`).
- **Pulse** (F*) keeps its own context of resources beside the typing
  environment and binds each result to a variable
  (`Pulse.Checker.Base`, `checker_result_t`). Its checker is said to
  produce a derivation that needs no checking again (slides, not read);
  ours is checked again by the kernel.
- **RefinedC and the Iris proof mode**: the automation's context is its
  own structure and the proof term is what the kernel sees. From search
  snippets only.
- **Agda**: quantities are 0 and ω, so "already used" does not arise;
  each candidate of instance search runs in a saved state.
