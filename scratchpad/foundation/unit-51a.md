# Unit 51a: the library is the root of the tests

## What was measured

- `luminus check --root std=library library` gives 80 errors in 13 files.
  The library without `rounding.lus` checks in 2 s; `tests/std` in 1 s.
  `rounding.lus` alone takes 95 s and ends at LUS9002.
- A program with nothing in it, over `library/`, loads the bare modules,
  the 13 modules of roles and what they reach (no `rounding`): 1.75 s,
  and 12 errors of `memory`, `logical`, `bytes` and `threads`.
- With the runner's root at `library/`, 276 of 314 programs fail, every
  one for errors of the library it does not use: a run reports every
  error of every file it loads, and the role modules are loaded in
  every run.

## The question

A test must pass or fail by what it reaches. Today a run judges a file
it reaches through a root whole: one error of `memory.lus` fails every
program, whatever it uses. And a definition of the run that rests on a
definition of the root that failed is silent: it is refused in turn by
the kernel (`Wrong::NotAdmitted`, reported as nothing) or listed as not
checked, because the run reported the cause. Once the cause is not
reported, nothing would be.

## How others do it

- Lean 4: a declaration whose elaboration fails is added with `sorry`, so
  what follows still checks; one the kernel refuses is not added. A
  module that imports one that failed to build is refused at the import.
- rustc: an error is reported once, at its cause, and the item is typed
  `{error}` (`ErrorGuaranteed`) so nothing that reads it reports again.
  A dependency is compiled whole and apart.
- GHC with `-fdefer-type-errors`: a type error becomes a value that fails
  where it is evaluated, so a program fails by what it runs.
- Salsa and rust-analyzer: everything is a query by need, and the
  diagnostics of an item are computed when the item is asked.
- Unison: only definitions that check enter the codebase, by hash; a
  definition over one that did not cannot be added.

## The decision

The language keeps its binding (Lean's): a definition that failed keeps
its declared type, one with none binds its name to nothing. What
changes is what a run reports of a file it reaches only through a root:

- **The errors of the files the paths name are all reported**, as now.
- **Of a file reached only through a root, an error is reported where a
  definition of those files rests on it**: the definition is not
  checked, or mentions a block that did not stand, directly or through
  blocks of the root that failed in turn. The first failure it rests
  on is reported once, at its own place in the root, with a note at
  the definition that reached it. This is rustc's "once, at its cause"
  with GHC's and Salsa's "by reach", and it extends the rule that
  already holds for warnings (`errors.md`, "never of a file it reaches
  only through a root").
- What fails at the level of a file (a syntax error, a module not found,
  a cycle) stays as it is: the module that reaches it is not checked.

Why the cause and not a new error at the use: the place a reader acts
on is the declaration that failed, with its own message, data and fix.
A second error at the use would be a second copy of one fact. The note
says which definition of the program reached it.

Why not a filter on the root's errors by module: every program reaches
the prelude and the role modules, so that is the whole root again.

The walk starts only from blocks of the paths that did not stand and
said nothing, and goes only through blocks that did not stand: a block
admitted rests on no failure, since the kernel admits only over
admitted blocks. Cost: O(the blocks that failed and are reached) at the
end of a run; space: per file, the blocks that did not stand, their
statements, the blocks they mention and the definitions without a type
they mention. A definition with no type (`Stands::Failed`) carries its
module and statement, so a mention of it leads to its cause.

**The base is what every run loads.** The runner's base was `tests/std`
checked whole as paths. It becomes the root with no path: the bare
modules, the modules of roles and what they reach, which every run
loads. A program that imports more checks it in its own run. So
`rounding.lus` is checked by no test, and the cost follows what the
programs reach: 1.75 s a base, once for each set of limits.

## What it stands on

- `luminus_cli/src/check.rs`: `Run`, `Found`, `Base`, `NotChecked`.
- `luminus_elaborator/src/names.rs`: `Stands::Failed`, `NotChecked`;
  `resolve.rs`, `untyped`.
- `luminus_kernel`: `Wrong::NotAdmitted`; `luminus_elaborator`,
  `definition.rs`, `kernel_refused`, which reports nothing for it.
- `luminus_cli/tests/runner`: `base`, `Program::new`.

It adds nothing another unit calls. `Stands::Failed` gains a field
(`luminus_elaborator`, internal).

## Steps that land

1. The report by reach, its rule in `errors.md`, and the programs of the
   row: a root with a declaration the compiler refuses, reached by one
   program and not by the one beside it. `tests/std` unchanged.
2. The runner's root is `library/`, the base is what every run loads,
   and `tests/std` is deleted, with what the programs reach of the
   library fixed (library or compiler, weighed against `language/`) and
   each difference of the copy said and fixed on the right side.
   `tests/CLAUDE.md`, `units.md`, `architecture.md` and the crate's
   `CLAUDE.md` say what is true after. This step meets units 18, 10, 21
   and 17b: the coordinator hears before it lands.
