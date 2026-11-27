# Unit 50, the command

Branch `unit/50-the-command`, cut from `refactor/kernel-shape` at
`0bf6b489`.

## What it stands on

- `luminus_diagnostics/src/fix.rs`, `FixRound`: the choice of one round.
- `luminus_cli/src/check.rs`, `Base`: modules checked once, taken by a
  later run where text and paths are the same.
- `luminus_cli/src/records.rs`, `Records` (`--records`): a block taken
  from its record where what it read is the same.
- `luminus_cli/src/sources.rs`, `Sources::load` and its `texts`, which
  stand in for the text on disk.
- `check_observed`, which shows each block elaborated to a test.
- `Limits` and `--budget` (unit 2), already on the command.

## What it adds

1. **`--fix` in rounds** (a7.37). `luminus_cli/src/fix.rs`: `fix(first,
   rounds, check)` runs the rounds over a check the caller gives, and
   `judged(before, round, after)` is the one judgement of a round: what
   the check after says, held against the check before at the places the
   round moved, by file, offset and code. It finds a fix that left its
   diagnostic and an error with no edit the round brought. The command
   and the net of programs both run this loop (the net takes one round),
   in place of the copy in `tests/programs.rs`, `fixes_hold`.
   `FixRound::choose` takes the files a round may write, and
   `Sources::written_at` says which: a file a path names, on disk.
   The texts are held in memory, and written once the rounds end, so a
   round taken back writes nothing.
   - **How it meets the records.** The first check of `--fix` is a
     `Base`, and each round checks over it: a module whose text and paths
     are the same is taken whole. With `--records`, each block of a
     changed module whose reads are the same is taken from its record,
     so a round costs what it changed and what reads it. No new
     mechanism.
   - **The bound.** `--budget rounds=N`, 100 by default, as ruff's
     `MAX_ITERATIONS`. A valid compiler ends sooner (each fix removes
     its diagnostic); the bound stops one whose fixes bring each other
     back, and the run says it stopped. A limit only refuses: what was
     written is the last round that held.
   - `scratchpad/foundation/fix_entries.py` goes: `luminus check --fix`
     is what it did, and `tests/CLAUDE.md`, Entries, says so.
2. **`--target` and `std.target`** (a5.37). `luminus_cli/src/target.rs`,
   `Target`: its names, the host by `cfg!` at the compiler's build, and
   the text of the module. `Sources::load` takes the target, and the
   path `std.target` ends in that text, shown as `<std.target>`; a
   `target.lus` under `std` is not read. The target is the text of one
   module, so a base and a record key it as any text: nothing else asks
   which target a run is for. A machine that is no target has no
   default: the run names one, or it is a wrong use. The runner of the
   tests checks for `arm64-apple` on every machine, so a program says
   the same everywhere; `tests/command.rs` checks a program that is
   valid for one target only, under both.
3. **No root that `--root` does not give.** Already so in `sources.rs`;
   `tests/command.rs` holds it.
4. **The net of refusals.** In the first check of each program
   (`check_observed`), each block the elaborator refused with a member
   it wrote whole and a judgement the kernel makes again refused (the
   count of uses, actions, the class of a declaration, positivity, a
   cycle that may not end) is shown to the kernel; where the kernel
   admits it, the program fails the net, naming the block and the codes.
   The elaborator keeps, for such a member, the bookkeeping of a whole
   statement (its reasons, mentions and bodies), so the frozen block is
   one the kernel can judge, and its `Elaborated` lists the members so
   refused. A part that could not be written leaves no term: its rule is
   the kernel's own, so there is nothing to compare.
5. **From unit 22.**
   - A sort with no site prints `lowest`.
   - A field and a branch of `match` print by name: the printer asks the
     type of the value where the term does not hold it.
   - LUS2018 names the class; LUS2008's empty message in `arc.lus`.
   - **A diagnostic names the one section of its rule**, as
     `errors.md` now says. `Diagnostic` holds its section; a code with
     one section gives it, and a code with several has a maker that
     must name one of them (about 180 sites over 43 codes). Text and
     JSON write it; `luminus codes` still lists every section.
6. **From unit 17.** The rewrite `under-proof` asks the run which
   declaration plays `Equal` (`Sources::roles`) and writes that name.
7. **From unit 9b.** `Wrong::CopyFails` gives LUS2029 its data.

## Research

- Rounds: `cargo fix` (`src/ops/cargo_fix/mod.rs`: up to 4 rounds,
  restores the originals when the fixed crate does not compile),
  `rustfix` (`replace.rs`, which `FixRound` already follows), ruff
  (`linter.rs`, `lint_fix`: 100 rounds, said as a bug at the bound;
  reverts a round that brings a syntax error), eslint (10 passes, a
  cycle of two texts detected). Taken: the loop, the bound that is said,
  holding texts in memory. Differs: a round is taken back for an error
  with no edit it brought, held against the errors before by moved
  places, where those take back only a broken build or parse.
- The target: Zig writes `builtin.zig` from the target and reads it as
  source (`src/Builtin.zig`); rustc and Go fix the host at the
  compiler's build (`CFG_COMPILER_HOST_TRIPLE`, `runtime.GOOS`). Taken:
  the module written as text, the host at build time. Differs: Zig keys
  the module by a hash of its options; here the text is the key, as
  for every module.

## The coordinator's questions

1. **`std.target` by its path.** `language/library.md` decides it: "The
   compiler writes the module `std.target` for it, and a `target.lus`
   under `std` is not read." Weighed:
   - A root the run is given: a root is a directory on disk, so the
     command would write a folder for each run, and `std.target` would
     still be a path the loader treats apart (a root named `std.target`
     inside the root `std`).
   - A role whose value the run supplies, `#[role(target)] public target:
     Target;` in the library: the compiler would then pick the
     constructor of `Target` that is this machine, and could only do that
     by its name, `Arm64Apple`. That is a name of the library read by the
     compiler, which roles exist to avoid. And the type of the machines is
     the compiler's list, so the library would repeat it.
   The path is the compiler's alone: it writes both the type and the
   value, the library names nothing, and the module is a text like any
   other, so a base and a record key the target with no new key. What
   refuses a `std/target.lus` read: nothing reads it. `collect` of the
   modules of roles skips it, and `follow` answers the path before it
   asks the file system. `tests/command.rs`,
   `a_run_is_for_its_target_and_std_target_names_it`, holds a `std` whose
   `target.lus` says `target = 0`.
2. **One section per diagnostic.** The text already said so on this
   branch, at its tip: `errors.md`, the first paragraph ("A diagnostic
   names the one section whose rule the program broke at its place ...
   an error names the one it was found by") and What a run reports
   (`rules` ... "in a list of one"). I change nothing of `language/`.
3. **The net.** Answered once it is built: whether the bookkeeping is
   kept in every run or only where the net asks, and how a refused
   member sits with `give_up_open` and `Standing::Failed`.
4. **The bound of rounds.** On disk: the texts of the last round that
   held, written once the rounds end; at the bound that is round N. A
   round that brings an error with no edit is taken back whole, every
   fix of it, and the fixes stop (`errors.md`, Fixes): the files hold
   the round before it, and the run lists the errors it brought.

## A defect met, for another unit

`unit-50/refine_name.lus`. A `match` on a name whose value is known, a
top-level definition such as `target`, does not refine the name in its
branches: the branch `.B` of `match flag` is checked at `F(flag)`, which
is `F(.A)`, and not at `F(.B)`. `syntax.md`, Refinement, says "a name
or a path is refined as it stands", and `library.md`, The target, rests
on it: "each branch is checked at the type of its own machine". Over a
local, `w`, it stands. Two causes, both in the elaborator's `match`:
- `rows.rs` abstracts the type expected over the scrutinee only where
  the scrutinee waits (`waits`), and the kernel's `occurs_as` finds only
  values that wait, so a mention of a member with a body never occurs.
  Letting a mention occur as a mention of the same member finds `flag`
  in `F(flag)`, but where nothing runs the branch is still checked at
  `F(flag)`: the family motive is not what checks the branch.
- Where code runs, the ends of every `match` meet
  (`loops.rs`, `writing_part`; `meetings.rs`, `begin`): the `match` is
  given an unknown result, and each end is checked against the type
  expected as it stands, with no motive. A global name has no variable
  for a refinement to define.
The fix is a rule of `match` over a scrutinee that is no variable, in
`rows.rs` and `meetings.rs`, with the occurrence in `quote.rs` /
`convert.rs`. `tests/modules/std_target` holds what stands today: a
`match` on `target` whose branches are of one type.
