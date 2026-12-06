# Prototype: conversion on views, measured on the real compiler

Branch `prototype/views`. Nothing of it is meant for `main`.

## Bottom line

Views cost no instructions that matter on the real conversion. They
cost a little more than the chain with two `#[inline]`s, and less than
the chain as it is:

| program | chain | chain + 2 `#[inline]` | views (on top of the `#[inline]`) |
|---|---|---|---|
| `tests/equality/casts.lus` | 28.103 G | 27.783 G (−1.14%) | 27.836 G (−0.95%) |
| `library/linked_list.lus` | 39.272 G | 38.786 G (−1.24%) | 38.878 G (−1.00%) |
| `library/rounding.lus` | 156.444 G | 155.477 G (−0.62%) | 155.654 G (−0.50%) |

Instructions retired, median of 3 runs; the percentages are against the
chain. Views against the chain with `#[inline]`: +0.19%, +0.24%, +0.11%.
The spread between runs is 0.02–0.12%, so that small cost is real on the
two larger programs, but it is a fifth of what the two attributes gave.

So the cost does not decide the rewrite either way. The two `#[inline]`
are worth landing on `main` now, alone: they give 0.6–1.2% for two lines.

What decides it is what the port taught (section 4). The view compiles
for all of conversion with no borrow error inside the crate. But a view
made of `&mut` cannot be made from `&`, and the design does not say what
a read does. The design must change there, and in four other places.

## 1. How the counts were taken

- **The binary.** `cargo build -p luminus_cli`, the `dev` profile that
  `cargo test` builds (`opt-level = 1`, incremental). No `--release`.
- **The count.** macOS `/usr/bin/time -l` prints the instructions the
  process retired (`proc_pid_rusage`). The project has no tool of its own
  for this. `time` counts only its direct child, so the binary is run
  through `env`, which execs it, never through `sh -c`.
- **One thread.** `LUMINUS_THREADS=1`, so that no thread waits or spins.
- **The command.** `luminus check --root std=library FILE`, 3 times each.
- **The programs.** Every check checks the whole library first (about
  28 G instructions), then the file.
  - `tests/equality/casts.lus` is about the library alone. A sample of
    the process puts 76% of it under a frame of `luminus_conversion`.
  - `library/linked_list.lus` (39 G): 80% under conversion.
  - `library/rounding.lus` (156 G): 82% under conversion.

  The shares are from `sample` at 1 ms, counting each sample once under
  its outermost conversion frame. `mutex.lus` (565 G) was left out for
  its length.
- **The same answers.** The three programs and
  `tests/equality/quotients_errors.lus` print the same output and exit
  with the same status on the chain binary and on the views binary.

The raw counts:

```
chain (606f5ee8e)        casts 28130728044 28102592693 28096272707
                         linked_list 39272206344 39269876530 39281251791
                         rounding 156426020480 156452693252 156444103417
#[inline] (b6c042eac)    casts 27791361681 27783289104 27760141696
                         linked_list 38787799836 38774068557 38786082114
                         rounding 155502660872 155476819391 155474477853
views (fd8dd2f00)        casts 27836148887 27836309904 27826958119
                         linked_list 38877688258 38877245488 38888783263
                         rounding 155681959401 155634262957 155654081141
```

## 2. The `#[inline]` alone

`work_for_rules` and `work_for_rules_mut` (`luminus_work/src/for_rules.rs`)
get `#[inline]`, nothing else. In the sample of the chain they are the
6th and 21st functions by own time. The default methods of
`WorkForRules` (`state_mut`, `work`, …) are instantiated in the crate
that calls them, but each called the forwarder in `luminus_work`, which
incremental builds never inline across crates. With the attribute, the
call becomes a field offset.

## 3. What was ported

All of `luminus_conversion`, not only `turn_steps`. Conversion is one
knot: `turn_steps` calls `single`, `compared_head`, `linear_one` and
`compare_heads`, and those reach most of the crate. A view of the loop
alone would have to call back into the ring, which it does not hold.

- **`Work`** is split into `work: Writer`, `state: State` and
  `ledger: Ledger` (the limits, entries, attempts, spot, sites, what is in
  force, rows asked, identity). `Ledger` has the methods that touch it
  alone. `Work` keeps forwarders of the same names, so the chain above is
  unchanged. `WorkForRules::work_parts` lends the three parts, `#[inline]`.
- **`ConversionLayer<'s>`** is the ring the layers above still hold:
  `{ below: Work, kept: ConversionKept }`. `ConversionKept` is the six
  fields conversion owned.
- **`Converting<'c, 's>`** is the view: `writer`, `machine`, `ledger` and
  `kept`, each `&'c mut`. Every `impl Converting` of the crate is now an
  impl of the view. `ConversionLayer::view` lends it, `#[inline]`.
- **Lenders above.** `ConvertingForRules` lends a view and runs the
  method on it. The 114 `pub` methods of conversion get a forwarder on
  `ConversionLayer`, `#[inline]`, which lends the view. So the crates
  above call conversion with the same text as before.
- **`Layer`** lent `&mut Work`; a view has none. It now lends the machine
  (`evaluation_machine`), which is all `nested` and `steps_aside` read.
- **`ConvertingLayer::converting`** returns a view by value, not
  `&mut Converting`. `Aside`, `Refined` and the `field_setting!`s work
  unchanged on it: the temporary lives to the end of the statement.
- **The checkpoint** stays on `ConversionLayer` and still nests over
  `Work`'s, since the rings above remain.

In numbers, from `git diff b6c042eac fd8dd2f00`:

- 61 files, +2,415 −1,427. Conversion: 36 files, +2,136 −1,277, of which
  about 1,000 lines are the 114 generated forwarders. Work: +191 −87.
  The crates above: 23 files, +88 −63.
- Inside conversion, every change was mechanical and done by a script:
  835 reads of the machine (`self.state()`, `state_mut()` →
  `self.machine`), 140 of the writer, 19 of the ledger, 124 of the kept
  fields, 81 signatures. Four places needed a hand: a field read split
  over two lines, `evaluate`, `call_shape_number`, and one closure
  (below).
- The 261 `evaluating(|machine, work| …)` closures stay, as an `#[inline]`
  generic method of the view. The borrow checker would accept
  `self.machine.force(self.writer, x)` in their place (the design's
  form), but nothing in the count depends on it.
- Above conversion, 21 call sites or signatures changed. None by a
  rename alone (section 4).

## 4. What the port taught

**No borrow error inside conversion.** A method of the view takes
`&mut self`, the whole view, just as a method of the ring took the whole
ring. So every call that compiled on the ring compiles on the view. The
split borrows the design promises appear only where code is rewritten to
reach two parts by field. The view changes nothing until code is written
to use it.

**One closure needed its lifetime written.** `row_by_head`
(`equality.rs`) stores a callback as `dyn Fn(&mut Converting<'_, 's>, …)`.
Inside an `impl Converting<'_, 's>`, `Self` names one view lifetime, so
`|check: &mut Self, …|` is refused ("implementation of `Fn` is not
general enough"). It must say `&mut Converting<'_, 's>`. Every callback
over a view has this.

**A view of `&mut` cannot be made from `&`. This is the main correction.**
62 methods of conversion read only, and take `&self`. Callers above that
held `&` can no longer reach them, since lending a view needs `&mut`.

- 18 forwarders of `ConvertingForRules` became `&mut self`.
- That reached 12 functions above: `static_cell` (count), `neutral`,
  `body`, `telescope_names`, `of_access`, `at_type` (typing),
  `Reads::telescope_names` (rules), `Stamp::read_since`, `Stamp::holds`,
  `called` (checker state), `waits_on`, `same_stuck` (checker). Their
  callers already held `&mut`, so the ripple stopped there.
- Two calls broke on borrows: an argument read `self.state()` inside a
  call that now takes `&mut self`. Each needed the read hoisted to a `let`
  before the call (`constant.rs`, `checker_asking/addresses.rs`).
- `Comparison::new(check: &Converting, …)` took the ring by `&`; its four
  callers now pass `&self.converting()`.
- `Reads::level_blamed(&self)` reads only what conversion keeps. It moved
  to `ConversionKept::level_blamed`, and the ring and the view both call
  it there.

So the design needs one of two things. Either a second view, `&` parts,
for the reads, with the read methods on it and `fn read(&self)` on the
`&mut` view. Or a read that touches one part becomes a method of that
part (`ConversionKept::level_blamed`, `State::region`), which takes `&`
and needs no view. The second is the rule I would write: a read that
names one part belongs to that part. rustc's answer, `&self` everywhere
with a `RefCell` inside, is the one the design rightly refuses.

**A forwarder can turn into infinite recursion and still compile.** The
pattern `fn x(&self) { TypingForRules::typing_for_rules(self).x() }`
calls the inherent `x`. When the inherent `x` became `&mut self`, method
lookup on `&Typing` found the trait's own `x`, and the forwarder called
itself (`typing/for_rules.rs`, `telescope_names`). No lint fired. I found
it only from a "never used" warning on the inherent method. Each change of
a receiver's mutability under the `for_rules` traits can do this. That is
one more reason to delete them, and a reason to delete them before
anything changes a receiver.

**`Layer` lent the whole `Work`.** A view has no `Work`, so `Layer` now
lends the machine. That lets a driver reach `&mut State` through
`luminus_rules::Layer`. The design keeps drivers away from the writer by
private fields. It must say the same of the machine: `Layer` must be a
trait for the rules only, as `*ForRules` is today.

**`work_parts` is public to the rules, not to drivers**, because it is on
`WorkForRules`, which `luminus_rules` does not re-export. A `pub fn`
on `Work` would have given a driver `&mut Writer` through the chain.
While the chain exists, the lender has to live on a trait drivers cannot
name.

**The checkpoint needed nothing new.** With `ConversionKept` beside
`below`, the mark reads `self.below.state_mut()` while `self.kept` is
borrowed, and the rollback passes `&mut kept.conversion_memos` to the
machine's rollback. The borrow checker splits the two fields. The order
of taking back (region with the memos, then the memos, then the rest,
then work) is the one the nesting already gave. A flat `Check` would
have to write it by hand, as `verify-contexts.md` says; this port kept
the nesting, so it did not test that.

**The view costs a load per part.** Each access goes from `self` to the
view's field to the part: two loads where the ring had a field offset.
That is the likely cause of the +0.1–0.2% against the chain with
`#[inline]`, beside the four pointers a lender writes at each call from
above. The design said "one load per part". It is one more load than
the ring with its forwarders inlined.

## 5. What of the design must change

1. **Reads.** Say what a read takes. A read of one part is a method of
   that part, on `&`. A read of several parts takes a read view of `&`
   parts. Without this, `&mut` spreads up from every read (12 functions
   here, from conversion alone).
2. **`Layer` and the lenders are for the rules only.** Lending the
   machine or the parts must stay out of a driver's reach, as long as
   any chain or public root exists.
3. **Delete the `for_rules` forwarders before changing a receiver.** A
   change of mutability under them recurses without a word.
4. **The view does not split borrows by itself.** The 484 closures and
   the split helpers go only where the code is rewritten by field. Count
   that as work of the rewrite, not as a gift of the view.
5. **Cost.** Views are neutral to slightly dearer than the chain with
   its forwarders inlined (+0.1–0.24%), and cheaper than the chain as it
   is. Cost is no argument for or against them. The two `#[inline]`
   belong on `main` regardless.
6. **Names.** The ring the layers above hold needs a name of its own
   while both exist (`ConversionLayer` here). The view keeps the gerund.

## 6. What I did not do

- The crates above conversion still use the chain. No view of counting,
  typing or writing, no flat `Check`, no flat checkpoint.
- The `evaluating` closures were not rewritten by field.
- `CHAIN` and `MIRRORS` (`structure.rs`) were not run or updated: the
  generated forwarders on `ConversionLayer` repeat 114 names of the view,
  which `MIRRORS` may refuse.
- I did not find where the +0.2% goes, function by function. `sample`
  gives time, not instructions.
- The full `check.sh` (lints, `structure.rs`, `coverage.rs`, `depth.rs`)
  was not run. What was run: `cargo fmt`, `cargo check --all-targets`
  with no warning, the unit tests of the rules and checker crates (16,
  all pass), and `cargo test -p luminus_cli --test programs`: 859
  programs, 0 failed, 0 owed; meetings 2,270 checks, 0 failed.
