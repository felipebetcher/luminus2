# Verification of `close-seal.md`

## 7. Verdict: closed with changes

The design holds: typing stays one crate, with `Typed`'s fields private to `typed.rs`, `Expected::made` private, `admission/` for `Admitted`, and four folders. Its main argument does not hold. A seal across crates can be built: I built one that the compiler enforces against a crate that names every crate (`close-verify-seal/brand/`). So one crate is right on cost, not because nothing else is possible. The hole it reports is real but narrower than it says. It missed one writer that mints, one more rule-only type that is open, and a hidden dependency in the move of `decided_reads`.

Changes, one line each:
1. Replace "no token or sealed trait can seal across crates" with this: a brand type parameter can do it, but every rule and part type then carries the parameter, so one crate wins on cost.
2. The writer makes `Typed<Inferable>` today, through `inferred` (`luminus_writer/src/writes.rs:762`, `:801`). Make `inferred` `pub`, since it decides by reading the term, or move `with_its_type` into typing.
3. Seal `Comparison` too (`luminus_conversion/src/undecided.rs`). It is "made only by the rules", yet `new` and `exact` are `pub` (`:241`, `:252`), `refined` and `attempt` are `pub` fields (`:232`, `:234`), and it is re-exported at `luminus_rules/src/lib.rs:71`.
4. Say that `Expected` guards "a type, in a live attempt", not "the type a rule asked". `as_type` is `pub`, and the search calls it on goals it picks (`luminus_checker_search/src/deciders.rs:1139`). Fix the doc at `typed.rs:359-363`.
5. Moving `decided_reads` to `kernel/` also takes `closed_read`, `closed_binders`, `judged`, `Closed` and `ClosedRead`.
6. Add a line to the structure test that refuses new upward pairs between the folders. Without it, nothing checks the folder order.
7. Count `taken_up` and `holding_as` as writes of a part's fields from outside: both are `pub` and the checker calls them (`luminus_checker/src/steps.rs:379`, `meetings.rs:766`).

## 1. The claims

1. Fields `pub(crate)`, `typed.rs:107-163`: **holds**. `holding` is private.
2. `Expected::made` is `pub` (`:373`), re-exported (`lib.rs:141`), and called only at `:440`: **holds**.
3. `hole` is `pub` (`writes.rs:293`), checks only the attempt, and the checker calls it (`unify.rs:2372`): **holds**.
4. 28 functions in 12 files: **partly**. The query gives 30 owners. The 2 the closing left out are in `luminus_writer` (`with_its_type`, `with_its_type_bound`), and both call `inferred`. So "the writer makes none" is wrong. The doc at `typed.rs:103` says so too.
5. Writes only at `brackets.rs:666` and `forms.rs:2389`: **holds** for the `writes` table. It misses that `pub` `holding_as` (`:243`) and `taken_up` (`:663`) change `holding` and `made.logged` of a part the checker holds.
6. `Driver::check` lends `&mut Typing` (`brackets.rs:688-691`): **holds**.
7. E0742: **holds** (rerun).
8. Model (b): **holds as a model**. It does not support the general claim; see part 6.
9. Sealed trait: **holds** (rerun).
10. 57 / 57 / 122 and 5 upward pairs: **holds**, but only on `concepts2_items.txt`. On `concepts2.txt` the `@` lines go unmatched and the result is 312 / 50 / 92. Of the 57, 35 are module `use`s (30 of `forms`, plus `for_rules`, `in_attempt` and `writes`), 17 are forwarders and 5 are calls.
11. rustc `ErrorGuaranteed`: **holds** (`rustc_span/src/lib.rs:2901-2906`; `allow(deprecated)` at `rustc_errors` `:856`, `:1197`, `:1309` and `proc_macro_server.rs:99`).
12. `Admitted` literals at `admitted.rs:478`, `:523`, `:598`, called at `ends.rs:787` and `:841`: **holds**.

## 2. Models and runs

`run.sh` reproduces every verdict, run in a copy (`close-verify-seal/models/`). Model (b) models the real shape: a bottom kernel that lends a token to anyone who implements an open `Rule`. But it is the weakest form of a cross-crate seal, and it puts the token on the wrong side.

**The mechanism said not to exist** (`close-verify-seal/brand/`, `run.sh`):
- `base` (bottom) has `Typed<W>` with private fields and `made<W>(&W, ..) -> Typed<W>`.
- The rule crates (`forms`, `writer`) are generic over `W`.
- `top` defines `pub struct Witness(())`, a zero-sized type whose constructor is private, and `type Typed = base::Typed<Witness>`. It passes `&Witness(())` only into the rule functions it calls. That list of calls is the registration.

A checker that names all five crates gets these answers:
- `Witness(())`: E0603.
- `base::made(&Mine, ..)`, `forms::sort(&Mine)` or `writer::forge(&Mine)`, then passed to `top`: E0308, because the brand differs.
- The literal: E0451.
- `Witness::default()`: E0277.

The writer can write a minting function, but it runs only if `top` lends it the witness (`--cfg lend_writer`). The manifest plays no part. The audit is the calls in `top` that pass `&Witness`, and the compiler enforces that list. This is parametricity, Reynolds' abstraction: the token's type is unknown to the rules. It is not the bottom kernel's `pub` item that the closing reasoned about.

Its cost decides against it:
- `W` goes on `Typed`, `Expected`, `Sequence`, every step and every rule.
- All generic rule code is compiled in `top`, so the split gains no parallel codegen.
- The 57 inherent impls still need extension traits.

One crate stays the better choice, for these reasons.

## 3. The design against the code

- **The writer's `with_its_type`.** Today it reaches `inferred` through `TypingForRules`. With `for_rules.rs` gone and `inferred` `pub(crate)`, `luminus_writer` does not compile. Fix: change 2. A `pub` `inferred` cannot forge, because it returns the part unchanged unless `inferable(term)` holds (`typed.rs:642-647`).
- **`Expected` after move 1.** `as_type` and `any_type` stay `pub`, and the search keeps calling them. Every verdict stays. The checker loses only two things: an `Expected` that is no type, and the choice of attempt. The latter is the real fix: it stops reviving the type of an attempt given up, which `asked_at` refuses.
- **`admission/`.** `ends.rs:787` and `:841` are the only callers, and both move with it. It compiles. `check.rs` moves too, so the `Check` type sits under `admission/`. That is acceptable but not a concept cut; say so.

With views, the makers stay off the driver's view (`models/views`). Verdicts and waits are unchanged.

## 4. What it claims to refuse

It claims none of the 177 fixes. I read `4abf4f81f` (a refusal dropped by the driver, fixed in `ends.rs`), `d91b3e55d` (the scope check of `typed.rs`) and `06a339b17` (the identity of a check). None is a forgery, and the seal refuses none of them. The claim holds. `history.md` has no fix that involves `Expected` or `Comparison`.

## 5. Cost

I agree with its account. The new accessors replace `pub(crate)` field reads inside the same crate, and the generic `Typed<C>` is instantiated where it is used. Nothing is added on a hot path. The count it proposes is cheap and enough.

## 6. What it calls open, and what it does not

- The instruction count of move 2 is small, and its experiment is right.
- "The four upward calls" are left to `typing.md`. That is fine, but the folder order then needs a check (change 6). One of the five moves is not small: `decided_reads` takes 4 more functions and 2 types from `decided.rs`, by a walk of the `names` table (change 5). They stay inside `decided.rs`, so it is still a day's work.
- Not listed: the writer's minting (change 2), `Comparison` (change 3), and what `Expected` really guards (change 4).
  - Effect of `Comparison`: a driver can rewrite `attempt` or `refined` and pass the result through `Fitted::new` (`pub`, `waiting.rs:151`). `answered_where_asked` then passes for a comparison asked elsewhere. The answer of a `Fitted` the driver built is its own, so no forged `Typed` follows. It is the same kind of hole as `Expected`, and less severe.
  - The other rule-only types have no `pub` maker: `InAttempt`, `Owed`, `WalkGave`, `WalkHeld`, `Raised`, `Inferable` and `Sequence`. `Raised` is reached through the door `CountingForRules::raised` (`luminus_count/src/for_rules.rs:71`). That door is closed today only by condition 4, and views delete it.
