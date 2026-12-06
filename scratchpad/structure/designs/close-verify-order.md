# Verification of `close-order.md`

## 7. Verdict: not closed

The sorting into three kinds holds, and kind C needs nothing new. Two claims the design rests on are false. First, the closing says the order of checking entries in which nothing runs is the one free order of the walk, and that inside one stage it saw no dependence. Its own probe, with two variants I added, shows a verdict that turns on the order of defaults inside one statement. Second, the new `press` is not "the end of a statement over a set". The end does three more things, and the new `press` would leave open a proof that today's `press` answers. A closing needs four things: a press that runs the end's whole recipe, stages that wait where today they say "no", a tuning whose differences are defects and not proxies for the source order, and a decision in the text on the order of defaults in one statement (see 6).

## 1. The claims

1. **Partly.** `syntax.md:581-582` frees the order of reads that wait. But the text also ties things to an order: `proofs.md:491` (where a call meets its result among its entries), `syntax.md:573-574` (the first equation in the source goes first) and `:580, :594` ("the oldest unknown left"). The code reads "first in the source" and "oldest" as creation order (`stages.rs:995` sorts by step index; `f.lus` names `m`, the first unknown made). So moving entries changes what the code reports.
2. **Holds.** `tokens.md:186-189`.
3. **Partly.** The end runs `stages`, then `propositions_with_unknowns`, then the walks that choose, and it repeats while something woke (`ends.rs:256-283`, `:300-311`). So it is more than one driver.
4. **Holds.** `stages.rs:931-937` and `:1001-1010`. The `Boundary` is `_`.
5. **Holds.** I read both diffs.
6. **Holds.** `41fde6750`: "the two tunings of the replay disagreed". `Woken` is at `run.rs:512-526`.
7. **Holds.** `runner/mod.rs:628`. A tuned run with fewer steps that passes more is let through (`:625`).
8. **Holds.** `call.rs:1116-1124`. `verdict.rs:129` reads the tuning.
9. **Holds.** `SyntheticMVars.lean:611-612` and `:229-231`.
10. **Could not check.** I did not reopen the paper. It is not load-bearing.

**The sorting (I read 10 diffs).** `005ad2a72`, `b669fbba9`, `2a90e07c9`, `7fbaf7e1c`, `bd871d228` and `41fde6750` are kind A. `364cd50be` and the first defect of `1e4de4959` are kind B. `f128cd92f` is kind C. `4309497cf` and `befd8479c` have nothing to do with `press`: a statement's end was missing or in the wrong place. The closing files them under B, which really holds only two fixes. The bottom line says B has 3, but the table lists 4.

## 2. The models and the runs

There is no `rustc` model. I ran the probes again: `a.lus` and `b.lus` each give LUS2001 at line 9, as the closing says. The closing reads them wrongly. I added:

- `c.lus`: `n` has no default, `m` keeps `.Off`. **Accepted.** Once `m`'s default is in, inverting `flip` fixes `n`.
- `d.lus`: `a.lus` with `m = .Off` written. **Accepted.**
- `f.lus`: no defaults. LUS2002 names `m`, so `m` is the older unknown and the stage takes `m` first.

In `a.lus`, then, `m`'s default comes first, and `stages` drains after each answer (`stages.rs:138-140`). If the equation were asked again it would fix `n`, as in `c.lus`, and `a.lus` would be accepted. It is refused. So the comparison waits on `n` alone and is not woken by `m`. That is a read that does not wait on what it reads: kind A.

Under the text, `a.lus` is accepted if `m`'s default is given first and refused if `n`'s is. The text (`syntax.md:466-467`) does not say which, or whether all defaults come at once. So the order inside a stage is not free in the code, and maybe not in the text. My reading predicts that the tuning the closing proposes (reverse `begin..end`) would make `b.lus` accepted. I did not run it: that needs a build.

## 3. The design against the code

1. **The hypothesis stage does not wait.** `hypothesis` calls `converts_where_it_stands` (`stages.rs:537`). On `AsItStands::Waits` that returns `false` (`heads.rs:540-543`), so the stage says `NotMine` and parks nothing. Today `after_their_types` gives an unknown held in the type all its stages, its default included, before the proof's hypothesis stage runs. Stage-major order runs `Hypothesis(u)` while `v` is open, then gives `Default(v)`, and never offers `u` again: `Over::listed` has no `still_open` round, and `Ending::Taken` says nothing. `pressed` then gives LUS2002 where today the press answers. This is the shape `1e4de4959` fixed, with `items` fixed by a stage in place of a last-step equation. So "the order it built by hand is what `Waits::Stages` gives" is false today. Move 1 is whole only after the stages wait on open unknowns of their type.
2. **The end is more than `stages`.** `propositions_with_unknowns` and `stages_and_woken` live in `luminus_checker` (`ends.rs`), above `luminus_checker_tokens`, where `press` is. The press as sketched still differs from the end in three steps, not "only in `Over` and `Ending`". One implementation needs the end as one function over an `Over` that both call. That means moving the end below `press`, or `press` up to the walk. With views this compiles, and `Over::listed` is trivial, but the cut of the crates must allow it.
3. **The tuning against the meeting and the order of last steps.** A constructor entry before the point where the call meets its result (`checked::meeting`, `bd871d228`) would move past it under the tuning. Casts depend on that point (`proofs.md:491`). Entries given last also make their unknowns and owed equations later, which changes "oldest" and the order of last steps (`stages.rs:995`). The tuning will report these. They are proxies of source order, not reads of a partial state. They need a source key, or they are noise.

Waits, refusals and answers do not all stay what they were: item 1 changes answers.

## 4. What it claims to refuse

- **`2a90e07c9`: partly.** The condition the tuning drops was added by this very fix (`git show 2a90e07c9 -- …/call.rs`: `waits_on` is new there). Before it, the tuning had nothing to toggle. The defect was already loud in the plain check (group 16 in `failing.md`).
- **`7fbaf7e1c`: holds in mechanism.** Under the tuning, `room` goes last and `after` stays last, so the report differs. But `array_list.lus` was already failing plainly, so the tuning would not have caught it any earlier.
- **`364cd50be`: partly.** Stage-major order covers its first defect, the default given before the token. Its second defect, the shells' defaults missing from the set (`defaults_read`), is about the `Over`, not the order. The design does not refuse it.

## 5. The cost

I agree. `press` sits at boundaries (11 sites), and one `stages` call over `n` allocates one `answered` where today `n` are allocated. The tuning costs one compare, plus about 1/7 more on the tuned part of a run.

## 6. What it calls open

- **Experiment 1** is a day's work, and point 3.1 predicts a difference. Fix the hypothesis stage first, or the experiment will only find this.
- **Experiment 2's** fallback, comparing (code, line), does not remove the "oldest unknown" noise: the line moves too.
- **Experiment 3** I closed by running probes, against the closing: there is a dependence (`a`, `c`, `d`, `f`).
- **Not listed:** the text does not say whether the defaults of one statement are given one at a time or all at once. `a.lus` turns on it. The owner must decide it in the text.

Working files: `/tmp/luminus-design/close-verify-order/{a,b,c,d,f}.lus`.
