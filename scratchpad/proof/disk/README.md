# What being on disk adds

The design keeps records within a run (`../Records.v`, `../Persist.v`,
`../Cutoff.v`, `../Canonical.v`): the key free of a run's numbering, the
reads kept by what they found, early cutoff, and keeping as a policy.
These are about what a store on disk adds: records read by another run,
in another store, written by other processes, possibly damaged.

`./check.sh` builds every file in seconds against the design as of the
commit it names and prints (5d8cb4f0). `Assumptions.v` prints what each
theorem cited rests on; each prints "Closed under the global context".

## A record judged by a fingerprint (`Fingerprint.v`)

| Property | Theorem | Condition | Made true by |
|---|---|---|---|
| Judging by prints is sound, for every rule, exactly where the print is exact at each place | `sound_iff_exact` | the print is exact | nobody: assumed |
| No print of bounded size is exact over values without bound | `no_print_is_exact` | — | — |
| Within a run, a value kept once per shape has an exact identity | `ids_are_exact` | values kept once per shape | the run's table |

Across runs, judging by prints is the one place where "an answer given
again is the one computed" holds with the probability the hash gives
(for BLAKE3's 256 bits and n prints, a collision below n² / 2^257), not
by proof. To do without it: keep the values read (exact; costs their
bytes), or keep prints and run the kernel again on what a record gives
(no wrong block admitted, by proof).

## What a record on disk holds (`OnDisk.v`)

| Property | Theorem | Condition | Made true by |
|---|---|---|---|
| No look may be left out of a record | `each_look_is_needed`, `each_look_is_needed_by_some_rule` | — | — |
| A record is judged through the names it uses, whatever each run numbers | `judged_through_names` | looks named by value | whoever writes the record |
| A look named by a run's handle names something else in another run | `handle_is_not_a_read` (Persist.v) | — | — |

A record on disk holds: its question's key, each look named by value
with what it found (value or print), each inner question's key and
answer, its answer in canonical numbers. Never on disk: anything a run
numbers, an answer not final, a check still kept.

## A store that forgets (`Forgetting.v`)

| Property | Theorem | Condition | Made true by |
|---|---|---|---|
| Evicting an inner question's record changes no verdict of a record that asked it | `evicting_an_inner_record_changes_no_verdict` | the record names its inner questions by key | whoever writes the record |
| Judging never costs more than running; each inner record kept saves that question's own work | `judging_costs_no_more_than_running` | — | — |

## What on disk is trusted (`Trust.v`)

| Property | Theorem | Defence | What it keeps | What is assumed |
|---|---|---|---|---|
| A record with a wrong answer is taken where its looks hold | `a_wrong_answer_is_taken` | — | — | — |
| A record found under one version of the rules is not taken under another | `version_as_a_look` | the version as a look | an answer given again is the one computed, across versions | a version changes whenever the rules do |
| Where two sets of rules share a version, it is unsound | `stale_version_is_unsound` | — | — | — |
| A damaged record is told apart | `sound_iff_exact` (Fingerprint.v), the record as the value | a print of the record | against damage | the print is exact; against a forger, a secret key |
| No wrong block is admitted | `untold_stays_untold` (`../boundary/Leaving.v`) | the kernel run again | by proof | nothing |

## Two runs at once (`Together.v`)

| Property | Theorem | Condition | Made true by |
|---|---|---|---|
| Records of one question with one set of looks have one answer | `answer_is_decided_by_looks` | rules are deterministic | the design |
| Two stores merged in either order give the same answer, the rule's | `merged_in_either_order` | every record was written by a run of its key's rule | final when written, version in the looks, written whole (a transaction), looks told apart exactly |
| A record not written so makes the answer follow the order of writing | `unsound_record_breaks_the_order` | — | — |
