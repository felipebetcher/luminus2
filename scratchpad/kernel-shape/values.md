# A term in an environment has one value: what is left

A term in an environment is its one suspension (`luminus_kernel`,
`evaluate.rs`, One value of a term), and a member one value under its
mention (`State::member`). What follows is what this piece measured and
left open.

## The counts

One check of the base of the library (`luminus check --root
std=library library/prelude.lus`), dev profile, before the piece
(`dad05eac`) and after. A term "entered again" is one the machine
entered before in the same environment in the same check, a variable,
a mention and a sort apart; a miss "of a type seen before" is of a
value equal by its shape, to six levels, to a key asked before.

| | before | after |
|---|---:|---:|
| steps (every step of the check) | 8,034,973 | 7,217,017 |
| terms entered again | 472,295 | 21,221 |
| class questions | 364,451 | 336,872 |
| answered from the memo | 47.2% | 57.4% |
| misses of a key asked before | 10,342 | 28,348 |
| misses of a new key of a type seen before | 72,017 | 7,680 |
| misses of a new type | 110,250 | 107,633 |
| region, at most, at the end of a run | 7.03 MB | 6.35 MB |
| instructions | 21.98 G | 21.73 G |
| resident at most | 51 MB | 53 to 55 MB |

The chain `s.tail(one()).tail(1)....head` at depth d, steps over d = 1:
before +43,610 at 50 and +162,360 at 100; after +3,522 at 50, +6,722 at
100 and +13,122 at 200, 64 a level.

## Open

- The misses of a key asked before rose from 10,342 to 28,348: more
  questions now fall on one key, and the memo's own lifetimes answer
  them no more, chiefly the floor (`answers.md`, Open).
- 6,910 of the 7,680 misses of a new key of a type seen before are a
  former applied to arguments, evaluated in two frames that hold the
  same values: two telescopes over one closure given equal values are
  two environments. An environment known by its values, a frame keyed
  by its parent and its values, would make them one.
- What the memo holds: at most 23,686 entries in one check, a
  suspension and an entry for each term a rule asks, read again or
  not. A term asked once keeps its entry to the end of the check, which
  is the 2 to 4 MB of resident memory above. Rocq keeps the type of a
  subterm only where the term holds it twice (`kernel/typeops.ml`,
  `execute`, `HConstr.refcount`), which a pass over the whole term tells
  it; a rule here asks one term at a time.
- The boundary costs about 400 instructions an evaluation in the dev
  profile against the machine run it saves: with it off the base takes
  0.3 G fewer instructions and 0.55 M more steps.
- No program of `tests/` shows a shared value that answers wrongly.
  With the unknown at the head read whatever its solution, or a forced
  value kept whatever its forcing read, every program says the same.
  Every reader found forces through a solved unknown; evaluation reads
  a refinement only for the count of `[e; n]` (`opened_local`), and the
  position only through the kind of a member of the block in work,
  which `member` reads at each mention. A program for each of the four
  ways (a refinement that ended, an unknown solved, an attempt given
  up, a position that moved) is owed.
