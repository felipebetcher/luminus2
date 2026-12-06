# Near-copies in the compiler's code

A measure, at `5720a014a`, of where the code of `compiler/crates/*/src`
repeats itself, and a reading of the largest repeats to say which are one
rule written twice. It decides nothing; a later step chooses what to
make one. The script is `duplicates.py` beside this file.

## Bottom line

- 292 families of near-copies hold 12,382 lines, 7.9 percent of the
  155,817 lines that hold code. 103 families span two crates or more and
  hold 6,422 of those lines. The count moves a lot with the threshold of
  similarity: 6,868 lines at 0.9, 26,684 at 0.7. Read it as an order of
  size, not as a figure.
- Most of the mass is not a rule written twice. It is one shape, the
  match that lists every other variant so that the lints
  `wildcard_enum_match_arm` and `match_wildcard_for_single_variants`
  accept it. 454 arms list three variants or more, on 5,479 lines. 178 of
  them answer `None` or `false`: a view of one variant, whose answer for
  a new variant is `None` whatever the list says. The list protects
  nothing there. A `let ... else` or an `if let` asks the same question
  with no list.
- I found no pair of copies where one place accepts what the other
  refuses. I found four places where copies read differently, and each
  looks meant (below, "The copies that differ"). None is shown to be a
  defect.
- Five questions are written several times and could each be one
  function in a crate that already exists. The largest are in the
  checker's crates: the library member a role names, applied to
  arguments (12 copies in 3 crates), and whether a value is that member
  applied (about 10 copies that do not call the function that already
  answers it).

## How this was made, and how it can be wrong

**The script.** `python3 scratchpad/structure/duplicates.py` from the
root, about ten seconds on one thread, no library outside Python's own.
It writes the totals and the largest families; `--json FILE` writes
every family. Its first line says what it misses.

It lexes Rust itself: comments, attributes, `use` and `mod` lines, items
under `#[cfg(test)]` or `#[test]`, and files named `tests.rs` are
dropped. In the normal form, every name becomes `I` and every literal
`L`. Keywords and punctuation stay. Then three passes:

1. **Equal functions** (Type 2 in Roy and Cordy's terms): every `fn`
   with a body of 50 tokens or more, keyed by its normal form. This is
   CCFinder's parameter replacement, at the grain of a function.
2. **Near-miss functions** (Type 3): candidates as NIL finds them,
   5-grams of tokens in an inverted index, kept where they share at
   least 10 percent of the smaller unit's grams. A gram held by more than
   300 units is skipped. Then the longest common subsequence of tokens
   must reach 80 percent of the *longer* unit. That is NiCad's rule (the
   share of unique items under the threshold on both sides), not NIL's
   (over the shorter unit), so that a small function inside a large one
   is not called a copy of it. Classes are formed as NiCad's exemplar
   option forms them: the longest unit not yet in a class leads, and its
   class is the units similar to it. Nothing chains.
3. **Fragments** (Type 2, inside or across functions): every window of
   80 normal tokens with at least 20 distinct tokens is hashed
   (Karp-Rabin, as PMD's CPD does). A class of equal windows is extended
   while every copy stays equal. Copies that overlap inside one class
   are dropped. A class whose copies all lie inside a larger class's
   copies is dropped.

Classes whose copies overlap are joined into one **family**. This is
the survey's "clone class family", taken here as "overlapping places"
rather than "the same files". Totals count each line of a file once.
Each copy also gets `raw`: the share of its tokens equal to the first
copy with names and literals kept. A high `raw` means the code was copied
by hand. A low one means only the shape agrees.

**What it misses.** Copies under 50 tokens (most one-variant views of a
small enum, and every `unkept` of `Kept` in `luminus_conversion`, which
are 6 lines). Statements reordered. Near-misses outside a `fn` body:
tables, `impl` headers and match arms that are not functions. Code a
macro writes. Type 4 (the same computation written otherwise) is out of
reach of any of these methods.

**How the count can be wrong.**

- The normal form is blind: `Form::Lambda` and `Value::Pi` become the
  same `I::I`. NIL's paper measured this. Normalising names cost the
  detectors that do it 25 to 45 points of precision, on constructors and
  runs of `if`. I see the same here: the groups of `new` functions (#14,
  #16, #21, #43) are constructors that only share a shape. I kept the
  blind form because the brief asks for code equal once names are
  normalised, and I report `raw` beside it.
- Lines run from a copy's first line to its last, comments between
  included.
- The `fn` finder tracks `<`, `(` and `[` to find the body. A `<`
  written as a comparison inside a signature would mislead it. I saw
  none.
- The thresholds are the literature's (50 tokens, 5-grams, filter 0.1)
  except similarity, which I raised from 0.7 to 0.8 after reading the
  pairs at 0.7. Most were constructors and match lists. The swing is in
  the first bullet above.
- Families joined by overlap can merge two unrelated classes that share
  one function. Family #1 joins 60 classes, all in `known.rs` but three.

**What I read of the literature.**

- Roy and Cordy, NICAD (ICPC 2008), whole: the unique-percentage rule,
  the size window, exemplar classes, and why they avoid blind renaming.
- Nakagawa, Higo and Kusumoto, NIL (ESEC/FSE 2021), whole, from the
  preprint in their repository: the location, filtration and
  verification passes and their parameters, and the cost of normalising
  names.
- Roy and Cordy's survey (Queen's TR 2007-541): the definitions of clone
  types, pairs, classes and families, and its paragraph on Deckard.
  Deckard's characteristic vectors and LSH I know only from that
  paragraph. I did not use a tree method: it needs a parser of Rust, and
  the script takes no dependency.
- Kamiya, Kusumoto and Inoue, CCFinder: the 4-page reprint in Osaka's
  repository (lexing, transformation, parameter replacement, suffix-tree
  matching). The full TSE paper did not load from the one free copy I
  found (the server timed out).
- Hyyrö's bit-parallel LCS, as printed in Hyyrö, Fredriksson and
  Navarro (JEA 2006), Fig. 8. The script's `lcs` is that algorithm. The
  2004 paper itself I did not find in free text.
- PMD CPD's documentation page: Karp-Rabin over tokens, with options to
  ignore names and literals.
- jscpd (Rabin-Karp over tokens, with gap merging for Type 3, now with a
  Rust engine), `codehelion` (Type 1 to 3 for Rust; its README gives no
  algorithm) and `code-gauge`'s pull request (NIL's filter with LCS
  verification): the pages only. They told me the field still uses these
  three passes. I took no number from them.
- SourcererCC I know only from NIL's account of it (token bags, 70
  percent overlap).

**What I read of the code.** The first 30 families by lines, and from
#31 to #45 the ones that cross crates, by their source and the diffs
between copies. I also checked every copy of the two questions in the
checker that the script showed (`state.role(`, 50 calls, and every
`Arc::ptr_eq` on a block, 19). Families past #45 I only counted.

## Totals

| crate | lines with code | lines in a copy | share | families touching it |
|---|---:|---:|---:|---:|
| luminus_typing | 18,965 | 2,261 | 11.9% | 63 |
| luminus_rules | 5,759 | 1,179 | 20.5% | 11 |
| luminus_terms | 8,194 | 1,101 | 13.4% | 28 |
| luminus_reduced | 2,919 | 1,060 | 36.3% | 14 |
| luminus_conversion | 20,905 | 1,049 | 5.0% | 46 |
| luminus_values | 8,663 | 996 | 11.5% | 32 |
| luminus_checker_search | 11,690 | 780 | 6.7% | 30 |
| luminus_checker_tokens | 12,343 | 713 | 5.8% | 39 |
| luminus_syntax | 4,006 | 620 | 15.5% | 8 |
| luminus_checker | 23,480 | 545 | 2.3% | 31 |
| luminus_count | 8,085 | 423 | 5.2% | 24 |
| luminus_checker_asking | 5,090 | 405 | 8.0% | 28 |
| luminus_checker_report | 2,793 | 242 | 8.7% | 9 |
| luminus_checker_state | 5,008 | 201 | 4.0% | 17 |
| luminus_writer | 2,625 | 161 | 6.1% | 10 |
| luminus_work | 2,285 | 138 | 6.0% | 9 |
| luminus_decide | 2,848 | 135 | 4.7% | 7 |
| luminus_structures | 2,366 | 133 | 5.6% | 9 |
| luminus_levels | 1,707 | 121 | 7.1% | 3 |
| luminus_names | 2,456 | 103 | 4.2% | 7 |
| luminus_diagnostics | 688 | 16 | 2.3% | 2 |
| luminus_cache, luminus_cli, luminus_backend | 2,942 | 0 | 0 | 0 |

419 classes: 15 of equal functions, 263 of near-miss functions, 141 of
fragments. They make 292 families, 103 of them across two crates or more.

Two shapes no pass reports as a family, counted on their own:

- **Variant lists.** 454 arms list three variants or more (5,479 lines).
  By what they answer: 231 something else, 137 `None`, 41 `false`, 36 an
  error, 9 `true`. 1,700 of the 12,382 lines in a copy are such list
  lines.
- **Forwarders.** The four `for_rules.rs` traits (`luminus_conversion`,
  `luminus_count`, `luminus_typing`, `luminus_work`) hold 322 methods,
  1,873 lines, each repeating the signature of the method it forwards
  to. Their header says why: a layer is reached by the layers above it
  and by no driver. The compiler checks every signature against its
  target, so the copies cannot drift. A macro would only make them
  shorter.

## The largest families, with a verdict

The number is the rank in the script's output at `5720a014a`.

| # | lines | where | verdict |
|---:|---:|---|---|
| 1 | 1,001 | `luminus_rules/src/known.rs` (recognisers), 3 in typing | the same shape; part is one rule (below) |
| 2 | 776 | one-variant views of `Form` (terms) and `Expression` (reduced) | the same shape: the variant list |
| 3, 5, 6 | 1,026 | `luminus_syntax/src/form.rs` and `luminus_reduced/src/form.rs`: `statement`, `expression`, `attributes`, `optional_list`, `branch` | the same shape over two layouts |
| 4 | 312 | `luminus_values/src/value.rs`, views of `AsItStands` and `Head` | the same shape: the variant list |
| 7, 12 | 296 | `luminus_typing/src/forms.rs`, the `infer_*` drivers | the same shape: each half is a `Form` list ending in `malformed` |
| 8 | 152 | `luminus_conversion/src/walk.rs` `leaf`, `unkept` in 4 files | the same shape: a memo per answer kind |
| 9, 29 | 213 | `luminus_checker_search/src/contents.rs`, `valid.rs` | one rule written several times: whether a value is a role's former applied (below) |
| 10 | 139 | `luminus_typing/src/cells.rs`, `equality.rs` | the same shape |
| 11, 15 | 224 | `luminus_typing/src/shape.rs` against `luminus_values/src/value.rs` | the same shape: `Shape` mirrors `Value` and repeats its views |
| 13 | 109 | `luminus_reduced/src/form.rs` | the same shape |
| 14, 16, 21, 43 | 362 | `new` in typing, search, count, decide, names, levels, syntax, values | alike by chance: constructors (#16 also holds a fragment of the path table below) |
| 34 | 64 | `luminus_levels/src/facts.rs` and `ranks.rs`, `luminus_count/src/replay/uses.rs` | the same structure twice: a table of paths of sites (below) |
| 17 | 104 | `reduced/nodes.rs kind_of` against `checker_report/usage.rs code` | alike by chance (`raw` 0.39): two big matches on a kind |
| 18, 23, 26 | 272 | `luminus_typing` `answer` in binders, call, matching, join | the same shape |
| 19, 40 | 154 | `layer.rs` in conversion, count, typing, writer, and rules' `check.rs` | the same shape: `Deref`, `DerefMut`, `Layer` per layer |
| 20 | 97 | `checker/layer.rs mark_own`, `typing/termination.rs mark` | the same shape: the whole destructuring a checkpoint must keep (`conventions.md` covers it) |
| 22, 28 | 170 | values `binder`, typing `array_*_stated`, small views | alike by chance: the `Form` list |
| 24 | 90 | the `for_rules.rs` forwarders | the same shape (above) |
| 33 | 67 | `library_value`, `memory_value`, `lemma`, `empty_type` in 3 crates | one rule written several times (below) |
| 42 | 54 | `drain_since` in `checker_asking/woken.rs` and `checker_tokens/stages.rs` | one rule written twice (below) |
| 44 | 52 | `conversion/rep.rs former_of`, `typing/cells.rs number_and_fields`, `conversion/known.rs` | the same loop, read differently (below) |
| 1 (part) | 48 | `fractional_family` (rules), `divisible_family`, `shelled_family` (typing) | one rule written three times (below) |

Families #25, #27, #30 to #32, #35 to #39, #41 and #45 are pairs inside
one file: two arms of one construction written side by side (`spread`
and `gather`, `quote_within` and `quote_renamed`, `apart` and `agree`,
`is_gives` and `is_computes`). I read each pair. They are the same shape
inside one module, where the two copies are seen together. I would leave
them.

### One rule written more than once

**The library member a role names, applied to arguments.** The question:
given a role, the member that plays it in this run, applied to these
values, as a value. `luminus_checker_asking/src/library.rs`,
`library_value` answers it. Twelve places write it out again as
`state.role(..)`, `rules.import(..)` and `unify::applied(..)`:
`checker_tokens/src/moves.rs:457` (`memory_value`, equal to
`library_value` token for token), `checker_tokens/src/pieces.rs:55`,
`checker_asking/src/views.rs:118`,
`checker_search/src/equality.rs:344` (`empty_type`, which is
`library_value(Role::Empty, &[])`), `equality.rs:469`, `equality.rs:1071`,
`contents.rs:550`, `contents.rs:730` (`lemma`), `cases.rs:1041`,
`decided.rs:860` and `token_facts.rs:418`. One copy is enough, and it
already exists in the lowest crate that can hold it, `luminus_checker_asking`.
Some copies keep the type as well (`.1`), so the one copy would answer
the pair `unify::applied` gives. The copies differ in one way, below.

**Whether a value is a role's former applied, and to what.**
`luminus_checker_state/src/roles.rs`, `played_call` and `plays`, answer
it, and `library::library_call` serves it to the layers above. These
places compare `member ==` and `Arc::ptr_eq(block)` by hand instead:
`checker_search/src/valid.rs:234` (`asked_rigid`) and `:424`
(`kept_rigid`), `contents.rs:91`, `:393`, `:627`, `:652`,
`equality.rs:1131` (`is_member`), `checker_asking/src/unify.rs:2453`,
`checker_tokens/src/moves.rs:177` and `checker/src/expression.rs:1184`.
One copy belongs in `luminus_checker_state` (`plays`, `played_call`),
which every one of these crates sits above. They read the head
differently from `played_call`, below.

**The family of a known former of one parameter.** `fractional_family`
(`luminus_rules/src/known.rs:215`), `divisible_family` and
`shelled_family` (`luminus_typing/src/known.rs:19`, `:42`) are equal but
for the `Known` they test. Each is `known_member_of`
(`luminus_conversion/src/known.rs`) narrowed to one name and one
argument. One function there, `known_argument(type_, known)`, would serve
all three. `luminus_conversion` is below both crates.

**Taking up what woke since a mark.** `drain_since` in
`luminus_checker_asking/src/woken.rs:66` and
`luminus_checker_tokens/src/stages.rs:59` are equal but for the layer's
type and `TakenUpBy`. The second's comment says it mirrors the first.
The policy (stop where the run holds what is woken, else take up each
ready step until none) is one rule, and a change to one copy must be
made to the other. One function in `luminus_checker_state`, next to
`unknowns::next_ready`, given `TakenUpBy` and the function that takes a
step up, would hold it.

**A table of paths of sites.** `luminus_levels/src/facts.rs` (`node`,
`found`, `sites`) and `ranks.rs` (`reach`, `found`, `path`) each intern
a path of sites as a tree keyed by `(parent, site)`. `found` is equal in
both. `luminus_count/src/replay/uses.rs` (`path_of`) walks such a tree
back the same way. This is one structure rather than a rule of the
language. One `Paths` type in `luminus_levels` would hold it, with the
per-node data beside it, and `luminus_count` already depends on that
crate.

### The same shape, not the same rule

- **One-variant views** (families #2, #4, #11, #15 and most of the 178
  lists ending in `None` or `false`). A macro or an `if let` writes each
  once. That would be better, not only shorter. The lints exist so that
  a new variant forces a decision. A view of one variant has nothing to
  decide, and its list grows by one line in every view each time an enum
  grows a variant. Keep the full list where a variant decides
  (`type_by_its_form`, the `infer_*` drivers). Whether `if let ... else`
  trips another lint of this workspace I did not check.
- **The `known.rs` preamble** (family #1). 36 places in the recognisers
  open with the same lines: the member is declared external (29) or a definition (7),
  its type by `type_by_rule`, then `opened_binders(n)`. `former_type`
  already does this for formers. `external_type` and `definition_type`
  beside it would write the preamble once. That is better: it is one
  place for "the type of a declared member, by the kind of declaration".
- **Two readers of one grammar** (#3, #5, #6). `luminus_syntax/src/form.rs`
  reads forms off the syntax tree, and `luminus_reduced/src/form.rs`
  reads the same forms off the reduced nodes. The reducer
  (`reduced/src/nodes.rs`) translates between them. They differ where
  the reduction merges forms (one `Literal` for `Number`, `Float` and
  `String`; a function with no body becomes `FunctionType`), and I
  checked that the reducer does those merges. `attributes`,
  `optional_list` and `branch` are equal. A trait over "the children of
  a node" would let one copy serve both. That is only shorter: the two
  layouts are meant to differ.
- **The layer boilerplate** (#19, #40) and **the forwarders** (#24).
  Only shorter.
- **`mark` and `mark_own`** (#20). Already in `conventions.md`, as a
  macro for the destructurings that must stay whole.

## The copies that differ

None of these is shown to be a defect. Each is a place where two copies
of one question answer differently, which is the drift the principle
warns of.

1. **A refusal read as "no".** `lemma`
   (`luminus_checker_search/src/contents.rs:730`) turns a refusal of the
   application into `None` (`refused_as_none`). `library_value`
   (`luminus_checker_asking/src/library.rs:26`) and the other copies
   pass it on with `?`. Its doc comment says a lemma's own proof never
   steps by itself, so this looks meant: a lemma that does not apply is
   not offered. If the one copy is made, it has to keep both readings,
   and name which is which.
2. **How the head is read.** `played_call` reads through the value
   (`read_through`) and also takes a neutral call of a role's member
   (`roles::called`). The hand-written copies in `valid.rs` and
   `contents.rs` read `shapes::called` as it stands, on the weak head
   their caller gives. Where a value is a call stuck on a role's member,
   the two could answer differently. I did not make a program that
   shows it.
3. **"A type" in a recogniser.** In `luminus_rules/src/known.rs`, 18
   recognisers accept a binder "of a type" by
   `sort_parts().is_some()`, any class. `is_equal`, `is_equivalent` and
   `is_quotient` ask `is_bare_sort`, a sort with no class. Their doc
   comments write `T: Type`, so this looks meant. I did not find the
   rule in `language/` that says which sorts `Equal` may range over.
4. **As it stands or settled.** `former_of` in
   `luminus_conversion/src/rep.rs:131` reads the head with
   `weak_head(..).as_it_stands()`, where `known_member_of` waits on an
   unknown head (`settled_head`). An unknown type under a record layout
   then reads as a tuple, by projection. `structure.rs` lists `rep.rs`
   as a step of a comparison, which notes the unknowns it meets, and a
   record's `rep` by projection holds whatever the former is. So I read
   this as allowed. It is the pattern `conventions.md` names as the live
   defect, though, and it is worth a test.

## Ten to make one, and where

1. The library member a role names, applied: 12 copies into
   `library::library_value` (`luminus_checker_asking`), answering the
   value and its type. Keep `lemma`'s "none where refused" as its own
   named reading.
2. Whether a value is a role's former applied: about 10 copies into
   `roles::plays` and `played_call` (`luminus_checker_state`), after
   checking point 2 above.
3. One-variant views: 178 lists into `if let` or a macro, in each enum's
   own crate (`luminus_terms`, `luminus_values`, `luminus_reduced`,
   `luminus_syntax`, `luminus_typing`). Less to trust and less to grow.
4. The `known.rs` preamble: 36 copies into `external_type` and
   `definition_type` next to `former_type` (`luminus_rules`).
5. `drain_since`: 2 copies into one function in `luminus_checker_state`.
6. The family of a known former: 3 copies into `known_argument` in
   `luminus_conversion/src/known.rs`.
7. Collecting the arguments of an applied node into a `Vec`: written in
   `known_member_of`, `rep.rs former_of`, `cells.rs number_and_fields`
   and `played_call`. One method on the region in `luminus_values`
   (`arguments(given) -> Result<Vec<Value>, Wrong>`).
8. The table of paths of sites: `facts.rs` and `ranks.rs` into one
   `Paths` in `luminus_levels`, which `replay/uses.rs` reads too.
9. `attributes`, `optional_list` and `branch`, equal in syntax and
   reduced. Only if a trait over children is wanted for other reasons.
10. Layer boilerplate and forwarders: a macro in `luminus_work`, beside
    `Layer`. Only shorter. Last.

## What I did not get to

- Families past #45, and #31 to #45 inside one crate, beyond reading
  each pair once.
- Point 2 of "The copies that differ": a program that shows the two
  readings disagree, or a proof that they cannot.
- A tree-based pass (Deckard), which would catch copies whose tokens
  differ by more than the LCS allows but whose structure is the same.
- Near-misses outside `fn` bodies: arms of one big `match`, tables of
  constants.
- `luminus_cli/tests` and the test modules, which the script leaves out
  by design.
