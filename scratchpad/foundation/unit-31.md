# Unit 31: rules with conditions

Rows: a7.16 (`conditional_rule.lus`), a7.15 (`rule_list_lhs.lus`), a6.9
(the list lemmas as rules, read by `tests/memory`), a6.10
(`contents.lus`), a4.40 (the length laws as rules), a4.41 (the three
laws of addresses as rules). Branch `unit/31-rxkea9`.

## Who reads a conditional rule, and what the kernel is left

- A rule's conditions are the binders its left side does not name. Each
  is of a proposition type, else LUS2051 (the test of an unnamed
  `m: Natural` stays refused).
- Conversion never reads a conditional rule. It goes in a tree of its
  own beside the tree of each head (`rules_in_force.rs`,
  `Head::conditional`). `has_rules`, the critical pairs and
  `Kernel::admit` see only the unconditional tree. A block that states a
  conditional rule (`Stating::Rule`) is refused (`Wrong::NoRule`).
- The two decided procedures read it through one matcher. The kernel's
  tree proposes the candidates and the values of the named parameters
  (`Check::conditional_matches`, the same walk as `match_node`, with
  every leaf collected). The elaborator then walks the lemma's
  telescope. Each condition is its goal at the values before it, asked
  quietly of the driver under the goal's one budget. The call is
  compared with the left side by conversion, and a bridge `.Reflexivity`
  is added where the two values differ.
- What the kernel gets is the lemma applied to those values and to the
  proofs found. It is a hypothesis of the `decided` term, or a step of
  the closure's proof, typed as any call. The kernel calls no decider and
  reads no conditional rule. The trust does not grow.
- A condition neither proved nor refuted is reported in the failure
  (`Failure::Refuted { undecided }`). `cases.rs` splits on `decide(G)`
  through `generalized`. In the branch `.Yes(p)` the rule fires; in
  `.No(q)` a rule with the opposite condition fires. The goal holds where
  both branches hold, and otherwise the failing branch is the error.
- No confluence or termination is asked of a conditional rule. Its
  instances are equations added to a congruence closure and to a set of
  facts, not orientations of a rewrite: the answer does not depend on
  the order they are added in, so there is no critical pair to join.
  The loop of instances ends at the goal's budget (`Searching`), which
  refuses and accepts nothing.

## The matcher (`luminus_elaborator`, `conditional.rs`)

- It replaces `content_steps` and `length_steps` (`contents.rs`).
- One worklist walks the values the procedure reads: the atoms of the
  arithmetic's reading, and the sides of the closure's equations with
  their arguments. Each value is visited once, with a seen-set.
- A call whose head has conditional rules is matched. The right side of
  each instance is pushed onto the worklist.
- Time: O(1) for a head with no conditional rule. Otherwise one walk of
  the tree, one conversion for each candidate and one quiet question for
  each condition.
- Not read yet: a list equal to a call only by a hypothesis. Matching
  modulo the closure's classes is E-matching (de Moura and Bjørner,
  2007).
- The unconditional laws (the lengths, the `drop` of a content, the
  addresses) leave the tables. Conversion reads them where any head is
  read, so the arithmetic and the closure see their right sides.
- `array_length`, a fact about a variable stated in every file, stays
  the one step of a length that the arithmetic adds.

## A list in a left side

- `Rule::read` reads a `Form::List` as `.Prepend` keys and then `.Nil`,
  from the constructors of its `List` former. A position records the
  list term and the item it starts at.
- `pattern_at` (`rule_stands.rs`) builds such a position from the
  constructor at its built children, so a critical pair replaces one
  inside it as it does elsewhere.
- Matching needs nothing new: `symbol_of` already reads a list value as
  its constructors.

## The order a rule ends by

- RPO with multiset status refuses `content_at(drop(n, c), i) ->
  content_at(c, n + i)` and the law of an offset of an offset. In both,
  an argument moves into a sum with a part of the inner call, which a
  multiset of arguments cannot dominate.
- A status chosen at each comparison is unsound: with `a > b`,
  `f(a, b, b) >lex f(b, a, a) >mul f(a, b, b)`. The path order with a
  status fixed for each head, multiset or lexicographic, is well founded
  for any such choice (Kamin and Lévy; Dershowitz). It is what AProVE and
  CiME search.
- What each status orients:
  - Multiset alone refuses the `drop` law, the offset law and
    associativity, `append(append(a, b), c) -> append(a, append(b, c))`.
  - Lexicographic alone refuses a rule that permutes the arguments of a
    head with one smaller, `f(s(x), y) -> f(y, x)`. No rule of the tests
    or of the library is of that kind.
  - A status for each head accepts both.
- So the status is per head, found from the rules of the head's file:
  - A head stays open while every rule so far ends under either status.
  - Each rule's check tries every open head it compares both ways, which
    takes O(2^k) readings of the order for k open heads, a handful. It
    keeps the assignments under which the rule ends (`Rules::ordered`).
  - The rule stands where one of its assignments meets one assignment of
    each earlier rule of the file (`Rules::statuses`). This is a search
    with backtracking, bounded by `Limits::steps`.
  - So which rules stand does not depend on the order of the statements,
    except which one of two that cannot stand together is refused. That
    one is LUS2051 ("statuses disagree").
  - A head of another module has the status its own file's search gives,
    multiset first. Its file is whole before any module that reaches it,
    so every module reads one status.
  - The kernel is shown nothing new. The order is the proposer's
    question (`rule_stands.rs`), as before.
- The lexicographic status reads the arguments in the order of the
  binders, but a binder another binder's type reads comes last, since it
  is fixed by that value: `T` and `n` of `at_offset` are fixed by `at`.
  In the order as written, `n` against `m` stops the comparison of the
  offset law.
- With this, every rule the tests and the library state ends, and the
  heads that multiset oriented keep it.
- Weighed and not taken:
  - KBO orients the offset law but not the length laws, since `T` is
    copied.
  - The subterm criterion of dependency pairs (Hirokawa and Middeldorp,
    2004) and size-change (Genestier, FSCD 2019, Dedukti's
    SizeChangeTool) need the definitions' calls in the same graph,
    which the stated lists of `termination.rs` do not give.
- The cost is one comparison for each pair of positions, as before, and
  a lookup of the status of each head compared.

## The library

- The length laws are `Computes` (they already pass the order).
- So are `drop_shifts_contents_by_count`, `offset_of_offset` and
  `offset_whole`. The cell law follows from the offset law by unfolding
  `at_cell`.
- The conditional rules of `content_at` are `Computes` with their
  conditions. `update_writes_its_index` is restated with `j` and
  `same: i == j`.
- About 15 roles leave `roles.rs`: the length lemmas and the content
  lemmas.
- The `Filled` and `Full` tables (`cells_filled`) stay for unit 32.

## Shared

- `Check::conditional_matches`.
- `conditional::steps(check, roots, at) -> Steps { made, undecided }`.
- `Failure::Refuted { undecided }` with the split in `cases.rs`.
- Units 32, 33, 47 and 48 build on these.
- It touches no field of `Check` or `State`, which unit 11b's `trial`
  restores.

## Research

- Conditional rewriting: decreasing CTRS (Dershowitz, Okada and
  Sivakumar, 1988). Without decreasingness, joinable critical pairs do
  not give confluence. Not needed here, since conversion reads none.
- Lean 4 `simp`:
  - `Simp/Rewrite.lean`, `synthesizeArgs`: a Prop argument is
    discharged, and on failure the lemma is not used. `maxDischargeDepth`
    is 2.
  - It splits on nothing; `split` is a separate tactic.
  - The split here is the one cases already makes.
- Agda `REWRITE` (manual): the left side is neutral, every variable is
  in a pattern position, and there are no conditions. Confluence is
  checked only by an option; termination is not checked.
- Rocq rewrite rules (manual, 9.1): neither confluence nor termination
  is checked.
- Cockx, Tabareau and Winterhalter, "The Taming of the Rew" (POPL 2021):
  - Left sides are linear, in orthogonal blocks. A non-linear left side
    breaks confluence (`f X X`, `f X (S X)` with `ω -> S ω`), and with it
    subject reduction.
  - Here a parameter met twice is compared by conversion, and every
    critical pair is checked against the rules in force.
- Dedukti (Hondet and Blanqui, FSCD 2020):
  - Decision trees, non-linearity as a conversion test postponed to the
    leaf, as `rule_at` does here.
  - Termination and confluence are left to outside tools.
- E-matching (de Moura and Bjørner, CADE 2007), and Dafny's
  `DafnyPrelude.bpl`:
  - `Seq#Index(Seq#Update(s, i, v), n)` is the trigger, with the
    condition decided after the match.
  - This is the model taken here: an instance per match, conditions
    decided after, and a budget in place of the generation bound.
