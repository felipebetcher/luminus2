# The layout

How a type lies in memory (`compiler/architecture.md`, Who runs the
rules): `layout(T)` and `rep(T, v)`, which conversion opens and does
not define, and how a value crosses to C. It sits above conversion and
keeps no part of its own.

- Conversion reaches this crate only through `Externals`, the two
  functions the check is made with (`EXTERNALS`). A call from
  conversion into a function here by name is a cycle of crates; what
  conversion needs of a layout's decision (`constructors_laid`) stays
  in conversion.
- An operation is a function over conversion's view
  (`&mut Converting`). What it asks of conversion goes through the
  traits of `luminus_rules_conversion::rules_only`; the writer and the
  machine are lent apart (`WorkForRules`). What only the rules above
  may call is `rules_only::LayoutForRules`, which `luminus_rules` does
  not re-export.

It depends on `luminus_rules_conversion`, `luminus_rules_block_in_work`, `luminus_values`,
`luminus_terms` and `luminus_structures`.
