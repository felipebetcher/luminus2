# The erased copies

The data that passes from the rules to the backend: what a build runs,
with only what runs left in it. The walk of copies writes it
(`luminus_rules`, `copies/`), the backend reads it, and `luminus_cli`
hands it from one to the other.

- It is data and nothing else. No rule is here: what runs, what a layout
  is and what does not cross to C are decided by the rules, and written
  here as answers. A reader that needs to decide again is reading the
  wrong thing; it asks the rules for one more answer to write.
- It holds no type of the rules and no value: what the backend needs of
  a type is written as numbers and C types, so the backend depends on
  base crates alone.
