# Forms

The rules of the calculus, each written once: a rule owns the order of
its steps and its checks, and is given each part by whoever drives it
(`forms.rs` says the pattern, `call.rs` shows it).

- A rule calls nothing of its driver: no closure crosses into it, and
  it hands a step back where it needs a part. A rule that walks a part
  itself has one driver, not two.
- A step a rule goes on by implements the sealed `GoesOn`
  (`kernel/steps/waiting.rs`); a crate above has a step only from a
  rule.
