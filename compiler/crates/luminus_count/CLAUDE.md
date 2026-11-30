# The count

The third layer of the rules (`compiler/architecture.md`, Who runs the
rules): the count of uses as a log the rules write and one replay that
reads it, with the analyses the replay calls. A rule of typing does not
count: it writes what it knows as an event, and the replay judges the
log once a statement is finished and once the member is whole.

It depends on `luminus_conversion` (the layer beneath, which it asks
the class and the kind of a type, and the refinement in force),
`luminus_work`, `luminus_values`, `luminus_levels`, `luminus_terms` and
`luminus_structures`. It knows nothing of typing, of a `Typed`, of a
step, of a bracket or of a statement: what a rule takes of a part is
typing's, and the count holds only where the part stood
(`CountStood`).

- `layer.rs` is the check at this layer (`Counting`): the log of the
  member in work, what each body ran and the binders called through
  (`memos.rs`), the spots that leaned on a member not decided yet, and
  whether a bracket closed on another check; its mark and rollback; and
  the methods through which the layers above log and ask: where the
  count stands, a statement in front, a member written inside another,
  a slot for what may not end, the value of a definition.
- `here.rs` is what a position is (`Here`): the one answer to whether
  anything is counted there, whether a type stands around, how a value
  given there is held, what code stands there and what the checker
  computes around it. The rules make it as they enter a position, and
  the replay makes it again from the log with every class known; its
  state is private to the module, and every reader, in the rules, in
  the replay and in the checker, asks `Here`.
- `for_rules.rs` is what this layer offers the layers above it and no
  one else (`CountingForRules`): a trait that `luminus_rules` does not re-export,
  so whoever drives the rules cannot name it. A public method of
  `Counting` is one a driver may call: a rule it runs, or a read that
  makes nothing. A method only the layers above call is private to
  this crate and offered through the trait.
- `log.rs` is the log and the events the rules log, and where the count
  stood at a part walked later (`CountStood`, `count_resumes`).
- `replay.rs` and `replay/` are the one engine that replays the log and
  the analyses it calls at fixed hooks: the count of uses, what is
  closed, what runs, the atomic region, captures, copies compiled.
- `action.rs` is the reasons of a verdict (rule 6 of Rules) the replay
  keeps; `constant.rs` what the checker computes and where it stops;
  `looks.rs` a look; `logged.rs` the log as a reader outside the rules
  reads it; `entries.rs`, `frames.rs`, `matching.rs`, `records.rs` what
  the count reads of the open entries, of a type that holds a frame,
  of a `match` and of the type of a field.
