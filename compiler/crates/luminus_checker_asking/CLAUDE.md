# The askers

The layer of the readers and askers of the rules (`Asking`), over the
state (`luminus_checker_state`) and what it says
(`luminus_checker_report`): each question the checker asks the rules
and what it reads of their answers, the heads of loops, the table of
instances and the hypotheses of the scope. It shows the layers above
its functions and the methods of `Asking` that change its parts; its
fields are private to this crate.

What is written about a module is in the `//!` header of its file.

## Modules

- `actions`: which definitions of a block are actions, found once for the
  block from the reasons the rules logged, and stated for the rules to
  hold where the block ends.
- `addresses`: an address as a root and its steps (a field of a
  constructor, a cell, a range, a view, a cell at another type, as the
  rules read them), the one place where the search tells
  two addresses apart: two steps by number or by decided arithmetic, the
  same, inside, covering, apart, overlapping or in doubt; and where each
  kind of step is cut and mended.
- `crossing`: an `external` at the C boundary, what does not cross
  (LUS6010, LUS6013, LUS6015), and its symbol kept for the table of the run.
- `function_drivers`: the drivers of a telescope of binders, of a
  function type, of a tuple type and of a function, each of which
  leaves the scope as it found it on every path, so no caller leaves the
  binders it entered open; and the binders of a signature as the source
  writes them, with the holes in the place of their arguments.
- `heads`: the head of a loop, where its entry and its calls meet: a
  part of the type of each value carried with parts is an unknown, at a
  log what the turns add to the index at the entry (`Part::log`), the
  body is walked once, each call is a path that waits (`steps.rs`,
  `Step::Turn`), and once the body is walked each part is decided over
  the paths, kept, following a written variable or opened, and the calls
  are made; a step that cannot wait reads through one door
  (`where_it_stands`), which keeps each part the reading rests on, and
  a reading whose answer holds whatever a part becomes reads with every
  part open first and through the door only where that finds nothing
  (`found_where_it_stands`); a
  comparison as it stands is that door (`Asking::converts_where_it_stands`,
  over the rules' three answers, `AsItStands`), and one where a part
  that differs opens is `converts_with_parts_open`; a reading that
  refused for an unknown rested on it (`refusing_where_it_stands`), and
  a rule that rests on what it read of a part is kept for
  by its driver (`kept_where_read`, `luminus_checker_asking`, `parts.rs`); and whether a part is
  the whole (`is_whole`), and
  the readers of a content, of the constructor a content holds or a shell
  keeps, of a cut and of a cut by `Divisible` where a step stands are its
  (`content_value`, `content_constructor`, `kept_constructor`,
  `cut_pieces`, `divided_pieces`).
- `instances`: the table of instances: the slot of a declaration, its
  lookup and the stage that solves an unknown at a slot (`from_table`).
- `layer`: this layer (`Asking`): the heads of the loops, the chain of
  goals the table of instances gave, the hypotheses of the scope, and
  the bindings and comparisons that wait for the end of the block.
- `library`: a member of the library read and applied by its role,
  the types the search writes of them (an array, an equation), and the
  one finder of a call of the member that plays a role
  (`library_call`), read through bindings, rigid or waiting.
- `log_entries`: logs (`#[log(binder = monoid)]`): the one reader of
  the logs of a token's former (`stated`, read by `logs_of` and
  `log_positions`); and the taking off of the start of a log from an
  index (`taken_off`), which the search reads where a type asks entries
  to be found (`answers`), where the step stands, and a meeting where an
  index differs and a loop's head at each call, as it stands.
- `parts`: the one driver of a rule whose premises are parts
  (`luminus_rules`, `parts.rs`): `cast`, `ap`, the address of a field,
  the cut, the mend, a list, an array, a list of cells seen as an
  array, the address of a view and a move of one; a step whose reading
  of a part rests on a part of a loop's head keeps it and is asked
  again.
- `shapes`: the readers that take a value apart by its shape, one for
  each question (the member at its head, the member it is a call of, the
  kind of a type, the neutral it is, a literal), each told where it
  reads: as it stands, or where the step stands, which keeps a part of a
  loop's head the reading rests on (`heads::where_it_stands`); the
  structure test lists who else reads the rules' `shape` (`DECIDERS`).
- `token_requests`: what a request of the search for tokens reads: the
  head of the type asked, whether it is open, whether a token matches
  it, and the address it names.
- `unify`: going on from what conversion left blocked (an unknown
  alone, applied to variables, or inverted, and the pairs asked again),
  the one answer every driver gives a rule that waits (`went_on`,
  `answered`), the askers of the rules' questions that go on from what
  they left blocked (`fit`, `converted`, `applied`, `give_fitted`,
  `tuple_at`, `give_record_field`, `constructor_fields`,
  `written_back`), and the hypotheses of the scope kept by head
  (`Hypotheses`).
- `operands`: an operand of a call the checker writes (`Operand`).
- `views`: the view of a type into a number system, an instance of
  `View` the table holds at its former, and the facts the checker makes
  through it: ranges, equations and differences of numbers, and a goal
  `a == b` read as one of numbers.
- `woken`: what woke of this layer, taken up: a comparison or a kind
  asked again (`taken_up`, `drain_since`); a fit is the comparison
  alone, and what it woke is taken up by whoever drains next.
