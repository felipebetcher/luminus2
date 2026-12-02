# The checker's state

The bottom layer of the checker over one block: the rules' check and
the checker's own state side by side (`Checker`: `rules` and `state`),
the scope, the unknowns and what waits on them, the logs, and the
lookups of names, roles and instances; and what every layer is made
with: the trait of a layer and its brackets (`CheckerLayer`, `layer!`), the
logs of a layer (`logs!`) and its parts in work (`Context`,
`frames!`). The crates above read the state by a method each and change
it by one method each; its fields are private to this crate.

What is written about a module is in the `//!` header of its file.

## Modules

- `attributes`: the attributes of a top-level statement, read against
  one table of their arguments and places.
- `context`: the parts in work around the walk as a stack of frames for
  each layer that keeps them, of the kinds of that layer (`frames!`):
  the calls whose binders given last stand for variables (`luminus_checker_asking`),
  the fronts, the statements open, the fuels, the calls and the
  lambdas' environments (`luminus_checker_tokens`), and the ends, loops, functions that
  call themselves, labelled `type`s and bodies (`luminus_checker`); each kind
  found in O(1), and every layer's set aside together (`CheckerLayer::set_aside`);
  a frame that outlives the function that pushes it is ended by the
  value its push gives (`PushedFrame`).
- `checker`: the bottom layer, the rules' check and the checker's own
  state side by side (`Checker`: `rules` and `state`), why a step gives
  no answer (`Stop`: reported, refused, or a wait, which `?` passes up,
  and `Reading`, the ways a reader goes on past an error, each of which
  passes a wait up), the attempt, the
  scope as a tree, and the walk from one scope to another. The fields
  of the state are private to this crate: the layers above read them
  by a method each and change them by one method each, the logs and
  the cycles of calls too.
- `dependents`: the locals of the scope by the locals their types
  name, and apart by those their values name, each entered when first
  asked for, and a local whose type or value holds an unknown not solved
  yet kept apart until it is (`Dependents`).
- `layer`: the layers: each crate a struct that holds the one below
  and reaches it by dereference, and says its own fields through one
  trait (`OwnFields`: marked, kept, taken back, set aside and made anew
  as a statement starts), which `layer!` chains with the layer below;
  the brackets that run code of a layer above, generic over the layer
  given (`CheckerLayer`: an attempt, a statement started, a value
  computed). A layer of the checker is a layer of the rules' too, so a
  level that nests is `Nesting::nested`.
- `kept`: what an answer kept across steps of the walk read, the
  deepest refinement its reading read (`Stamp`), and where it still
  holds; nothing kept is read again where the run takes no shortcut.
- `logs`: what the checker appends over a block, held in one value so
  that an attempt given up drops all of it.
- `main_of_build`: which function is `main` of a build, the one question
  every gate of the checker that treats `main` apart asks.
- `operations`: what the checker reads of the operations of numbers
  (`luminus_names`, `operations.rs`): the operation a function of the
  prelude is, the numbers an operation is at (`Domain`) and how the
  source spells it (`Spelling`).
- `path_index`: what the path to where the search stands used, read
  from an index of the rules' log of its own.
- `resolve`: what a name and a path of the source stand for, and the
  instance the table holds at a slot (`CheckerState::instance`).
- `roles`: who plays each role, the one lookup, `CheckerState::role`, the
  check of a declaration against its role's expected type, and the one
  finder of a call of the member that plays a role (`library_call`),
  read through bindings, rigid or waiting.
- `setting`: what a walk sets for its own extent, a field of any layer
  or where the walk stands, and puts back after: one bracket (`with`),
  the only code that puts a setting and puts it back, several as a
  tuple, the last put first back.
- `termination`: which cycles of calls of a block are whole, and the list
  each definition goes down by.
- `unknowns`: the unknowns of the block in work, what waits on each, a
  step that waits naming what its layer keeps by its index
  (`Waits::Walk`, `Waits::Tokens`), and the trail an attempt is given up
  by.
