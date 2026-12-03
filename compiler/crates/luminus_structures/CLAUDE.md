# The structures

What more than one crate needs to hold data, each here because something
uses it. Nothing here knows a term or a rule.

- `Id<T>` and `Table<T>`: a typed index of 32 bits, never zero inside, and
  the dense vector it indexes.
- `InternTable<T>`: makes equal things one id, for things their owner
  holds. The caller gives the hash and says whether a candidate is the one.
- `Names`: each text once, as a `Name`.
- `Memo<K, V>`: a map of answers that forgets what was added since a mark,
  or asks again about each.
- `Marks`: which entries of the young end of a table are kept, and where
  each goes when the kept ones slide down; `Table::keep` slides them.
- `Trail<U>`, `TrailedMap<K, V>` and `TrailedRows<T, C>`: what a
  checkpoint takes back, the changes made while one is open, each kept
  with what undoes it, and a map and a list of rows changed in place
  over such a trail. The one structure of the rules and of the
  checker for what an attempt changes in place.
- `PersistentMap<K, V>`: a map that is never changed; adding a key gives
  another map that shares all but one path with the first.
- `natural`: arithmetic on natural numbers of any size, written as words
  of 32 bits: the order, the sum, the difference, the product, the
  quotient and the remainder, the shifts, and decimal numerals. It is
  what the rules trust where they compute on closed numbers, so it is
  the schoolbook algorithms and no library.
- `integer`: `Integer`, a word while its value fits one and words of
  `natural` past it, and `Rational`, each with one spelling. A
  certificate of decided arithmetic is checked with them.
- `Lines`: where each line of a text starts, to turn an offset into a line
  and a column. `find_byte` finds a byte eight bytes at a time.
- `hash_words` and `WordHasher`: the hash of the tables of a run. A key
  that outlives a run is not this hash.
- `Map` and `Set`: the hash map and set of the compiler, whose order is
  the order of their insertions: entries in a vector and a table of their
  places, the design of the `indexmap` crate. An answer that follows the
  order of a map follows the work that filled it, never the hash of a
  key, which for a key that holds an address changes from one run to the
  next. A map truncated to a length holds what it held at that length,
  where only new keys were inserted since. `clippy.toml` refuses the
  standard map and set.
- `strongly_connected`: the strongly connected parts of a graph, each
  after those it reaches, with a stack of its own.
- `GrowingStack` and `deeper`: a recursion that goes on to a new stack
  where the one in use is near its end, so its depth is bounded by the
  bytes allowed and not by the stack of a thread. `Stacks` is the size
  it takes the first thread to have and the size of the first stack it
  grows, which changes no answer. The one module of the
  workspace with `unsafe` (`stack.rs` says what it stands on).
- `setting`: what a walk sets for its own extent and puts back after,
  in the rules and in the checker: one bracket (`with`), the only code
  that puts a `Setting` and puts it back, a field of a layer
  (`field_setting!`), several as a tuple, the last put first back.

It depends on nothing.
