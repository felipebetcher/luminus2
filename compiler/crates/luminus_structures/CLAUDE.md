# The structures

What more than one crate needs to hold data, each here because something
uses it. Nothing here knows a term or a rule.

- `Id<T>` and `Table<T>`: a typed index of 32 bits, never zero inside, and
  the dense vector it indexes.
- `InternTable<T>`: makes equal things one id, for things their owner
  holds. The caller gives the hash and says whether a candidate is the one.
- `Identity`: whether two are one object as they stand, which every
  type with equality has by it. A handle whose object may still wait (a
  value of the checker that waits on a hole) has identity and no
  equality, so comparing it with `==` does not compile; `Identified`
  keys a map by identity.
- `Names`: each text once, as a `Name`.
- `Memo<K, V>`: a map of answers that forgets what was added since a mark,
  or asks again about each.
- `Marks`: which entries of the young end of a table are kept, and where
  each goes when the kept ones slide down; `Table::keep` slides them.
- `PersistentMap<K, V>`: a map that is never changed; adding a key gives
  another map that shares all but one path with the first.
- `PersistentMaps<K, V>`: maps that are never changed, in one arena, each
  a `MapRoot` handle of a word; read only through the arena that made
  them. The machine's contexts hold them.
- `Chains<T>`: lists that share their tails, each a handle to its first
  link; `Chains::interned` makes equal lists one handle.
- `Slots<T>`: a table whose values can be taken out, the place freed
  last taken next.
- `Column<K, V>`: values beside some of the handles of a table, read by
  the handle with no hash.
- `Interner<T>`: values made one id each, held in a table and found by
  an `InternTable`.
- `Queue<T>`: first in, first out.
- `InternedSets<T>`: sets that only grow, through `&`, each an
  `InternedSet` handle of a word that is one for equal items: a treap
  of interned items whose nodes are interned, so a union reads only what
  the two differ in. A reader is given the items sorted by an order of
  its own, of what they are.
- `Shareable`: what rules that run interleaved may share, an auto trait
  that nothing holding an `UnsafeCell` has; `Arena<T>`, the shared thing
  that changes: values pushed through `&`, each read back by the handle
  its push gave, with no length while shared; `Interned<T>`, an arena
  that keeps each value once; `Filled<K, V>`, the memo of a pure
  function; a `Handle` of either, with equality and no order, since its
  number follows the order of the steps; `Kept`, what a rule
  keeps of its own across its steps: `Array`, `Dictionary` and `Boxed`,
  never changed once made, each by a `Copy` handle with no equality;
  `Trie`, the one hash array mapped trie that `Dictionary` and a run's
  `FrozenMap` (`luminus_rules`) both are, generic over a `TrieNode`, which
  says where the slices of its nodes live;
  and `Tally`, a count rules add to and none reads, for a measure.
  Their module is the one place of the compiler with `unsafe`.
- `Numbering`: how an arena numbers its handles and the machine its
  cells. Where debug assertions are on, a cipher drawn per run
  (`LUMINUS_NUMBERING`, or `numbered` for a part of a run), so a test
  that compares two draws finds an answer that reads a number; where
  they are off, the index, at no cost. An arena made `by_place` is
  numbered by the index whatever the draw, for a store whose field is
  too narrow for a drawn number.
- `natural`: arithmetic on natural numbers of any size, written as words
  of 32 bits: the order, the sum, the difference, the product, the
  quotient and the remainder, the shifts, and decimal numerals. It is
  what the kernel trusts where it computes on closed numbers, so it is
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
  next. `clippy.toml` refuses the standard map and set.
- `ContentOrder` (`content.rs`): the order by structure, by what data
  hold and never by when they were made; a handle compares what it
  points to in the store its world names (`Stores`, `contents!`), and a
  handle of a local store (a term or a site of one block) inside the
  store a field before it names (`LocalStore`, `NamesLocalStore`). A
  world over another names its own stores and asks the other for the
  rest (`contents!`, `within:`).
- `OnDisk` (`disk.rs`): a value written as bytes and read back as the
  same value, its parts in order; a map is read back in its order. Its
  derive is `luminus_rule`'s, which this crate gives on with the trait.
  A reading of bytes no writing gives is `Damaged`, never a value.
- `strongly_connected`: the strongly connected parts of a graph, each
  after those it reaches, with a stack of its own.
- `GrowingStack` and `deeper`: a recursion that goes on to a new stack
  where the one in use is near its end, so its depth is bounded by the
  bytes allowed and not by the stack of a thread. The room of the thread
  a walk begins on is read from the system, never said by its caller.
  `Stacks` is the most of that room a walk takes and the size of the
  first stack it grows, which change no answer. The one module of the
  workspace with `unsafe` (`stack.rs` says what it stands on).

It depends on nothing.
