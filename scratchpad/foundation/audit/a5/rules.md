# Audit 5, rules: `tokens.md`, `concurrency.md`, `library.md`

This file judges each rule of the 86 rows of `map.md`, using the same
units. A row below is a rule that is not `keep`. Sureness is high, medium
or low. The precedents from other systems are cited from their documented
behaviour. Where a probe of `p/` settles a point, it is named.

## Rules that are not `keep`

| Rule | Kind | What to do instead | Argument | Sure |
|---|---|---|---|---|
| tokens.md, Private constructors and Building: "never built, in any file" | no gain | Say "never built outside its module". | The guarantee is that every value comes out of a function of its module. Inside the module, the search building `.(key = key)` is the module writing it, which it may do by hand. Rust and OCaml put privacy at the module boundary, and anything goes inside. `tests/tokens/building.lus` already relies on building inside the module, and the compiler does it (p/private_inside.lus). Refusing it buys nothing and makes the module spell out each token. | high |
| tokens.md, Copyable data | duplicate | Keep it in theory.md (Classes, rule 2); tokens.md links there. | theory.md:11, 190 and 223 state the classes, `free Type`, and the class found after substitution. | high |
| tokens.md, Returning a token with a result | duplicate | Keep it in syntax.md (Functions, The result; Tuple types). | syntax.md:706 to 716 and 75 to 77 state the bare name as a field of its parameter, and that what is not named does not come back. | high |
| tokens.md, Lambdas, first paragraph (erased captures, no non-objective fact, a token as a binder) | duplicate | Keep it in syntax.md (Functions, 742 to 785). | syntax.md says the same with more detail (paths, `Objective`, LUS4004 and LUS4028). | high |
| tokens.md, Lambdas, second paragraph (actions, calls through function values) | duplicate | Keep it in theory.md (rule 6). | theory.md:290 to 323 state the same, including the `ghost` exception and binding in front. | high |
| tokens.md, Candidates: "A token in the value of a loop ... is a field of `done`" | special case | Drop the sentence. It is "a local that holds a record ... or a tuple". | The value of a loop is a local like any other (p/loop_value.lus behaves the same as a call). | medium |
| tokens.md, Facts that the search reads: "a `Frozen`, an `Invariant`, a `Permanent` or an `Exposed`", by address or by name (also syntax.md:1029 and 1131) | by name | Make a fact a class of former: an erased former the library declares with no constructor, of sort `ghost Type`. Such a binder left out is found among the facts in scope by the arguments its request fixes (the address where it has one), its open arguments are unified, and it is copied, not used. | Four names in three places. A new fact of the library, such as one in `atomic.lus`, would need the spec and the compiler changed. VeriFast and Viper treat any predicate alike and need no list. The compiler already reads the address by type, as the first `Pointer` argument (`tokens.rs` header). | medium |
| tokens.md, Facts that the search reads: "A proposition of a call is answered by a hypothesis in scope" | duplicate | Keep it in syntax.md (Application, "A proposition left out"). | It is the same rule; `unify.rs` `hypothesis` cites syntax.md. | high |
| tokens.md, The search: each fixed argument is proved the same "by conversion, and for an address, a `Natural`, an `Integer` or a `Part` by Decided equality" | special case | Every fixed argument, whatever its type, is proved the same by conversion and then by decided equality. Decided equality already answers a goal `Equal` at any type (proofs.md, Decided equality). | The list refuses `Count(xs)` against `Count(ys)` with `Equal(xs, ys)` in scope at a `List`, which is sound since `Equal` is equality. One comparison is less to state and to build. | high |
| tokens.md, The search: "A request that fixes the content ... compares it ... by conversion, then by Decided equality ... LUS3002" | special case | Fold it into the general rule above; the content is a fixed argument. Keep only what is special: forgetting before `.Uninitialized`. | Same comparison, same code. | high |
| tokens.md, The search: the address chooses "for an `Access`, an `Allocation`, a `Frozen`, a `Device`, and the `Cell`, `Seen` and `Turn`" | by name | "Where the former has a binder of type `Pointer(_)`, the first such argument is the address, and it chooses". | That is what the compiler does (`tokens.rs`: the first `Pointer(_)` is the address, read by type). The list must grow with every library token at an address. | high |
| tokens.md, Where the search runs: "A request that mentions an unknown that is no open argument of its call waits for the end of its statement; one that still does there is LUS2002" | unclear | State whether the search at the end of the statement may fix that unknown from the one candidate that answers. | Reading one: the unknown is still there, so LUS2002. Reading two, the compiler's: "where only a token as it stands answers it", so `n: Natural = _; take(n = n);` fixes `n = 3` (p/order.lus). The second accepts more and is still unique, as the search never guesses. Take it. | medium |
| tokens.md, What a request takes: a fixed part takes "the difference of two literals, the other part where what is held is a `part_sum` with the part asked, and `part_half(p)` where `part_half(p)` is asked of `p`" | special case | A fixed part `q` is split off a held `p` where decided arithmetic proves `q <= p`, leaving `p - q` (nothing where equal). | Parts are read by decided arithmetic (proofs.md). The three forms are syntactic cases of one inequality. The narrow form refuses `1/3` of `1/2` held as `p` with `p >= 1/2` known. The compiler does not even do `part_half` (p/parts.lus:19). | high |
| tokens.md, What a request takes: "An open request at a field and one at the whole record take a half each" | special case | Several open requests that one token answers take a half each, in order. A request below the token's address cuts its half down to the step asked. | It is the rule of several open requests on one access, plus the cut by field that every request already does. | medium |
| tokens.md, What a request takes: "An access splits by part only under `Splits(T)` ... Otherwise a split is LUS4019" | duplicate | Keep it in proofs.md (`Splits`, 905 to 935), which also gives the code. | memory.md:268 says it a third time. | high |
| tokens.md, Cutting and mending, by field (record or variant, `.Uninitialized`, the shell) | duplicate | Keep it in memory.md (A record in a cell: the cut and the mend); tokens.md links. | memory.md:255 to 290 state the cut, the mend and the shell in full. | high |
| tokens.md, Cutting and mending, by part: "An `Allocation`, a `Stake`, a `Device` and a `Seen` split and join the same way"; also proofs.md `Splits` and memory.md:265 | by name | Let the library declare a former fractional, the way Iris declares `Fractional Φ` (`Φ (p + q) ⊣⊢ Φ p ∗ Φ q`, iris/bi/lib/fractional.v) and its proof mode reads the instance. Its declaration states the `Part` binder and its split and join moves. The search splits and joins any such former, `Splits` holds of it, and a cut scales it by part. | Three chapters each list five formers plus `A.Owned`, and the compiler would branch on each. One property covers them, and any token a library writes. VeriFast and Viper give any predicate a fraction. | high |
| tokens.md, Cutting and mending: a step inside a cell "takes the proof apart with this lemma of the prelude, `full_content_is_initialized_filled_value`" | how, not what | Keep what: a step inside a cell whose content is full reads the value, else LUS4005. The lemma goes to memory.lus as a comment on the move. | Which lemma the checker writes changes no accepted program. | medium |
| tokens.md, Cutting and mending: "A `Device` is cut by field into the `Device`s of the fields ... with no shell" | by name | It follows from a library-declared cut of a former, like the fractional property above. The library declares how a former is cut by field and mended (with a shell or none), and `device.lus` states it for `Device`. | Only `Device` has the "no shell" exception, and the reason is in its library. | medium |
| tokens.md, "The pieces of a cut stay in scope ... Mending a record gives back the content of its shell ... otherwise it asks part 1" | duplicate | Keep it in memory.md (the mend). | memory.md:284 to 290 say the same. | high |
| tokens.md, Where paths meet | duplicate | Keep it in syntax.md (`match`, Tokens) and values.md (`loop`). | The paragraph only points there; LUS4023 is defined there. | high |
| tokens.md, What the checker knows: "A fact is a hypothesis of a hole only where the hole speaks of what it speaks of ... A fact of two tokens is stated only where a problem ... names what it speaks of in each token" | how, not what | Say the five facts hold of the tokens in scope. A compiler may leave out a fact that cannot change the answer. | It is a filter for cost. It can be seen, though: two whole accesses at one address make `apart` contradict, so any goal follows. Under the filter, a goal that does not name those addresses is refused. No real program needs that, so the filter is fine as a stated cost bound, not as the meaning. | medium |
| tokens.md, Frozen: "A string literal has its `Frozen` ... and so has `.pointer` of a constant" | duplicate | Keep it in values.md (Literals 233; Constants and keys 973 to 984). | Same statements. | high |
| tokens.md, Bytes: "a program that does it brings `std.bytes` into scope (LUS4018 otherwise)" | no gain | The checker reaches `std.bytes` itself, as a file that writes a string reaches `std.memory` (`blocks.rs`, `writes_cells`). | It refuses a program for a missing import of a module it never names. The precedent inside this compiler already does the opposite. | high |
| tokens.md, Bytes: the four moves `as_bytes`, `as_full_bytes`, `as_value`, `as_uninitialized`, with their lemmas | how, not what | Keep what: an access to a cell is an access to its bytes, with what each direction owes (`Valid`, `Kept`, `Aligned`, `Full`/`Filled` below part 1) and LUS3005 and LUS4019. The names of the moves go to bytes.lus. | The owed propositions are the language. Which function the checker writes is the library's. | medium |
| tokens.md, The moves of the checker (the table of declarations) | how, not what | Keep the principle: each move is a written call of a `tracked function` of the library, counted as any call. Each declaration's comment in its file says it is a move. | library.md: "What each definition of the library is ... is in its file". A table here drifts from the library: `alloca`, `cut`, `mend` and `as_cell` are named here, and `alloca` is not declared. | high |
| tokens.md, The moves of the checker: "A statement moves a token of an array once at one place: two requests ... that would need it moved twice ask cells in common" | unclear | State whether two read requests of overlapping cells, each with an open part, are one move: a split, then a cut of each half. | Reading one: they ask cells in common, so the second is refused. Reading two: open parts split first (What a request takes), and each half is cut once, so it is accepted. The first refuses `same_cells(a = x[0..2].pointer, b = x[1].pointer)`, which is sound under fractions. | low |
| tokens.md, The traits of operations: the code of `Order`, `DecidableOrder`, `DecidableEquality`, `Addition`, and the list of the rest | duplicate | Keep it in prelude.lus. tokens.md keeps what the checker reads: a relation field is `-> proposition Type`, and a trait with an operation that runs is `free type`. | library.md: the file says what each definition is. tests/std/prelude.lus already differs from the library's (no `Remainder`, no `PartialOrder`). | high |
| tokens.md, "The class of a field is computed at the instance (rule 2 ...): the `sum` of `Addition(Natural)` is erased and that of `Addition(u64)` runs" | duplicate | Keep it in theory.md (rule 2); here it is an example. | Same rule, linked. | high |
| tokens.md, "A law that an instance writes `_` is a hole, decided by Decided arithmetic" | duplicate | Keep it in syntax.md (Application, a `_`) and proofs.md (holes). | Any `_` of a proposition is a hole; a field of a constructor is no special place. | high |
| tokens.md, The table: a fixed table from each number to its instances; "A trait a program declares is never filled" | by name | The module of a type, or of the trait, declares the instance a binder of that trait takes at that type: an attribute on the instance, as Lean's `@[default_instance]` or a Rust `impl` under the orphan rule. The search is one lookup by the head of the type, and has no backtracking. The table becomes those declarations in prelude.lus, fixed_integers.lus, memory.lus and floats.lus. | The table names about 40 instances in the spec and in `library.rs`. It already misses `Rational`, though rationals.lus declares the instances and the compiler knows them. A program's own number type (a fixed-point, a modular integer) can never be filled, so `minimum(a, b)` there must name its instance on every call. One declaration per type and trait is coherent by construction (Rust's orphan rule). Keeping "no instance search" beyond that lookup is right. | medium |
| tokens.md, `orders` and `decidable_orders` (`list`, `pair`, `by_key`, `reversed`, ...) | duplicate | Keep it in their files. | Library description; library.md says it lives in the file. | high |
| tokens.md, "A comparison that reads through addresses takes tokens, so it is an action ... `InPlaceDecider(T, order)`" | duplicate | Keep it in theory.md rule 6 and the prelude. | A consequence of rule 6. | high |
| tokens.md, A trait with a type in it (`Allocator`, `malloc`, the code) | duplicate | Keep it in memory.lus. tokens.md keeps one rule: a binder `state: A.State(instance)` with `A` a key is a token or a value by the key the call fixes. | Most of the section describes one library definition. The one rule of the language in it is that sentence. | medium |
| tokens.md, A trait with a token for each value (`Stream`, `Open`) | duplicate | Keep it in stream.lus. | It is rule 6 (a call through a field of a key stands in a type), applied to one library file. | medium |
| concurrency.md, Invariants: the content of `Invariant` "is at the lowest level" (and theory.md:377, "put only where this section says: the content `P` of `Invariant`") | by name | Make the lowest level a mark on a sort that a declaration writes, such as `P: lowest tracked Type`. `Invariant` and the kept part of `Trade` write it, and theory.md states the mark with no name. | theory.md hard-codes a library former into the universe rules. The stratification is right: Iris avoids the same paradox (an invariant that holds an invariant of itself) with the later modality, and a level does the same with no step-index. Only where it is declared should change. | medium |
| concurrency.md, The kept part: `make` of `trade.lus` and `create` of `invariant.lus`, `Kept` left out "is then the tuple of the tokens of the scope ... that the body of the lambda uses" | by name | Make it one rule for any lambda passed where the callee takes the environment beside it: a binder `Kept: tracked Type = _` with `kept: Kept = _` that the lambda's type takes. Left out, `Kept` is the tuple of the tokens the body uses, in order of first use, and the lambda reads them through that binder. | It is closure conversion with an explicit environment: Rust infers a closure's captures and gives the closure an anonymous type that holds them (`FnOnce`). Two names now. The same need returns for `spawn` and any callback that runs once. With `Kept` given, the compiler still lets the body see the outer tokens (p/kept.lus:15), so the rule "captures no token" needs this binder to be stated anyway. | medium |
| concurrency.md, Facts of a thread: "a fact of a thread that an `external` adds must be too" (monotone) | unclear | Say who owes it. Either it is an assumption of the library, proved in `model/` (as for memory), or the checker checks something. | Nothing can check monotonicity of an external. If it is an assumption, it belongs with the other assumptions of `model/`, not as a rule the checker seems to enforce. | medium |
| concurrency.md, Orders: the table of the orders each instruction admits, and LUS4026 | by name | Write it in each instruction's type: `order: constant MemoryOrder, admitted: LoadOrder(order) = _`, a proposition of `atomic.lus` that computes on the key. A wrong order is then a failed hole at the call. | Rust checks this at run time: `AtomicU64::load(Ordering::Release)` panics. C++ leaves it undefined, and Clang only warns (`-Watomic-memory-ordering`). A proposition on a key is checked statically by computation, with no table in the spec, no list of instructions in the compiler, and no LUS4026. | high |
| library.md, The trace: where a result asks `Effects(append(did, done))` with `did` not written, `did` is found by taking `.Prepend` off ... with the lemmas `append_with_empty_left_is_itself`, ... | special case | Make it a rule for any token whose index is a monoid the library declares: an open front is found by frame inference over that monoid (unit and associativity lemmas named by the declaration). `Effects` and `List(Event)` with `append` are one instance. | The same need is in `ArrayList` (`with_last`) and is the subject of session #847 ("infer the invariant of a token that changes"). Smallfoot, VeriFast and Viper infer frames generally; naming `append` and seven lemmas fixes it to one library type. | medium |
| library.md, The trace: the list of lemmas, and "never reduces `append`" | how, not what | Keep "nothing is inferred across functions", and that the index found is equal to what the body did. The lemmas are the proof the checker writes. | No program sees which lemma proves the equation. | medium |
| library.md, In a loop: the checker states `Effects(append(did, entry))` | special case | It is the same frame inference over a declared monoid, applied to the invariant of a loop. | values.md `loop` says `Effects` is "the one token a loop does not carry by opening the parts that differ". The exception exists because of the name. | medium |
| library.md, In a loop: "each index of a token it made that is built over the index before ... is bound to an erased local with no name" | how, not what | Move it to compilation.md or architecture.md as a cost bound: an index does not grow with the statements. | "Every reader reads the local as the index it stands for": no program can tell. | high |
| library.md, The stack: "A call of `alloca` of `memory.lus`" | unclear | Declare `alloca` in library/memory.lus, or drop the section. | The rule is about a definition that does not exist: library/memory.lus names `alloca` only in comments (lines 40 and 45). | high |

## Count

| Kind | Rules |
|---|---|
| keep | 41 |
| duplicate | 19 |
| special case | 7 |
| by name | 8 |
| how, not what | 6 |
| no gain | 2 |
| unclear | 4 |
| total | 87 |

The total is 87, one more than the 86 rows of `map.md`, because the Bytes
row is split here: its import rule is `no gain` and its moves are `how,
not what`. The duplicates are 19 rules in 17 rows: the first Lambdas row
covers three rules of `map.md`.

Some rules are `keep`, with what each buys:

- The search never guesses and has LUS4020: unique answers, no backtracking.
- The address chooses with LUS9002 on a budget: a limit only refuses.
- Open parts take halves: two readers in one call.
- `Splits` before a split: no `Prophecy` copied.
- The atomic and sequential rules (LUS4024, LUS4029): what an open
  invariant allows.
- Masks never stored (LUS4025): a mask stays with its thread.
- `main`'s types (LUS6005) and LUS2041: there is one first thread. C++
  forbids using `main` too.
- What may be left at `main`'s `}`: no leak.
- The target as a `match`: one source for each machine.

## What is missing

- **`Rational` in the table.** rationals.lus declares the instances, and
  the compiler names them (`library.rs`, `AdditionOfRational` and the
  rest). The table of tokens.md does not list `Rational`. The by-name row
  of the table above would remove the question.
- **Whether a `tracked` binder held at `ghost` is a candidate.** The five
  facts are "not of ... a binder held at `ghost`", but Candidates says
  "the `tracked` values in scope" with no exception.
- **How "taken first" repeats.** Where the search runs says "the requests
  that exactly one candidate answers are taken first". It does not say
  whether that repeats until no request is left with one candidate. Unit
  propagation would repeat; one round is weaker. p/order.lus needs one
  round only.
- **Which order "in order" means.** For several open requests on one
  access, "a half of what is left each, in order" does not say whether
  the order is the callee's binders or the call's entries. It matters
  where the callee keeps one.

## Proposals, those that remove or merge the most first

1. Fold tokens.md's restatements into the chapters and files that own them: 19 duplicate paragraphs go.
2. A library-declared fractional former (Iris `Fractional`) replaces the former lists in tokens.md, proofs.md and memory.md.
3. Facts become a class of erased formers found by fixed arguments, ending the four names in tokens.md and syntax.md.
4. Default instances declared beside their type replace the table of instances and about 40 compiler names, and admit a program's own numbers.
5. One comparison for every fixed argument, conversion then decided equality, merges the address, number, content and part-split rules.
6. Frame inference over a library-declared monoid replaces the special trace rules for `Effects` and its loop invariant.
7. The allowed memory orders as propositions in the instruction types replace the table and LUS4026.
8. An explicit lambda environment binder replaces the by-name kept part of `make` and `create`, and states "captures no token".
9. A mark on a sort declares the lowest level, so `Invariant` leaves theory.md.
10. Narrow the private-constructor rule to "never built outside its module", and drop the `std.bytes` import requirement.
