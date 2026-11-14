# The rules of memory.md, judged

The units are the 116 rows of `map.md`. A row below is a rule that is not
**keep**. Some rows are one sentence of a `map.md` row, where the rest of
that row is kept. Programs that settle a point are under `r/`, beside the
probes of `p/`.

## Rules that are not keep

| Rule | Kind | What to do instead | Argument | Sure |
|---|---|---|---|---|
| Addresses: "A `type` with erased value parameters is written there without them, `Pointer(ArrayList(T = u64))`" | duplicate | Keep syntax.md, Some value of a type ("a bare former where a type is expected leaves out every value parameter it can"; "A `Pointer` over a some-type points to the value only"). Here, link to it. | memory.md restates one case of the general rule. The general rule is what the compiler is missing (map.md row 2). | high |
| Addresses: "an address inside an allocation is made only by `.pointer`, field and index steps and `slice`" | unclear | Write "no `+`: an address is made by the forms listed below", and keep the one list. | The next paragraph lists more ways to make a `Pointer`: "`retype` …; a cast …; a view …; `from_exposed` …; `with_address` owes it", and `outer`. "Only" contradicts that list. | high |
| Addresses: "two addresses of two allocations are never equal" | unclear | Write "two cells with a size, of two allocations, are at two addresses", as tokens.md, the table of facts, already states (`apart`: "ranges that are not empty"). | library/memory.lus:1748 says "A cell of no size is at any address", and `apart` asks `sized`. Rust says the same of zero-sized types: two of them may share an address. LLVM may give a 0-byte `alloca` any address. As written, the rule claims a fact the library refuses. | high |
| Addresses: "So `Option(Pointer(T))` is one word, `.None` the zero" | duplicate | Keep compilation.md:75 (niche shape), and link to it here. | The same sentence stands in both places. The niche rule that gives it is in compilation.md. | high |
| A cell and its content: "the printer shows `v` for `.Initialized(v)`" | how, not what | Move it to errors.md, Terms, which says how an error writes a term. | No program is accepted or refused by it. | high |
| Access: "A call never names an access: the checker finds it by its address" | unclear | Write "a call need not name an access". | syntax.md, Written and implicit: "An implicit binder is left out, or given by name". tests/memory/reads.lus names it, `read(at = at, access = held)`, and its header says "which a call may name". "Never" reads as a ban. | high |
| Access: the table of uses (read `free`, read `linear`, write, end of the cell), and "A cell ends at the `}` of its local or at a `deallocate`" | duplicate | Keep the signatures of `read`, `move_out`, `write` just below, and the end of a cell in A local with an address. Drop the table, or keep it marked as a summary of those. | Each row restates the type of a declared function. The end of a cell is stated again in A local with an address. Two statements drift. | medium |
| Access: "a write over a content of class `free` forgets it first"; At an index: "A write at an index over a content of class `free` forgets the cell first" | special case | State Forgetting once: "where a cell is asked empty, by its access at `.Uninitialized` or by an equation `content_at(cells, i) == .Uninitialized`, a `free` content is forgotten first". Drop both sentences. | Both are instances of Forgetting. As written, Forgetting covers only "where `.Uninitialized` is asked" of an access, not the `empty` equation of `write_at`. That is why `write_at` over a full `free` cell is refused (map.md; p/write_at_forget.lus:4), and tests/memory/cells.lus:91 marks the refusal as expected. | high |
| Forgetting: the whole paragraph, and tokens.md, By field: "Asked `.Uninitialized`, it is cut, its fields of class `free` forgotten, and mended to `.Uninitialized`" | duplicate | Keep the content rule (what is forgotten, cell by cell) in memory.md. Keep when the search does it in tokens.md, which links here. | Two statements of one rule. tokens.md's is narrower: by field only, with no array. | medium |
| Paths: "so is an index step [LUS2038], which reaches its element through the address of the array" | no gain | `e[i]` with `e` no place: the value is bound to a local with an address for the statement, as `a = e; a[i]` is now. `.pointer` of a value that is no place stays LUS2038. | `make()[0]` is sound: the element of a value in hand is `content_at` of its cells. The refusal buys nothing the two-line form doesn't already accept (r/index_value.lus:4-7 is accepted, :3 is not). Rust accepts `[1, 2, 3][i]` and `make()[i]` through a temporary. `.pointer` differs: the address of a cell that dies at once is useless, and Rust needs lifetime extension rules for `&make()`. | medium |
| Paths: "`x[i]` and `x[i].pointer` owe `NaturalLess(natural(i), n)`" | duplicate | Keep "`x[i].pointer` is `index(at = x.pointer, i).cell`" and "`x[i]` is `read_at`" (At an index). The bound follows from their `inside`. | Derived from the signatures. A second statement drifts if `inside` changes. | medium |
| A local with an address: "or whose type holds an `Array` that is not behind a `Pointer` nor in a `ghost` or `tracked` field" | how, not what | A local is a cell where `.pointer` or an index is taken in its scope. Where a local array lives is the backend's choice. | Once the rebind row below is settled for syntax.md, no program can tell a value from a cell, except by the error code at a scope end (LUS4006 or LUS4001). Rust and C give a local array no special meaning: it is a value the compiler puts on the stack. The rule also forces the cell path where no index is taken, and that path has the kernel defect of p/locals.lus:30. | medium |
| A local with an address: the frame mark, "a value that holds one stands only where its cell ends or where what made the cell is opened (LUS4031)" | how, not what | State the rule as "the cell of a local ends once on every path, at the end of its scope". Move the mark and LUS4031 to compilation.md or architecture.md, as how the checker proves it. | `Frame`, `cell` and `end_cell` are not public, and the mark has no name. I found no program that can reach a mark, and no test marks LUS4031. A program that reaches one would settle it otherwise. | medium |
| A local with an address: "In an erased position `x` is the content of its access (rule 1 of Rules)" | duplicate | Keep theory.md:179, and link to it. | Same rule, same words. | high |
| A local with an address: "A loop whose body writes it carries its cell from turn to turn …" | duplicate | Keep values.md:568 (`loop`, A local with an address), and link to it. | values.md states it in full, with the carried type. | high |
| Any other local: "`mutable x = e;` rebinds it, and `x` takes the type of the new value, whatever it is" | unclear | Keep syntax.md, Writes: "to a value of the type of the local it hides (LUS2001 otherwise)". Drop memory.md's clause. | The two contradict, and the compiler follows syntax.md (p/rebind.lus:6). A type that changes at a write must meet at every join: a `match` whose branches write, and a loop's written variables, which values.md gives one carried type. Lean (`x := e` in `do`), Rust assignment, Dafny and F* all keep the type; a new type is a new binding (`x = e;` here, which hides the old one). The use that "whatever" serves, an index that changes, is met by a local declared at a some-type: r/rebind_some.lus is accepted. | high |
| Records: "On a some-type a path goes through to the value, and names a parameter left out by its name" | duplicate | Keep syntax.md:451 and Parameters left out (syntax.md:607). | Stated in both. | high |
| Records: "Where a branch makes the type of `v` a record (a `match` on the scrutinee), its paths are counted in that branch" | unclear | Say which `match`. If it is a `match` on `v` itself, say that in the branch `.C` a path names a field of `.C` (syntax.md, Refinement: "the scrutinee is its constructor in the whole context"), and drop "a value of several constructors is taken apart by a binding or a `match`". If it is a `match` that refines `v`'s type, say so. | Reading 1: `match v { .Full(_, _) { v.one } }`, which the compiler refuses (p/records.lus:43 LUS2011), and the paragraph above forbids it. Reading 2: a `match` on `k` with `v: Shape(k)`, which the compiler cannot test, since `k` turns erased (p/records_branch.lus:6 LUS4003). | medium |
| Records: "Eta holds for one constructor and no index" | duplicate | Keep theory.md:452, **Eta** ("no index other than a quotient"), and link to it. | The two differ on quotients. theory.md's is the full rule. | high |
| Records: "A lambda that mentions `v.count` in a type captures that field, not `v`" | duplicate | Keep syntax.md:762, What no lambda captures. | Same rule. | high |
| Records: "A path is not a pattern: a result for a path is bound first, then written" | duplicate | Keep syntax.md:104 and the table at syntax.md:130. | Same rule. tests/syntax/messages/a_path_as_a_pattern.lus tests syntax.md's statement. | high |
| A record in a cell: "The checker does both where a field or the whole is asked"; At an index: "the checker states them where it cuts" | duplicate | Keep tokens.md, Cutting and mending (by field, by range and by cell), for when the search cuts and which laws it states. Here, keep only what a piece and its content are. | tokens.md:197-207 says the same, down to "states the laws of addresses". | high |
| The cut: "below it, only one of the tokens that have a part (`Access`, `Allocation`, `Device`, `Stake`, `Seen`) or an allocator's `A.Owned` … at its part scaled by `part_product`"; "Splits says which types split" | by name | One property: a `tracked` field comes out below part 1 where its type `Splits` (proofs.md) and its former has a `part: Part` binder, which the cut scales. Drop the list here and in tokens.md, By part. | Three lists name these tokens, and they disagree: proofs.md, `Splits`, has `Shell` and no `Access` line of its own; tokens.md, By part, has no `Shell` and no `A.Owned`; this one has `Device` and no `Shell`. A new token with a part (a user's allocator, a library's lease) is refused until each list names it. `Splits` is already the judgment, and the part is a binder the former declares. | medium |
| The mend: "if its **type is all there is of it**: `Access`, `Allocation`, `Shell`, `Stake`, `Open` of `system.lus`, or a tuple of these, but not a type a later instance fills in, as `A.Owned`" | by name | A property the former declares: a token type with at most one value, any two tokens of it equal (a `tracked` proposition). "Any other token holds what it is." | What the list means is that the token carries nothing beyond its type. Iris treats a resource assertion `own γ a` as a proposition: two proofs of it are interchangeable. Verus treats `PointsTo` the same way. A library token declared so would be accepted with no change here. The exception for `A.Owned` is that property failing for an instance not known yet. What would settle it is checking that each named token has one value. | medium |
| The cut: "What a cut gives is bound before it is taken apart ([Blocks])" | how, not what | Drop it, or move it to architecture.md. | It orders the checker's statements. No program sees it. | high |
| The mend: "The search offers the named token first" | how, not what | Keep it as the rule for which token a mend takes when two answer: "the mend takes the token the shell names where it is in scope". | It is a search order, but observable: with two tokens of one type in scope, it decides which stays. Written as an order, it reads as an implementation detail. | low |
| The mend: "When it is the constructor written out with an unknown … the mend waits for the statement that asks it … a mend at the end of a scope does not wait" | how, not what | Write it as what is found: "the erased fields a mend leaves open are found from what the statement asks of the record". Leave the waiting to architecture.md. | It describes the elaborator's scheduling (`walk.rs`, `Step`). It is observable only through which erased fields are found, and that is the rule to state. | medium |
| An index: "Where the fields are those of the shell's content, the checker proves it by cases, a `match` of one case on that value"; the quoted failure message | how, not what | Drop the "by cases". Move the message to the code's text (`luminus codes`). | It is how the proof is written. Messages are reworded freely (tests/CLAUDE.md: "No test reads the text of a message"). | high |
| Messages quoted in rules: LUS2038 "keep the value in a variable first", LUS4019 "the content holds a `Prophecy`", the mend's "gave out another `Answer`", the variant's LUS2011, the LUS4018 with `#[tagged(u8)]` | how, not what | Keep the code and the case it names. Keep the text with the code (`luminus codes`, the diagnostics). Where the text is a fix, as `#[tagged(u8)]`, say "LUS4018, whose fix adds `#[tagged(u8)]`". | The wording is no rule. Only a fix is behavior, since the runner applies it (tests/CLAUDE.md). | medium |
| A variant in a cell: "Where no token at `p` states a constructor, `p.f` is at the constructor of the innermost branch around it of a `match` on a value of the cell's type" | unclear | "of a `match` on `p`", or on the value the access at `p` states. | As written, any value of the type picks the constructor: `match other { .Taken { p.guest.pointer } }` names `.Taken`'s field of an unrelated cell. That is a guess about intent. Rust lets no field of an enum be named outside a `match` on that value. | medium |
| A variant in a cell: "The tag is read by a `match` on the address" | duplicate | Keep syntax.md:950-966, the `match` on an address. Here keep only when a shell reads the tag (tag shape, LUS4018). | syntax.md states the `match` in full, and links back here for the shell. | high |
| Arrays: "As a local, a field or a tuple entry, `n` is a closed term (LUS6002)" | unclear, no gain | Keep compilation.md:82-90: a layout "once the `Type` arguments and the keys are known", so a key count is accepted. Drop "closed term" here, and link to it. | compilation.md accepts `n: constant Natural`; memory.md refuses it, and so does the compiler (r/array_key.lus:3 LUS2001, not LUS6002). A key is known when the program is built, as Rust's const generics `[T; N]` and C++'s template arrays are. Refusing it refuses a sound program someone would write. | high |
| Arrays: "Two array types are equal when Decided arithmetic decides their lengths equal" | duplicate | Keep proofs.md, Equal types, which names `Array`, and link to it. | Same rule. | high |
| Arrays: the definition of a value **in hand**, a list of forms (a name held in the program, a call that is no term, a call of a callee that runs, a tuple …, a key, a local of a hole) | special case | The general rule: a term in a runtime position is in hand, or a name bound to one; a name held at `ghost`, `absurd` and a call of a `ghost` function are not. | The list leaves out forms that run, as a `match` that gives a value: `x = match b { … }; ` is no listed form. A program that names such an `x` in a type can't show it filled. Whatever runs computed every cell of its value. What would settle it: whether `cast` must stay out (it changes no bytes), and whether theory.md's runtime fragment can be named as the rule. | low |
| The length of a content: "read off the form of the list by the prelude's lemmas: `.Nil`, `.Prepend`, `[e; k]`, `append`, `take`, `drop`, `update`, `contents`, and a term of type `Array(T, m)`" | duplicate, by name | One list, in proofs.md, Contents. Better, a mark the library puts on its stepping lemmas, which the checker reads (Lean's `@[simp]`, Isabelle's simp sets). Then the chapter names no function. | proofs.md:336-341 lists the same steps and differs: it has `set_nth` and no `.Nil` or `.Prepend`. A list function a library adds has no length step until a chapter names it. "The checker pairs it with a proof … which the kernel checks" is how, not what. | medium |
| At an index: the mend table, "and the cell `m` after `i` changed to `d`: `update(update(cells, i, c), natural_sum(.Successor(i), m), d)`" | special case | One rule: the pieces changed are applied in order of address, each by its row (a cell by `update`, a range by `append(take, r, drop)`). This covers any number of cells and ranges. | The two-cell row is the one-cell row applied twice, at index `i + 1 + m`. A mend of three cells, or of a cell and a range, has no row. | medium |
| Layout: "A constructor is not built where a field is of a `type` of no constructor …" and the cases of several constructors | duplicate | Keep compilation.md:38-41 for which constructor is built and which shape applies. Here keep only when `layout` computes over variables (the three answers, what waits, where it is stuck). | Both chapters state which constructor is built, in different words. | medium |
| Size and alignment: "The backend lays out types by its own code, and refuses to build where it differs from a `layout` that computes: that is LUS9003" | how, not what | Move it to compilation.md or architecture.md. | It is a check of the compiler against itself. A 9 code "says nothing about the program" (errors.md). | high |
| Floats and Arithmetic: the tables of externals (`to_bits` … `to_precision`, `float_sum` … `fused_multiply_add`), and `sign_place` … `round` | duplicate | Keep them in `library/floats.lus`, where each is declared with its type. Here keep what the checker knows: a literal is `from_bits` of its bits, a value form; the precision is a key; tests, comparisons and operations compute on literals; a `.Nan` outcome is LUS2029 in a `constant`. | Each row restates a signature of floats.lus. "Each thing lives next to the code it is about" (CLAUDE.md). | medium |
| Vectors: the table of operations | duplicate | Keep it in `library/simd.lus`. Here keep the former, the literal, the keys and what the backend's table holds. | Same as floats. | medium |
| Vectors: "`[e; n]` builds none" | no gain | `[e; count(lanes)]` where a vector is expected is `splat(e)`. | It is the same value as `[e, e, e, e]`, which builds one. Rust's `Simd::from_array([x; 4])` takes it. A program that writes `[0; 4]` for a zero vector is sound and natural. | low |
| Vectors: "A vector never crosses to C" | unclear | Keep compilation.md:213: a vector of 8 or 16 bytes crosses as the target's C vector, and any other size is LUS6015. | The two contradict. compilation.md names the C types per target. Rust warns on SIMD types in `extern "C"` without the target feature, since the ABI depends on it; compilation.md fixes the target. | high |
| Parts: "Where a `Part` is expected a number is that part, and `3/4` is the exact quotient"; "`part_sum` … `PartLess` … decided by Decided arithmetic" | duplicate | Keep values.md:219, :461 and syntax.md:114 for the literals, and proofs.md:128 for what is decided. Here keep the type, its spelling and the unexported constructors. | The lists differ: memory.md says `part_quotient` is decided; proofs.md interprets `part_sum`, `part_half` and `part_product` only. | high |
| Rationals: the functions and "Decided arithmetic decides what is linear over rationals" | duplicate | Keep `library/rationals.lus` for the functions and proofs.md:128 for the arithmetic. | Same as parts. | high |

## Counts

Over the 116 rules of `map.md`:

| Kind | Rows above | Rules of map.md it covers |
|---|---|---|
| keep | | 65 |
| duplicate | 20 | 24 |
| special case | 3 | 5 |
| no gain | 2 | 2 |
| how, not what | 9 | 7 (two are sentences of kept rows) |
| by name | 2 | 2 |
| unclear | 8 (one also no gain) | 8 |

## Proposals, the ones that remove or merge the most first

1. **Library descriptions go to the library.** Move these to the files
   that declare them, with their types: the tables of floats, float
   arithmetic, vector operations, the functions of parts and rationals,
   and the Access table. memory.md keeps what the checker knows of each.
   That is about 150 lines, and it ends three lists that disagree with
   proofs.md.
2. **One place for cutting and forgetting.** tokens.md says when the
   search cuts, mends and forgets. memory.md says what a piece is and
   what its content is. Write Forgetting once, over "a cell asked empty",
   by its access or by `content_at(…) == .Uninitialized`. That merges
   five statements and fixes `write_at` over a full `free` cell.
3. **Properties in place of token lists.** A `tracked` field comes out
   below part 1 where its type `Splits` and its former has a `part`
   binder. A token "holds what the shell has" where its type is a
   `tracked` proposition. That removes four named lists across three
   chapters, and accepts a user's own token with a part.
4. **Links in place of restated rules.** Replace the copies of rules
   other chapters own with links: eta, lambda captures, a path is not a
   pattern, the loop's cell, the some-type path, the erased local,
   `Option(Pointer)`, equal array types, part literals, the `match` on
   an address, the constructors a layout builds. That is eleven rules.
5. **Settle the contradictions.** For each, take the chapter named:
   - rebinding: syntax.md, the same type, with some-types;
   - the count of an array: compilation.md, keys allowed;
   - vectors to C: compilation.md;
   - two allocations: only cells with a size, as tokens.md says;
   - write "need not name an access";
   - list every way to make a `Pointer`;
   - name `p` as the `match` that picks a variant's field;
   - say which `match` makes a value a record.
6. **The lengths of contents.** One list, in proofs.md, Contents. Better,
   lemmas the library marks for stepping, as Lean's `@[simp]`, so no
   chapter names a list function.
7. **How out of the language.** Move the frame mark and LUS4031, the
   cell for "a type that holds an `Array`", the waiting of a mend, the
   proof by cases and the backend's LUS9003 to compilation.md or
   architecture.md, and keep message texts with their codes.
8. **Widen two rules.** An index on a value that no place holds binds a
   cell for the statement, which is sound and is what Rust does. And
   `[e; n]` at a vector type is `splat(e)`.

## Missing

- **Cells of no size.** The library says a cell of no size is at any
  address, and `bounded`, `apart` and `expose` ask `sized`. The chapter
  never says so, and its "never equal" contradicts it.
- **The meaning of an address after its cell ends.** "An address may
  leave" says nothing of what a later access at that number is. The
  library answers in `from_exposed` ("the number of a cell that was freed
  may be the number of a cell allocated since"), but no rule of the
  chapter does.
