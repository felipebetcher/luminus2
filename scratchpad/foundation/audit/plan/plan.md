# The work left on the compiler, cut into units

This plan cuts what is left into 65 units, in the order they are built.
When the last is done, the compiler builds every rule of `language/` and
fast checking stands as `scratchpad/foundation/cache.md` asks. Every one
of the 299 rows of the seven maps is closed by exactly one unit. Where a
row is cut in two, each half is named with the unit that closes it.

**Numbers are names.** Sessions use the numbers of the units, so a
unit keeps its number when the order changes. The order is the order of
the sections: unit 22 comes third, unit 6b follows unit 6, unit 9b follows unit 10, unit 16b follows
unit 16,
and unit 17b follows unit 17.

**How rows are cited.** `a3.17` is the 17th row of the table of
`a3/map2.md`, counted from the top. A program is cited by its path under
`scratchpad/foundation/audit/`, for example `a3/p2/loop_telescope.lus`. A finding of a
review is cited as `s2 f3`, and a decision as `1.10`. "phases 24d" is the
owed list of that phase in `scratchpad/foundation/audit/owed.md`.

**How the cut was made.**
- Every program runs with `--root std=tests/std`, as the runner does. A
  unit that needs a declaration of `library/` writes it in `library/` and
  copies it into `tests/std`. A program the map runs with the library
  root runs with `tests/std` once the unit has done this. Unit 51 makes
  `library/` the root.
- **Defects first.** Wrong programs accepted and crashes come first.
  Three wrong acceptances need a mechanism: a `Mask` stored (LUS4025), a
  read under an atomic `Opened` (LUS4024), a captured fact of a thread
  (LUS4028). Their mechanisms are units 19 to 21, placed right after the
  roles they need. Each check could be written alone by the name of the
  former, ahead of its mechanism. That would be a second copy of the rule
  that the mechanism then deletes.
- **"Not built yet" is a code, not a defect.** Unit 2 gives every "does
  not read this yet" its own code, LUS9004 (1.17). The LUS9003 that
  remain are then faults of the compiler alone. Each fault is fixed in
  the stage of defects except two, both terms the checker writes for
  `Full` or `Filled` that the kernel refuses:
  `a6/p2/defect_full_term.lus` and #965's `filled_slice_kernel.lus`.
  They refuse valid programs and accept nothing wrong. They live in the
  table of `contents.rs` that unit 31 replaces, and unit 32 fixes them
  over the rules that replace it.
- **Structures before the mechanisms that would pay for them.** Some
  structures make every later mechanism cheaper: the walk of a type,
  elaboration split by lifetime, the place, the roles, the driver of
  deciders, the printer. Each comes before the first unit that would
  otherwise add a case to the old structure.
- **Sizes.** Three phases were built by one session each. Phase 24
  changed 3,476 lines in `compiler/crates`, 24b 3,346 and 24c 2,246. The
  scale below follows them:
  - **S**: up to 2,000 lines, about 2 hours;
  - **M**: 2,000 to 3,000 lines, about 2.5 hours;
  - **L**: 3,000 to 4,000 lines, about 3 hours;
  - **L+**: at the edge of one session, about 3.5 hours.

  A review that measured its change gives the lines. Otherwise the
  estimate rests on the count of rows and the nearest phase.

---

## 1. The units, in order

### Stage 1: defects, and the structures their fixes need

#### 1. Attributes and the grammar (done)

- **Done**, on `main`. What it left is placed in units 2, 17, 19, 25,
  29 and 42.
- **Subject.** What the parser reads, and one table of attributes: each
  attribute's arguments and where it may stand.
- **Compiler.**
  - `luminus_syntax`:
    - an attribute argument by name;
    - `0x` literals with `_`;
    - `.break` after what is not a loop's name is LUS2011;
    - the "expected" list of a syntax error is never empty.
  - `attributes.rs` becomes one table: name, places, argument shape.
    LUS1015 for a wrong place or a wrong argument.
  - The run reads every file a syntax error leaves reachable.
- **Rows.**
  - a1.1: `a1/p2/attribute_polarity.lus` parses; its meaning is unit 3's.
  - a1.2: `a1/p2/break_not_loop.lus`.
  - a1.5: a test of `luminus_syntax`.
  - a1.6, a3.2: `a1/p2/hex_literal.lus`.
  - a1.10: `a1/p2/attribute_arguments.lus`.
  - a1.11: `a1/p2/attribute_misplaced.lus`.
  - a1.12, its argument half (`budget(0)` and `budget` are LUS1015):
    `a1/p2/attribute_arguments.lus`.
  - a7.36: `a7/m2/syntax_reached/`.
  - Defects a1 4, 5 and 7.
- **Library and model.** None.
- **Needs.** Nothing.
- **Size.** S, about 1,500 lines. Nine rows of the parser and one table
  that `attributes.rs` already half holds (it reads `tagged`).

#### 2. Limits and the codes of what is not built (done)

- **Done**, on `main`. What it left is placed in units 6b and 54.
- **Subject.** 1.17 and `s2 f6`. Every budget is a setting of the run,
  and passing one is LUS9002. A form not built is LUS9004. LUS9003 is a
  fault alone.
- **Compiler.**
  - LUS9004 in `luminus_diagnostics`.
  - Every `not_read` site (`expression.rs:89`, `meetings.rs:1071` and
    the rest) raises LUS9004 with its section.
  - The budget of facts raises LUS9002.
  - Options of the command for every budget, including the pivots of
    decided arithmetic and the merges of the closure.
  - `#[budget(n)]` multiplies the budgets of its definition, read by the
    checker and the kernel.
  - The test of meetings keeps counting LUS9003 as a fault.
  - The cost a7 measured: at `c = 16`, the bound of steps takes 34 s;
    at `c = 22`, 4 s. The time to reach the bound does not follow the
    work asked. Find the cause.
- **Rows.**
  - a1.12, its effect half: a definition that passes a budget of the run
    and checks under `#[budget(n)]`.
  - a7.38: a test of the command.
  - a7.39: `a7/m2/budget.lus`. It now passes at `c = 16` with no
    `#[budget(1000)]`, so it no longer shows the attribute doing anything:
    a1.12 does.
  - a7.40: `#[unfold_closed]`, marked LUS9004, since `variadic.lus` is
    built. Unit 29 turns the mark.
  - The "not read yet" LUS9003s of a3, a4 and a6 become LUS9004. This
    closes no row: each row stays with its mechanism.
- **From unit 1.**
  - The effect of `budget(n)` reads `n` with
    `luminus_syntax::number_value`.
  - `role`, `instance`, `unfold_closed`, `property`, `reaches` and `log`
    stop with LUS9003 in `attributes::read` after their check. They are
    "not built yet", so they become LUS9004 here, until the unit that
    gives each its meaning replaces it.
- **From the plan of unit 2.** a7.39 runs `budget.lus` at `c = 16`. It
  finishes only once the comparison of two `Equal` types is fixed:
  `compare_equalities` in `convert.rs` compares both sides in full at
  every constructor and scans `rows_in_work` again. Unit 2 builds the
  fix. If the cause proves deeper, the row moves to unit 52.
- **Library and model.** None.
- **Needs.** Unit 1.
- **Size.** S, about 1,200 lines: one code at some thirty sites, options
  in `arguments.rs`, and the factor where budgets are read.

#### 22. The printer and the messages (done)

- **Subject.** `errors.md`:
  - one printer of a core term, written to resolve where the error
    stands, with its module;
  - `luminus dump core`;
  - each error shows what its section says, as `data` a test can read.
- **Compiler.**
  - A printer in `luminus_diagnostics` or the elaborator.
  - The messages of LUS2001, LUS2015, LUS2021, LUS2024, LUS2029,
    LUS3002, LUS3006, LUS3007, LUS3008 and LUS4019, and of the failed
    hole by what asked for it.
  - The runner gains a mark that reads a field of `data`. Without it,
    no row of a message can stand in `tests/` (section 2).
  - From phases 33:
    - the class a declaration owes, blamed on its own member;
    - LUS2025 against LUS2024;
    - LUS2053 asked of a default on a constructor's field.
- **Rows.**
  - a7.32: `a7/p/report/main.lus`, `a7/p/big_number.lus`.
  - a7.33: `a7/p/holes.lus`.
  - a7.34.
  - a7.35: the command.
  - a1.31: `a1/p/c/hole_runtime_msg.lus`.
  - a1.32: `a1/p/c/mismatch_msg.lus`.
  - a1.33: `a1/p/c/ctor_match_former.lus`, `a1/p/i/nameless_message.lus`.
  - a3.45: `a3/p/const_computing.lus`.
  - a5.11: `a5/p/part_went.lus`.
  - a6.8: `a6/p/outcome*.lus`.
  - a6.19.
  - a6.34, a6.36 and a6.38: each a program refused by its code, with
    its `data` marked.
- **From unit 7.** A plain `type { First, Second }` is of class `ghost` and has no
  bytes, and no message says so. Unit 7's session lost time to it. A
  message that refuses such a value where bytes are asked names its class
  and why.
- **From units 12 and 4.**
  - LUS5002 for a misplaced `break` where nothing runs still says "in code
    that runs".
  - One fault kind, `MatchWithNothingToLookAt`, now covers both cases of
    LUS4003 (unit 4). Its message keeps this unit's `type_` field, and the
    "ghost" sentence only where the value is not in the program, as the two
    units agreed.
- **Library and model.** None.
- **Needs.** Nothing.
- **Why it comes third.** Every later unit pays for it. In #965's first
  run of the library, 37 of 138 diagnostics were LUS2001 or LUS2002 with an
  empty message, and every LUS4018 said only "none of its type is here".
  Each cause took a series of probes, eight for one step of a
  transitivity chain (logical 2147), and four sessions named it what
  slowed them most. LUS4018 names the request and the candidates it
  read. `errors.md` keeps one error per top-level definition; that is a
  rule, not a defect.
- **Size.** L, about 3,000 lines.

#### 3. The walk of a type, and polarity (done)

- **Subject.** 1.2 as a structure (`s1 f1`): one decomposition of a type
  and one driver. Positivity becomes a property of the walk, and a
  declared former's argument follows its `#[polarity]`, mixed by
  default.
- **Compiler.**
  - A new module: the parts of a type at its weak head, and a driver
    that holds the memo, the stack and the fixed point. The fixed point
    is least for the class and greatest for the judgments.
  - These leave their own walks for it:
    - the class (`class.rs`);
    - `holds_code` (`action.rs`);
    - `Objective`, `Splits`, `Capturable` and depth (`judgment.rs`);
    - one value, whose two walks disagree (`convert.rs:1600` and
      `typing.rs:2359`);
    - `holds_frame` (`known.rs`);
    - the walk of `layout.rs`;
    - positivity (`positive.rs`).
  - `needs_tag` (`matching.rs`) stays apart, with a memo of its own. It
    compares one former's constructors in pairs, and its answer holds for
    the whole check, while the walk's memo is cut at each refinement.
  - The flags `class_*` and `codes_inside` of `Check` go. The memos
    `classes` and `codes` become one memo.
  - The leaf of a declared former, taken from unit 19: a former of class
    `free` or `linear` gives data, and `Objective` and `Splits` are read
    through its `strict` arguments.
  - The class of a field marked `tracked` over a `ghost type` (a7.9) is
    read on the walk.
- **Rows.**
  - a7.6.
  - a7.7: `a7/m2/polarity.lus`, `a7/m2/positivity_declared.lus`.
  - a1.17: `a1/p2/attribute_polarity.lus`.
  - a1.37: `a1/p2/positivity_undeclared.lus`.
  - a1.36: `a1/p2/tracked_ghost_list.lus`.
  - a7.9: `a7/m2/tracked_ghost_field.lus`.
  - Defects: a1 1 and a7 1, the soundness hole `Bad = ghost type {
    Make(n: Neg(Self)) }`; a7 3, the token lost.
- **From the library (#965).** `library/programs/tracked_list_fields.lus` (linked_list 238,
  253, 372), a second program of a1.36.
- **Library and model.** `#[polarity]` on the formers that need it, in
  `library/` and `tests/std`: `Pointer`, `Box`, `Array`, the sides of
  `Trade`, `Give`, and the left side of a wand. No `external` is added.
  The polarities of `Pointer`, `Array` and `Trade` are owed as lemmas of
  `model/` (section 3).
- **Needs.** Unit 1, for arguments by name.
- **Size.** L, about 3,500 lines. `s1 f1` measures it: about 600 new
  lines and 1,500 fewer where the walks were. Polarity and the programs
  come on top.
- **Risk.** Seven walks with three cycle rules become one. Tests of
  nested types (`Nest(T)`) may change answer.

#### 4. Rule 5: what can be built (done)

- **Subject.** 1.12 on the walk. A constructor with a field of a type
  that cannot be built is never built. A path holding such a value has
  ended. A type with one buildable constructor has that one value, for
  erased values too. A runtime `match` on a value with no tag is allowed
  only where at most one constructor fits.
- **Compiler.**
  - The property "can be built" on the walk of unit 3.
  - `rows.rs` and `matching.rs` (LUS4003) read it.
  - The end of a path in `paths.rs`.
  - The layout lays out only buildable constructors, at any depth.
  - The search opens and builds a `tracked` value whose indices leave
    one constructor.
- **Rows.**
  - a7.3: `a7/m2/rule5_one_buildable.lus`.
  - a7.4: `a7/m2/rule5_path_ended.lus`.
  - a7.5, a defect: `a7/m2/rule5_tagless.lus`.
  - a7.19: `a7/m2/never_built_nested.lus`.
  - a2.10: `a2/p2/match_ended.lus`.
  - a5.1: `a5/m2/candidates_indexed.lus`.
  - a5.3: `a5/m2/build_indexed.lus`.
- **First step, from unit 3's model.** `Self` under a `positive` argument
  of a declared former is refused (LUS5004; `language/syntax.md`,
  Positivity, `41b20c1`). The kernel accepts it today, so this unit
  brings the walk's positivity level with the text before anything else.
  #964 found the lemma owed for `Trade`'s `Get` false as stated, and
  proved what holds.
- **Library and model.** `exit` and `Exited` of `effects.lus` copied into
  `tests/std`.
- **Needs.** Unit 3.
- **Size.** M, about 2,500 lines: seven rows over a property the walk
  makes cheap.

#### 5. Marks and the lowest sort (done)

- **Subject.** What a mark changes, and where:
  - a mark that changes nothing changes no class;
  - tuple and function types compare their marks;
  - the `free` result of a tracked function is held at `ghost`;
  - `lowest tracked Type` holds no type at any depth (1.16).
- **Compiler.**
  - The marks of `TypeClass` and LUS2018 in the kernel.
  - The comparison of tuple and function types in `convert.rs`.
  - `lowest` in the parser and the levels.
  - "Holds a type" as a property of the walk (LUS2006).
- **Rows.**
  - a2.29, a defect: `a2/p2/tuple_marks.lus`.
  - a7.1: `a7/m2/marks_no_change.lus`.
  - a7.2: `a7/m2/tracked_result.lus`.
  - a7.10: `a7/m2/lowest_sort.lus`.
  - a5.27, a defect: `a5/m2/invariant_level.lus`.
- **From the library (#965).** One more row, beside a7.2: a tracked function holds
  its own binders as the fields of a value held `tracked` (a `free` one at
  `ghost`, a `linear` one `tracked`). Today one passed to a tracked callee,
  to `self` or into its result is LUS4001 (memory 1483, 1499; mutex 398):
  `library/programs/tracked_argument.lus`, `library/programs/tracked_binder_linear.lus`.
- **Library and model.** `lowest` on `Invariant`'s `P` and on the kept
  part of `Trade`, in `library/` and `tests/std`.
- **Needs.** Unit 3.
- **Size.** M, about 2,000 lines.

#### 6. Names and definitions (done)

- **Subject.** What a name refers to, and what a definition may be:
  - labels;
  - `self` and `Self` where they are unknown;
  - a forward declaration completed with its type;
  - a `type` nothing binds, which is a former over what it mentions,
    one per shape;
  - the root clash (LUS1013);
  - a write to a name nothing binds (LUS1004);
  - `external stop: Empty` accepted;
  - `main` (LUS6005, LUS2041).
- **Compiler.**
  - `names.rs`, `resolve.rs` and `definition.rs`.
  - A `type` nothing binds is elaborated as a former over the names of
    its scope, and two written alike are equal by shape.
  - `main` is checked in `luminus_cli` and the elaborator.
- **Rows.**
  - a1.7, a1.34: `a1/p2/type_label.lus`.
  - a1.8, a defect: `a1/p2/self_in_default.lus`.
  - a1.9: `a1/p2/forward_typed.lus`.
  - a1.22: `a1/p2/declared_empty_value.lus`.
  - a1.35, a defect: `a1/p2/unbound_type_shape.lus`,
    `a1/p2/unbound_type_label.lus`.
  - a2.14: `a2/p2/block_write_unbound.lus`.
  - a2.25, a defect: `a2/p2/modules_root_clash`.
  - a2.27, a defect: `a2/p2/modules_self_outside.lus`.
  - a5.41, a defect: `a5/m2/main_wrong.lus`, `a5/m2/main_none.lus`.
  - a5.42, a defect: `a5/m2/main_wrong.lus`.
- **Library and model.** None.
- **Needs.** Nothing.
- **Size.** M, about 2,500 lines. Eleven rows. The `type` nothing binds
  is the one of substance.

#### 6b. Faults no unit's subject owns (done)

- **Subject.** Faults that no unit's subject owns. Faults come first, so
  they get a small unit of their own:
  - inside a `type` nothing binds, the label of an enclosing `type` that
    itself closes over locals of a block points at binders that are not
    there. This is untested, and likely a fault. The fix is to close the
    inner type over the same locals (from unit 6);
  - the oracle's copy of a block is refused (Malformed) for `Counted =
    free type { (a: u64, b: u64) }; built = function (x: u64, y: u64) ->
    Equal(Counted.(a = x, b = y).a, x) { .Reflexivity };`. It predates
    unit 8 (from unit 8);
  - the stacks one definition grows stay for the next. A definition with
    a smaller `stack` budget may then use stacks an earlier one grew, so
    the answer depends on the order of the definitions. "A limit only
    refuses" forbids that (from unit 2).
- **Rows.**
  - The program above.
  - A `type` nothing binds, inside another such `type` that closes over
    a block's locals, whose label it names.
  - Two definitions, one that grows the stack and one under a smaller
    `stack` budget, that give the same report in either order.
- **Library and model.** None.
- **Needs.** Unit 6.
- **Size.** S, about 1.5 hours, unless the oracle's copy shows a cause
  in how blocks are shared.

#### 7. The C boundary in the checker (done)

- **Done**, on `main`. What it left is placed in units 10, 22, 49, 54
  and 60.
- **Subject.** What a declaration of C must be before any code exists:
  - its symbol;
  - `...`, and LUS6013 for a binder that C promotes;
  - LUS6010 for an array passed by value;
  - LUS6006 for one symbol with two C types.
- **Compiler.**
  - The symbol check in `luminus_syntax`.
  - The binder after `...`.
  - A table of symbols across the run, in `luminus_cli`, for LUS6006.
- **Rows.**
  - a1.21, a defect: `a1/p2/symbol_bad.lus`.
  - a1.4, a defect: `a1/p2/variadic.lus`.
  - a7.31: `a7/m2/variadic.lus`.
  - a7.30, the LUS6010 and LUS6006 half, defects:
    `a7/m2/c_crossing.lus`. LUS6015 is unit 49's.
- **Library and model.** None.
- **Needs.** Nothing.
- **Size.** S, about 1,500 lines.

#### 8. Entries of calls, tuples and patterns (done)

- **Subject.** One order of entries at every callee, and names where the
  callee runs (`call.rs`):
  - the entries of a call, a constructor, a tuple value and a pattern
    stand in the order of the declaration, and a name never moves one.
    An entry before one declared earlier is LUS2058, whose fix reorders
    them: `array_list.get(index = mid, vector)`;
  - at a counted callee (a function that runs, a tracked function, a
    constructor or tuple of a type not `ghost`, a loop) each written
    binder is given under its name, `name = e` or the bare `name` of a
    variable of that name. An entry with no name there is LUS2059, whose
    fix writes the name its place fills: `minimum(x, y)`. Where the entry
    is the bare name of another binder, `read(access, at)` against `(at,
    access)`, the error has no fix;
  - at an erased callee an entry is read by its place and may be named in
    its place: `join(b, a)` is `join(a = b, b = a)`;
  - an implicit binder is left out or named at its place;
  - a pattern follows its constructor: `.Some(value = x)` or
    `.Some(value)`, and `.Some(x)` is LUS2059; `.Prepend(head, tail)` by
    place. A lambda's list names its binders as it likes, in order;
  - one entry `(name)` names a field, else LUS2011;
  - LUS2023 and LUS2036;
  - a tuple's holders;
  - a proposition left out (an unmarked `ghost` type with an index,
    `type { }`, a type with an unknown answered innermost first).
- **Compiler.** `call.rs` reads every entry by its place, refuses
  LUS2058 and, at a counted callee, LUS2059. `luminus_diagnostics`
  gains LUS2059, and LUS2058 takes its new meaning. `unify.rs` takes
  hypotheses for a proposition with an unknown.
- **Text.** `language/syntax.md`, Application, "One order" and "Names at
  a callee that runs"; Patterns; Lambdas; Tuple types (`be49ac3`).
- **Rows.**
  - a1.23, a defect: `a1/p2/bare_names_one_reading.lus`.
  - a2.31, a defect: `a2/p2/names_in_place.lus`.
  - Both rows and their programs still state the withdrawn rule (a bare
    name in another binder's place is LUS2058). They are judged again
    against `be49ac3` before the unit starts. The programs are then: the
    examples of the text above, at a callee that runs, at an erased
    one, in a constructor, a tuple value, a pattern and a lambda.
  - a2.32, a defect: `a2/p2/tuple_one_entry.lus`.
  - a2.33: `a2/p2/tuple_codes.lus`.
  - a2.30: `a2/p2/tuple_holders.lus`.
  - a1.24: `a1/p2/prop_unmarked.lus`.
  - a1.25: `a1/p2/prop_unknown.lus`.
- **Every program level with the rule, in the same change.** The
  programs were written before this rule, and many pass unnamed entries
  to callees that run. Left as they are, they become LUS2059, and a
  program of a later unit would fail on them before it reaches its own
  rule. So unit 8 names or reorders the entries of every program that
  exists when it lands:
  - `tests/`: 282 files, 18,300 lines;
  - `library/` is level already (`7e0868d`, by #965): 166 entry lists
    reordered and 10 entries named, all in `system.lus`. `examples/`
    (2,600 lines) follows from #965. What is left in the library is the
    same change in `tests/std`, whose files are copies of a subset of
    `library/`;
  - `scratchpad/foundation/audit/`: 733 files, 17,300 lines, those no
    unit has moved into `tests/` yet. At unit 8 that is nearly all of
    them.

  The fix of LUS2059 writes the name and the fix of LUS2058 reorders.
  The runner already applies fixes in rounds (`FixRound`,
  `luminus_cli/tests/programs.rs`), so the change is that fix applied
  by the tool, not by hand. The `--fix` command stays unit 50's. Two
  cases are read by hand:
  - the entries the error has no fix for, a bare name of another
    binder;
  - a program whose marks move because a line changed.

  A call that reads by place at an erased callee keeps its meaning with
  no name.
- **From the library (#965).** A default on a value parameter of a former whose class
  runs (`A: Allocator = memory.malloc`, `n: u64 = 3`) is LUS2022 today. It
  is a default of Application, and `ArrayList`, the linked list and the
  chain need it: `library/programs/type_parameter_default.lus`,
  `library/programs/default_on_parameter_of_former.lus`. It leaves unit 51's
  list from block 8. Linked_list's indexed ghost propositions are a1.24's.
- **Library and model.** `tests/std` takes the reorders of `7e0868d`
  where it copies those files. Nothing in the model.
- **Needs.** Nothing.
- **Size.** M, about 2.5 hours: about 2,000 lines of compiler, and the
  fix applied over `tests/` and the audit's programs (about 1,000 files,
  35,000 lines). The library's count sets the scale. In 29,400 lines,
  166 lists were out of order and only 10 entries lacked a name, so the
  fixes in the tests should be of the same order. The cases read by
  hand should be few.

#### 9. Constants and keys (done)

- **Subject.** What the checker computes and refuses at compile time:
  - LUS2034, LUS2018 and one LUS2029;
  - names a pattern binds out of a key;
  - a string at the top level;
  - `checked_convert` on literals;
  - the bytes of a string without the zero the lowering adds (decisions
    2.2, last row).
- **Compiler.**
  - `constant.rs` and the checker functions: a call on an undecided
    path; a local naming the scope; a function type with a key in a
    binder.
  - `literals.rs` stops appending the zero.
  - `text_address` gets an equation.
- **Rows.**
  - a3.53, a defect: `a3/p2/checker_function_branch.lus`.
  - a3.54, a defect: `a3/p2/checker_function_local.lus`.
  - a3.49, a defect: `a3/p2/key_function_type.lus`.
  - a3.46: `a3/p2/const_stuck_one_error.lus`.
  - a3.44: `a3/p2/const_pattern_of_key.lus`.
  - a3.40: `a3/p2/string_top_level.lus`.
  - a3.56: `a3/p2/checked_convert_literal.lus`.
  - a3.7: a program reading `text_of` of a string with no zero.
- **From the library (#965).** At an erased call, a key's argument is an erased
  argument and is not computed (examples/seq_cell 49):
  `library/programs/type_argument_of_erased_call.lus`.
- **Library and model.**
  - `text_of` and `text_frozen` over the bytes as written, in
    `library/memory.lus` and `tests/std`.
  - The model's row and lemma of `text_frozen`, proved with no premise.
    It can be prepared ahead (section 3).
- **Needs.** Nothing.
- **Size.** M, about 2,500 lines with the lemma.

#### 10. Copies of keyed definitions

- **Subject.** The set of copies a program makes, and what each owes,
  checked before any code is made:
  - a key stuck at a copy is LUS2029 there;
  - an argument that grows around a cycle is LUS6004, and a local
    function that calls itself is a cycle of one;
  - LUS6008;
  - LUS6002 for a binder, or a call needing a size, whose type has no
    layout;
  - an array count that is a key is accepted.
- **Compiler.** A pass over the reachable copies, keyed by the member and
  the value forms of its keys and `Type` binders (`architecture.md`,
  Constants and keys). Unit 56 lowers the same set, so this is its
  first half. The layout is asked at each copy.
- **Rows.**
  - a3.48, a defect: `a3/p2/key_per_copy.lus`.
  - a3.50, a defect: `a3/p2/key_cycle.lus:5,10`.
  - a3.51, a wrong code: `a3/p2/key_cycle.lus:19`.
  - a7.24, a defect: `a7/m2/instance_erases.lus`.
  - a7.22, a defect: `a7/m2/no_layout.lus`.
  - a4.37: `a4/m2/arrays.lus` (lines 4, 8).
- **From the library (#965).** `library/programs/key_stuck_at_own_key.lus` (bytes 1851, 1855, and so
  `device.lus` and every importer of bytes), a second program of a3.48.
- **From unit 7** (`compilation.md`, `10582f4`; `changes.md` rows 86
  and 87):
  - the C prototype of a declared function is read at each copy a call
    reaches, with its `Type` arguments and keys known, and LUS6010,
    LUS6013 and LUS6006 are checked there. Unit 7 checks it on the
    declaration, so a binder whose layout is stuck there, such as a
    value of an unconstrained type variable, escapes all three;
  - a binder whose layout stays stuck at the copy is LUS6002;
  - a tuple or a variant after `...` is a C struct, which C does not
    promote, and it crosses. Unit 7 refuses a variant there with
    LUS6013 (`luminus_kernel/src/rules/crossing.rs`,
    `tests/externals/variadic.lus`), and the test changes with the rule.
- **From unit 4.** `Check::alone` keeps the old answer for a `type` of one
  constructor even where that constructor is never built. It should give
  none, as `Check::built` does. This unit is its first new caller.
- **Library and model.** None.
- **Needs.** Unit 9.
- **Size.** L, about 3,000 lines. No precedent: it is a new pass.

#### 9b. What the checker computes on a path it cannot decide

- **Subject.** The defects unit 9 met outside its rows. One rule judges a
  constant's writes by their values and another judges checker calls by
  their path, and the two disagree. This unit makes them one rule, the
  path's (`path_decided`), and closes the rest of `values.md`, Keys:
  1. A constant written in an undecided branch and never read is
     accepted, where `values.md` says LUS2034. The kernel sees a write
     only through the name bound again after the `match`:
     `branch = function (x: Flag) -> Flag { n: constant Flag = .Yes;
     match x { .Yes { mutable n = .No; } .No { } }; .Yes };`
  2. The same write, read later, gives LUS2034 twice.
  3. Under `match where()`, with `where` an `external`, a write gives
     LUS2029 where a checker call gives LUS2034.
  4. A `Type` binder on a function bound in a body that is not lifted,
     and on a lambda that runs, is not refused (LUS2018).
     `chooses_at_compile_time` reads only what is written.
  5. An or-pattern that covers every constructor counts as undecided
     (LUS2034), once the text says whether it is (section 2).
  6. LUS2034 for a call points at its last argument, not at the call.
     LUS2029 from `decided::fails` carries no `call` field.
  7. The meetings net knows a checker call by the name of its definition
     only, so a call through a function value of such a type is missed.
- **Rows.** The program of each item above, from unit 9's report.
- **Library and model.** None.
- **Needs.** Unit 9.
- **Size.** M, about 2,500 lines.

#### 11. Elaboration by lifetime (done)

- **Done**, on `main`. What it left is placed in units 18 and 41.
- **Subject.** `s2 f4`, with `s2 f7`. The 90 fields of `Elaboration` are
  split by how long they live:
  - one `Context` of frames (block, function, loop, label, branch,
    match) in place of twelve parallel stacks;
  - the unknowns with their trail;
  - a `Logs` value with an exhaustive `absorb` and `truncate`;
  - the results of the block.

  An attempt saves and restores `Logs` and the unknowns together.
  `luminus_elaborator/CLAUDE.md` gives one line per module.
- **Why here.** Units 12 to 16 and most of stage 2 each add state:
  cells, loops, meetings, the search. On today's struct, each would add
  a stack aligned by hand and a field the rollback forgets.
- **Rows.** None of the maps. Its proof is the suite, unchanged, and one
  program per kind of attempt that is given up and appended outside the
  trail before.
- **Library and model.** None.
- **Needs.** Nothing.
- **Size.** M, about 2,500 lines, mostly mechanical over many files.

#### 12. Loops and what may not end (done)

- **Subject.** The rules of `values.md`, `loop`, that are not about
  tokens:
  - written variables at any depth (a crash);
  - a call inside a lambda (LUS5002);
  - LUS2027;
  - a loop's name as no value (LUS2011);
  - `name()` where nothing runs;
  - a `match` holding a call, bound in front (LUS5006 goes);
  - the telescope of written variables;
  - a written fuel;
  - a mention bound to a local counts as may not end.
- **Compiler.**
  - `loops.rs`: writes and calls.
  - `evaluate.rs:1467`, the cause of the crash.
  - `front.rs`, for the binding in front.
  - The replay of what may not end in `count.rs`.
- **Rows.**
  - a3.16, a crash, and a3.38: `a3/p2/inner_loop_write.lus`.
  - a3.21, a fault: `a3/p2/call_in_lambda.lus`.
  - a3.19, a defect: `a3/p2/break_value_in_statement.lus`.
  - a3.22: `a3/p2/loop_name_value.lus`.
  - a3.20: `a3/p2/call_in_expression.lus`.
  - a3.23: `a3/p2/loop_comes_back.lus`.
  - a3.17: `a3/p2/loop_telescope.lus`.
  - a3.37: `a3/p2/written_fuel.lus`.
  - a2.23, a defect: `a2/p2/term_mention.lus`.
- **Library and model.** None.
- **Needs.** Unit 11.
- **Size.** L, about 3,000 lines. The telescope is the larger part.

#### 13. Places (done)

- **Subject.** 1.11 as the structure of `s2 f2` and `s3 f1`:
  - a path is read once into `Place { root, steps }`, with a read, a
    write and an address consuming it;
  - whether a binder has a cell is decided once, for every kind of
    binder;
  - `expression.rs` is split by subject (`s2 f5`).
- **Compiler.**
  - A new `places.rs`.
  - The path part of `operand` in `expression.rs` (about 600 lines)
    goes.
  - `loops::write` and `written_through` go.
  - `cells::address_taken` becomes a property of the binder.
- **Rows.**
  - a4.8, a4.9, a4.10, a4.11, a4.12: `a4/m2/paths.lus`.
  - a4.13, all but line 25: `a4/m2/binder_cells.lus`.
  - a4.14, a fault (LUS7001): `a4/m2/paths.lus:34`.
  - a4.4, the `move_field` half, a fault: `a4/m2/move_field.lus`.
  - a4.31: `a4/m2/paths.lus:10`.
  - Also: `a6/p2/defect_after_operand.lus`, and the message of
    `s3/probes/param_ptr.lus`.
- **Library and model.** None.
- **Needs.** Unit 11.
- **Size.** L, about 3,500 lines. `s3 f1` measures the core: about 750
  lines leave, and `places.rs` is about 500.

#### 14. The rest of paths (done)

- **Subject.** Paths through what unit 13 left to its consumers:
  - addresses of a constant's fields and elements;
  - a `tracked` field read as a projection;
  - a field read while the others stand;
  - `outer`;
  - a packed record's fields;
  - two reads of one cell are one value.
- **Compiler.** New roots and step consumers of the place: a constant, a
  packed record. `outer` is typed as the record's address, with LUS2011.
  A read is the content by conversion.
- **Rows.**
  - a3.41: `a3/p2/const_field_address.lus`.
  - a3.42, a3.43: `a3/p2/const_index.lus`.
  - a4.19, a4.20: `a4/m2/record_cell.lus`.
  - a4.45, a defect: `a4/m2/outer.lus`.
  - a4.48: `a4/m2/packed.lus`.
  - a4.3: `a4/m2/reading_is_knowing.lus`.
  - a4.13, line 25 of `a4/m2/binder_cells.lus`, from unit 13: `total`
    already has a cell, and the LUS3001 comes from a second read of the
    cell giving another value than the first. That is "reading is
    knowing". Unit 13 puts the function in `tests/`, with a line in
    `tests/meetings/waits.txt` naming unit 14, and this unit takes it out.
  - Also: `answer.pointer.dereference` of a constant, from a5 (its
    `p/frozen.lus:30`).
- **From the library (#965).** `library/programs/read_element_is_content.lus` (examples/exposed,
  table), a second program of a4.3.
- **From unit 13.** The straight half of `a4/m2/reading_is_knowing.lus`
  passes on `main`: a read of a local's cell takes the read's equation
  apart. The loop half of `a4/m2/reading_is_knowing.lus`, and
  `binders.lus` `looped`, now give LUS5005 where they gave LUS3001. Both
  stand in `tests/meetings/waits.txt` for this unit. If the LUS5005 is a measure the
  loop cannot find, not a read, the plan of this unit moves it to unit 43.
- **Library and model.** None.
- **Needs.** Unit 13.
- **Size.** M, about 2,500 lines.

#### 15. Where paths meet in blocks and matches

- **Subject.** 1.10 for the ends of a block and of a `match`, with the
  destination of a block passed explicitly (`s3 f8`):
  - a token leaves whether a local named it or not;
  - parts that differ are opened, in any order, cycles included;
  - an action at the head of a path;
  - a `match` read back by a later `match`.
- **Compiler.**
  - `meetings.rs`.
  - `equation.rs:126`, the cause of the crash.
  - `paths::leave` reads the destination from the walk, in place of
    `ends_of`'s identity of types.
  - The LUS9003 in `meetings.rs`, `give` (phases 24g, last item), is
    fixed here.
- **Rows.**
  - a2.16: `a2/p2/meet_tokens_leave.lus`.
  - a2.17, a crash: `a2/p2/meet_parts.lus`.
  - a2.15: `a2/p2/meet_tokens_leave.lus`, `head_of_path`.
  - a2.12: `a2/p2/match_read_back.lus`.
- **From the library (#965).** A `match` on a call does not refine the expected type:
  a scrutinee that is no name is a binding, read as such in the expected
  type (`syntax.md`, Refinement; atomic 180, 191):
  `library/programs/refine_call_scrutinee.lus`. And a path on an action,
  `give().made`, takes that field. The call's other `tracked` and erased
  fields come into scope with no name (`syntax.md`, `7dfe977`). The unit
  writes its program.
- **From unit 13.** A token that a call inside a nested block gives back
  is lost (LUS4018): `a2/p2/meet_tokens_leave.lus`, `by_call`, part of
  a2.16. Twenty-one lines of `tests/meetings/waits.txt` wait on it, from
  `tests/memory/binders.lus` and `paths.lus` under the meetings rewrites.
- **From unit 12.**
  - `loops::label` now takes a part from anywhere in its statement.
  - The meeting's result type named its fields by the elaborator's scope
    depth, one binder short of the writer's depth before a join point
    enters. Unit 12 fixed the instance in `meetings.rs`. Nothing makes the
    two depths agree, so the same mistake can be written again. This unit
    gives the depth a type, so that one cannot be passed where the other is
    asked. Its program is unit 12's `tests/loops/telescope.lus`, which
    stands.
- **From unit 14.** A result `Access(at, _)` over a record holding a
  `tracked` token gives LUS7001 (`ErasedUsed`) when the body is a `match`.
  The result's hidden binder from the `_` is not ghost, yet it holds a
  ghost value. The program is the one unit 14 sent through #494, and it
  stands on `main`.
- **Library and model.** None.
- **Needs.** Unit 11.
- **Size.** M, about 2,500 lines. Phase 24c, the same mechanism, was
  2,246.

#### 16. The search for tokens

- **Subject.** What a request takes and which candidate answers:
  - facts found by their type with open arguments unified (1.4);
  - each fixed argument compared by conversion, then by decided
    equality (1.5, the search's part);
  - unit propagation to a fixpoint;
  - a fixed part taken where `q <= p` is proved;
  - a field and its record a half each;
  - a mend takes the token the shell names.
- **Compiler.**
  - `tokens.rs` `read`, `content_taken` and the order of requests.
  - The search support of `rules/count.rs` moves to `writer/` (`s1`,
    smaller points).
  - The defect of `s3` (end): a token a call gives back is found when
    the call takes none.
- **Rows.**
  - a5.4: `a5/m2/facts_open.lus`.
  - a5.5: `a5/m2/facts_two.lus`.
  - a5.6: `a5/m2/search_equal.lus`.
  - a5.7: `a5/m2/content_equal.lus`.
  - a5.8: `a5/m2/order_unique.lus`.
  - a5.9: `a5/m2/part_inequality.lus`.
  - a5.10: `a5/m2/record_and_field.lus`.
  - a4.29, a defect: `a4/m2/mend_named.lus`.
  - Also: `s3/probes/made4.lus`, and the program of a call that takes no
    token.
- **From unit 4.** The search opens a `tracked` value only where its
  constructor holds the token directly as a field. A deeper token is
  reached only when each level is itself opened so. One walk down the
  fields reaches it at any depth.
- **From unit 37.** `Check::spent` misses a use through `b.one` as a use of
  the field the branch's pattern names. A search for that field after
  `b.one` would offer it again, and the count would then refuse with
  LUS4001. No program reaches it yet; this unit is the next to search
  inside a branch.
- **Library and model.** None.
- **Needs.**
  - Unit 11.
  - Two fixes of the text, from section 3: what a fixed part leaves
    (`p - q`, for which a `Part` has no `-`), and the code of the
    mend's second rule.
- **Size.** L, about 3,000 lines. Phase 24, the search's core, was 3,476.

#### 16b. Requests by any head, and open arguments

- **Subject.** What a request is, whatever its head, and how its open
  arguments are found:
  - a request is searched by what its type reduces to: a former, a type
    variable (`inner: P`), or a projection of a key record that does not
    reduce (`A.Owned(…)`, `A.State(instance)`). Today it is LUS9003, "does
    not search for the token yet";
  - open arguments that depend on each other, or that sit inside another
    argument (`.Prepend(item, rest)`), are found by unification. a5.4 is
    the same for facts;
  - where exactly one candidate answers, it is taken, and nothing is
    mended to make another.
- **Why a unit of its own.** It is the most common cause in `arc`,
  `chain`, `mutex`, `array_list` and `logical`. With unit 16's eight rows
  it is more than one session.
- **Compiler.** `tokens.rs` `read` takes the head after reduction, not
  only `Shape::Rigid`. The unification of a request's open arguments
  reads them as one pattern.
- **Rows** (from #965, `scratchpad/foundation/audit/library/findings.md`):
  - a head that is no former: `library/programs/token_head_not_former.lus`,
    `library/programs/token_of_a_key_former.lus`,
    `library/programs/token_typed_by_binder.lus`;
  - open arguments: `library/programs/token_open_type.lus`,
    `library/programs/open_request.lus`, `library/programs/open_request_update.lus`,
    `library/programs/token_open_inside_argument.lus`;
  - one candidate answers: `library/programs/one_answers_no_mend.lus` (memory
    1495).
- **Library and model.** None. `Allocator` and the library's locks
  depend on it.
- **Needs.** Unit 16.
- **Text.** `tokens.md`, The search (`7dfe977`; decisions 2.3). The
  head is what the type reduces to: a declared former, a `type`'s
  former, a type variable, or a projection that does not reduce. A
  `match` that waits has no head, and the program names the token. An
  argument open in part is unified with the candidate, argument by
  argument, in order.
- **Size.** M, about 2,500 lines.

### Stage 2: the checker whole

#### 17. Roles (done)

- **Subject.** 1.1, the elaborator's half of `s2 f1`:
  - one attribute `#[role(name)]`, only under `std`;
  - one registry from role to member, filled as blocks are admitted;
  - the role's shape checked where it is declared, for a kernel `Known`
    as today. A role that is no kernel `Known` gets its expected type in
    unit 17b;
  - two declarations of a role are an error, and a missing role is
    LUS1004 naming the form;
  - every module that declares a role is in every run.
- **Compiler.**
  - `library.rs` loses its spellings and keeps its variants. About 790
    uses of `Name::` move to one lookup.
  - `state_known` (about 420 lines) becomes the reading of one
    attribute, and `definition.rs:1259` stops dropping in silence.
  - The nine lookups, `writes_cells`, `BARE`, `MEMORY` and `BYTES` go.
  - `Header::knows` goes.
- **Rows.**
  - a1.14: `a1/p2/attribute_role.lus`.
  - a5.39: `a5/m2/role_outside.lus`.
  - a5.40: `a5/m2/role_module_unread.lus`, which is `s2/probe/alias2.lus`.
  - a2.26: the declarations of `std`, with one program per form.
  - a2.28: `tests/modules/no_roles/`, which writes the forms where
    nothing runs. In code that runs, a list literal or an operator with
    nothing expected is LUS2002 whatever the run holds (`values.md`), and
    without `std` no type can play `List`. So the audit's program could
    not show a missing role, and it was rewritten.
  - a2.9: `#[role]` on `Equal` and `Empty`, with a branch's hypotheses.
  - a2.22: `#[role]` on `Accessible`, with a written fuel.
  - a3.1: the roles of literals, read by `tests/literals`.
  - Also the program of `s2 f1` with a private helper named like a role
    in a `std` file.
- **From unit 1.** `attributes::read` checks `role`'s place and arguments, then
  stops with LUS9004 (unit 2). This unit replaces that with the meaning,
  and checks the semantic half of the place: a declaration under `std` whose shape fits the role.
- **Library and model.** About 295 `#[role]` attributes in `library/` and
  `tests/std`. No `external` is added.
- **Needs.** Unit 1.
- **Size.** L, about 3,000 lines, a third of them mechanical. Part (b)
  of the cut became unit 17b.

#### 17b. The expected type of each role

- **Subject.** `s2 f1.4`. Each role that is no kernel `Known` (the
  lemmas and functions the elaborator writes into terms: the contents
  and `Valid` lemmas, `symmetry`, `transitivity`, `congruence`, `cell`,
  `forget`, the instances) carries its expected type, written once
  beside its variant as source text whose names are roles. The kernel
  types the declaration against it. A wrong shape is LUS1015 at the
  attribute, not an error far away at a use.
- **Where it starts (unit 17).** `definition.rs`, `state_role`: today a
  role that is no kernel `Known` is recorded with no check. Each role's
  type is written once beside its variant in `roles.rs`, with a reader
  that resolves names to roles, and a fit against the declared type. A
  role that does not fit is LUS1015 at the attribute.
- **Rows.** The program of `s2 f1` with a lemma role of a wrong shape,
  refused at its line.
- **Library and model.** Any role of the library whose declaration does
  not fit its expected type is fixed in `library/` and `tests/std`.
- **Needs.** Unit 17.
- **Size.** M, about 2,500 lines: about 200 signatures, and the check.
- **Meets.** 31, 47 and 48, which turn some of these lemmas into rules or
  instances. The roles they keep need the expected type all the same.

#### 18. Deciders

- **Subject.** `s2 f3` and the first rules of 1.9.
  - One interface, `decide → Proved | Fails | NotMine | Waits`, and one
    driver that does once, for every decider:
    - the refinement;
    - the wait;
    - the pass at the end of the definition;
    - the function type around a goal.
  - Then the first rules of 1.9:
    - one constructor, its index equations decided;
    - any contradiction decides any hole;
    - a branch that contradicts is a value of every type;
    - `Solid` at a `linear` type.
- **Compiler.**
  - `unify.rs` `settle` (about 170 lines, to about 60).
  - The entry of `decided.rs`.
  - Adapters in `contents.rs`, `valid.rs`, `judgment.rs` and
    `equality.rs`.
  - The three result enums become one.
- **Rows.**
  - a6.1: `a6/p2/one_constructor.lus`.
  - a6.2: `a6/p2/contradiction.lus`.
  - a2.8: `a2/p2/match_contradiction.lus`.
  - a6.13: `a6/p2/filled.lus`, `solid_array`. `solid_linear` is unit 24's.
- **From the library (#965).** Two programs no row names: a decided hole's certificate
  under a branch's hypothesis (arc 208, LUS9003), and `Objective` under a
  refinement (arc 519): `library/programs/decided_hole_hypothesis_of_branch.lus`,
  `library/programs/objective_under_refinement.lus`. LUS2053 no longer warns on a
  binder a decider answers (`Full`, `Filled`, `NoMask`, `Plain`, `Valid`,
  `Kept`, `Pads`): it warns only where no stage of What is left out
  answers the binder (`syntax.md`, `7dfe977`).
- **From unit 11.** `unsettled` restores only what an attempt appended.
  A statement end inside an attempt that cuts below its mark would not be
  restored. The suite never does it. The driver that owns the end of a
  statement here makes the mark part of the type, so a cut below it
  cannot be written.
- **Library and model.** None.
- **Needs.** Unit 17: deciders are chosen by the role of a goal's head.
- **Size.** L, about 3,000 lines.

#### 19. Declared judgments, part one: `Objective`, depth, capture

- **Subject.** The leaves of 1.2 for the judgments of tokens. The leaf of
  a declared former of class `free` or `linear`, data through its
  `strict` arguments, is unit 3's.
  - `#[property(objective)]` and `#[reaches(binder)]`;
  - `judged_former` goes (`s2 f1.5`);
  - LUS3006 for a bound inside the type;
  - LUS4028: what no lambda captures, judged by `Objective` and
    `Capturable`.
- **Compiler.**
  - Leaves of the walk read the declarations.
  - `definition.rs:778` goes.
  - `count.rs` emits `CaptureOfFactNotObjective`.
- **Rows.**
  - a1.18: `a1/p2/attribute_property.lus`.
  - a1.19: `a1/p2/attribute_reaches.lus`.
  - a7.8: `a7/m2/property.lus`.
  - a6.37: `a6/p2/objective.lus`.
  - a6.32, a6.33: `a6/p2/depth.lus`.
  - a2.6, a defect, and a2.7: `a2/p2/fn_capture_fact.lus`.
- **From unit 1.** `attributes::read` checks the place and arguments of `property` and
  `reaches`, then
  stops with LUS9004 (unit 2). This unit replaces that with the meaning,
  and checks the semantic half of the place: an `external` that gives a sort.
  `Declared::Sort { class, .. }` already carries it.
- **Library and model.**
  - `#[property(objective)]` on `Stake`, `At`, `Invariant`,
    `Permanent`, `Own`, `Allocation`, `Cell`, `SequentialCell`, `Wrote`
    and `Prophecy`.
  - `#[reaches]` on `Mask` and `Trade`.
- **Needs.** Units 3, 17 and 18.
- **Size.** M, about 2,500 lines.

#### 20. Declared judgments, part two: `NoSize`, `Plain`, of its thread

- **Subject.**
  - `NoSize` as a judgment of the walk (LUS3003).
  - `Plain` decided off the type.
  - "Of its thread, never stored" (1.13): LUS4025, and `NoMask` decided
    by the walk.
  - The frame mark's flags of `Check` go into this property (`s1 f5`)
    if the property covers LUS4031. The unit's plan settles that.
- **Compiler.** Three properties on the walk, each a decider of unit 18.
- **Rows.**
  - a6.22: `a6/p2/nosize.lus`.
  - a6.30: `a6/p2/plain.lus`.
  - a5.30, a defect: `a5/m2/masks.lus`.
  - a5.26: `library/memory.lus:1503`, the `NoMask` hole of `malloc`'s
    law `plain`.
- **Library and model.**
  - `#[property(plain)]` on the integer types and `Byte`.
  - `#[property(of_thread)]` on `Mask` and `Opened`.
  - The declaration of `NoMask`.
  - `Obligations` takes the property in unit 44.
- **Needs.** Unit 19.
- **Size.** M, about 2,500 lines.

#### 21. Atomic regions

- **Subject.** `s1 f6` with what it was for:
  - the replay of the log as one engine over the paths, with analyses
    that each own their state;
  - while an atomic `Opened` is held, one instruction and one count
    (LUS4024);
  - a sequential invariant's instructions (LUS4029);
  - memory orders as a proposition on each instruction's type, so that
    LUS4026 goes.
- **Compiler.** `count.rs` `replay` (about 1,000 lines rearranged) and
  one new analysis for the atomic region.
- **Rows.**
  - a5.28, a defect: `a5/m2/atomic_invariant.lus`.
  - a5.29: a `.Sequential(cells)` invariant using the wrong
    instruction.
  - a5.35: `a5/m2/orders_hole.lus`.
- **From unit 4.** No operator of the oracle's mutants targets the excuse of
  an ended path in the count. The engine over the log is where such an
  operator is written.
- **Library and model.**
  - The roles of the atomic and sequential instructions in `atomic.lus`.
  - `LoadOrder` and the other order propositions.
  - The model rows of the instructions whose types change.
- **Needs.**
  - Unit 17.
  - From section 3, the text: which code a failed order is.
- **Size.** L, about 3,000 lines.

#### 23. Numbers (done)

- **Subject.** 1.7's core and `s1 f3`, with `s1 f4`:
  - one role "an operation of a number system", in place of `Computed`,
    `Interpreted` and `FractionFunction`;
  - one reader of a number's heads, with the product as its parameter;
  - the kernel's `Stated`: six maps and seven hooks become one key and
    one hook.

  `Integer`, `Part` and `Rational` convert as one linear form.
- **Compiler.**
  - `form.rs` (the three enums).
  - `known.rs` and `reading.rs`.
  - `arithmetic.rs` `linear` and `reading.rs` `read_number`.
  - `numbers.rs` `operate`.
  - `admit.rs` `Stated` and `run.rs`.
  - The rules of numbers and lists leave `typing.rs` for `numbers.rs`
    and `cells.rs` (`s1`, smaller points).
- **Rows.**
  - a7.14: `a7/m2/number_systems.lus`.
  - a3.9 and a6.5: the roles of the operations, each read by
    `a7/m2/number_systems.lus` and `s1`'s `integer_sum`.
- **From the library (#965).** A cost row. Reading a number reads a shared term once
  per occurrence, so `power_of_two(K)` costs 2^K steps (`reading.rs`
  `read_number`). The reader keeps what it read of a shared term, so a
  term read twice is read once. This is no rule of the language but a
  cost of the reader (decisions 2.3). Until then `rounding.lus` and
  `examples/error.lus` never end: `library/programs/power_of_two_read_once.lus`.
- **Library and model.** `#[role]` on the operations of `Natural`,
  `Integer`, `Part` and `Rational` (prelude, `memory.lus`,
  `rationals.lus`).
- **Needs.** Unit 17.
- **Size.** M+, about 2,500 lines (`s1 f3`: one to two thousand touched,
  `s1 f4`: about 300 fewer).

#### 24. Cases and disjunction

- **Subject.** 1.9:
  - a goal splits on a `match` stuck on a variable, an equality goal
    too, and an indexed type by the unification of `match`;
  - a goal whose constructors hold only goals is decided with every case
    negated together.

  The number of splits is a budget.
- **Compiler.** Two deciders in the driver of unit 18.
- **Rows.**
  - a6.3: `a6/p2/cases.lus`.
  - a6.4: `a6/p2/disjunction.lus`.
  - a6.13, from unit 18: `a6/p2/filled.lus`, `solid_linear`. `Solid(Coin)`
    opens to a function type whose result is stuck on a `match` over
    `rep(value)` of a variable, so it needs a proof by cases
    (`proofs.md`, Decided holes, Cases). A split inside the `Filled`
    decider would be a second copy of the rule this unit builds over
    every decider.
- **Library and model.** None.
- **Needs.** Unit 18.
- **Size.** M, about 2,500 lines.
- **Risk.** The cost of a general `Or` needs measuring (1.9, medium).

#### 25. Instances and operators

- **Subject.** 1.6:
  - `#[instance]` fills one table by head;
  - two declarations of one trait at one former in one module are an
    error;
  - a binder whose head is still open is filled at the end of the
    definition;
  - an operator is the field of an instance, and stands only where the
    operation is erased or an instruction (LUS2016, whose fix writes the
    call);
  - `decide(P)`.
- **Compiler.** `operators.rs` loses the tables `row`, `instance` and
  `decision`, and reads the instance's field.
- **Rows.**
  - a1.15: `a1/p2/attribute_instance.lus`.
  - a5.21: `a5/m2/shown_instance.lus`.
  - a5.22: `a5/m2/table_later.lus`.
  - a5.23: `a5/m2/instance_twice.lus`, marked once the text gives the
    code.
  - a5.24: `a5/m2/operator_hidden.lus`.
  - a3.10: `a3/p2/equal_outside_table.lus`.
  - a3.11: `a3/p2/operator_own_instance.lus`.
  - a3.13, a3.14: `a3/p2/decide.lus`.
- **From unit 1.** `attributes::read` checks `instance`'s place and arguments, then
  stops with LUS9004 (unit 2). This unit replaces that with the meaning,
  and checks the semantic half of the place: an instance of a trait at a former, in the module of the trait or of
  the former.
- **From unit 22.** The printer does not write the arithmetic of the
  machine as operators. It writes an operator only where one stands for
  the call, so it reads the instance's field this unit makes.
- **Library and model.** One `#[instance]` per pair of trait and former,
  in the prelude, `fixed_integers.lus`, `memory.lus`, `floats.lus` and
  `rationals.lus`.
- **Needs.**
  - Units 17 and 23.
  - From section 3, the code of coherence.
- **Size.** L, about 3,000 lines.

#### 26. Moves through traits

- **Subject.** 1.3 and `s3 f3`:
  - `Fractional`, `Forgettable`, `Freezable` and the cut by field are
    traits of `memory.lus`;
  - the search writes `instance.split(…)`;
  - `Splits` holds where the former has a `Fractional` instance;
  - "holds no more than its type" holds where the former declares one
    value;
  - forgetting is stated once, the equation form included.

  With `s3 f7`, the elaborator asks the kernel's `Known` of memory
  formers.
- **Compiler.**
  - `tokens.rs`: `halved`, `part_taken`, `joined`, `emptied`,
    `content_taken` and `thawed` are each written once over an
    instance.
  - One `forgotten`.
  - The move names leave `library.rs`.
- **Rows.**
  - a5.12: `a5/m2/allocation_split.lus`.
  - a5.13: a `Lease(at, part)` with its `Fractional` instance.
  - a5.14: a program over a former with one value.
  - a5.16: `Device`'s cut with no shell.
  - a5.19: `a5/m2/frozen_field.lus`.
  - a4.6, a4.7: `a4/m2/forgetting_at_index.lus`.
    `tests/memory/cells.lus:91` changes with them.
  - a4.27: `peeked` of `tests/memory/fields.lus`, now read through the
    trait.
  - a4.28: a mend over `Shell`, `Open` and `Stake`.
  - a6.35: the `Splits` of each former.
- **From unit 13.** The writes of a4.8 at an index over a full `free`
  cell need forgetting by the equation form (a4.6, a4.7). Their lines of
  `a4/m2/paths.lus` stand in `tests/meetings/waits.txt` for this unit.
- **Library and model.**
  - The three traits and the cut by field in `memory.lus`.
  - Instances for `Access`, `Allocation`, `Stake`, `Device`, `Seen`
    and `A.Owned`.
  - `#[property(one_value)]` on `Access`, `Allocation`, `Shell`, `Stake`
    and `Open`.
  - The model's row and lemma for each new `external` (a split or join
    of a former that has none today).
- **Needs.** Units 20 and 25.
- **Size.** L, about 3,000 lines (`s3 f3`: small to medium, about 300
  lines of `tokens.rs`; the library's instances come on top).

#### 27. Casts

- **Subject.** 1.5:
  - a cast along any function, a variable or a stuck call included;
  - a cast along a decided equation, in code that runs;
  - a later argument cast along a differing position;
  - `.Reflexivity` accepted by the hole;
  - an equation at `List(Content(T))` proves nothing at `Array(T, n)`.
- **Compiler.** The casts of `casts.rs` (`transport`, `cast_over`,
  `family_of`) and `equality.rs`.
- **Rows.**
  - a6.23, a6.24: `a6/p2/casts.lus`.
  - a6.15: `a6/p2/dependent.lus`.
  - a6.14: `a6/p2/reflexive.lus`.
  - a6.18: `a6/p2/arrays_as_lists.lus`.
- **From the library (#965).** Two more rows:
  - a token whose type goes through a definition (`Token` unfolding to
    `Own`), cast inside a tracked function, is LUS4002 (logical 271):
    `library/programs/tracked_cast.lus`;
  - a constructor value is cast along a hypothesis as a variable is
    (linked_list 456): `library/programs/cast_of_a_constructor.lus`.
- **Library and model.** `equal_contents_give_equal_arrays` in
  `tests/std`.
- **Needs.** Unit 18.
- **Size.** L, about 3,000 lines.

#### 28. Shared equalities and inversion

- **Subject.** 1.5:
  - the two procedures share every equality after purification
    (Nelson–Oppen);
  - a definition whose branches give distinct constructor heads is
    inverted, by unification and by the closure;
  - `contents(items)` where a `List(Content(T))` is expected;
  - an unknown applied to distinct bound variables is solved.
- **Compiler.** `luminus_decide` (the closure and the exchange), and
  `unify.rs` (inversion, the pattern under a binder).
- **Rows.**
  - a6.16: `a6/p2/shared.lus`.
  - a6.17: `a6/p2/inversion.lus`.
  - a1.30: `a1/p2/inversion.lus`.
  - a4.38: `a4/m2/arrays.lus:12`.
  - a1.29: `a1/p2/unify_pattern.lus`.
- **From the library (#965).** Two programs of a6.16: `library/programs/part_sum_in_constructor.lus`
  (arc 93, 398) and `library/programs/equality_shared_through_call.lus` (arc 1213).
  Threads 103 and the arrays of `binary_search` are a1.29 and a4.38.
- **From unit 23.** The memo of decided equality is skipped while a record
  is being expanded, so the cost can still double inside a record that
  reaches itself. The memo holds across the expansion, keyed as the
  closure keys its terms.
- **Library and model.** None.
- **Needs.** Units 18 and 23.
- **Size.** L, about 3,000 lines.

#### 29. Views and unfolding on demand

- **Subject.** 1.7:
  - a declared view into a number system, with its injectivity and
    range;
  - `#[unfold_closed]`;
  - `Not(Not(Q))` of words;
  - `Aligned` deciding the low bits of an address.
- **Compiler.**
  - The views in decided arithmetic and decided equality.
  - The attribute in conversion.
  - `natural` and `integer` lose their names in `decided.rs`.
- **Rows.**
  - a6.6: `a6/p2/views.lus`.
  - a7.13: a `Wrapping` with its own view.
  - a6.7: `a6/p2/unfold_closed.lus`.
  - a7.12: `a7/m2/unfold_closed.lus`.
  - a1.16: `a1/p2/attribute_unfold_closed.lus`.
  - a3.15: `a3/p2/not_not_word.lus`.
  - a4.46: `a4/m2/aligned.lus`.
- **From the library (#965).** Three programs:
  - `library/programs/word_equation_as_numbers.lus` (bytes 1912), for a6.16: an
    equation of two words read as one of their numbers, through the view;
  - `library/programs/view_range_first_spelling.lus` (examples/bits 60): a view's
    atom first met as `pattern(x)` states its range;
  - `library/programs/constant_operation_number.lus` (examples/bits 156):
    `natural(s)` of a constant operation's result is computed, not an atom.
- **From unit 1.** `attributes::read` checks `unfold_closed`'s place and arguments, then
  stops with LUS9004 (unit 2). This unit replaces that with the meaning,
  and checks the semantic half of the place: a definition of a `function`.
- **From unit 23.** The number of a fixed integer and `bits_of` are
  stated as `Known::View`. Reading them as views, with their range, is
  this unit's.
- **Library and model.**
  - The views `natural` and `integer`, with `integer_injective` and the
    range laws, in `fixed_integers.lus`.
  - The `not_differing_*` lemmas in `tests/std`.
  - `#[unfold_closed]` on `bitwise` and `to_bytes`.
- **Needs.** Unit 23.
- **Size.** M, about 2,500 lines.

#### 30. Literals at keys and where nothing runs

- **Subject.** 1.7 with 1.9:
  - the fit of a literal is a hole, decided at the definition, by cases
    where the key's type is finite;
  - a contradiction decides it;
  - a float at a keyed precision;
  - an untyped literal in a comparison where nothing runs;
  - arguments meeting in one open binder meet by the rule of numbers.
- **Compiler.** `literals.rs` and `unify.rs` (the meeting of numbers).
- **Rows.**
  - a3.3, a3.47: `a3/p2/literal_keyed_width.lus`.
  - a3.4: `a3/p2/literal_contradiction.lus`.
  - a3.6: `a3/p2/float_keyed_precision.lus`.
  - a4.43: `a4/m2/floats.lus`.
  - a3.5: `a3/p2/literal_comparison_nothing_runs.lus`.
  - a3.12: `a3/p2/meet_open_binder.lus`.
- **From the library (#965).** Two programs:
  - `{ a + b }` of words where nothing runs is a grouping in `Natural`,
    not a sum at `u64` (`values.md`, Propositions over numbers;
    examples/bits 72, 83): `library/programs/grouped_leaves.lus`;
  - `to_integer` of a float an `external` gave (examples/floating 148):
    `library/programs/float_result_is_literal.lus`. The unit judges first what the
    text says it computes to.
- **Library and model.** None.
- **Needs.** Units 23 and 24.
- **Size.** M, about 2,500 lines.

#### 31. Rules with conditions

- **Subject.** 1.8 and `s3 f4`:
  - a rule of computation may take conditions, read only by the decided
    procedures, checked under each case where undecided;
  - the steps of lists are lemmas the library marks, matched by head in
    the discrimination tree of `rules_in_force.rs`;
  - a list in a rule's left side.
- **Compiler.**
  - `computation.rs` and `rules_in_force.rs`.
  - `contents.rs`: about 450 lines of tables become a matcher of about
    150.
  - About 45 names leave `library.rs`.
- **Rows.**
  - a7.16: `a7/m2/conditional_rule.lus`.
  - a7.15: `a7/m2/rule_list_lhs.lus`.
  - a6.9: the list lemmas as rules, read by `tests/memory`.
  - a6.10: `a6/p2/contents.lus`.
  - a4.40: the length laws as rules.
  - a4.41: the three laws of addresses as rules.
- **Library and model.** The length laws and the conditional rules of
  `content_at` as rules in the prelude. The laws of addresses as rules in
  `memory.lus`.
- **Needs.** Units 17 and 24.
- **Size.** L, about 3,000 lines (`s3 f4`: medium).

#### 32. `Full` and `Filled`

- **Subject.** 1.8 and 1.9 for contents:
  - a hole of `Full` is the constructor at `v` with `Filled(v)`;
  - `Full` of a cell of filled cells;
  - `Filled` by the type, then the value, then the rules;
  - a value in hand has its cells full.
- **Compiler.** The deciders of `Full` and `Filled` over the rules of
  unit 31.
- **Rows.**
  - a6.11: `a6/p2/full.lus`.
  - a6.12: `a6/p2/filled.lus`.
  - a4.39: `a4/m2/in_hand.lus`.
  - Also the fault `a6/p2/defect_full_term.lus`.
- **From the library (#965).** `library/programs/full_without_array.lus`, `library/programs/full_by_the_type.lus`
  (a6.11, a6.12; chain 139, arc 723, linked_list). And a second fault: a
  `Filled` hole of a slice of a local array, which the checker accepts and
  the kernel refuses (LUS7001; examples/lanes 113):
  `library/programs/filled_slice_kernel.lus`.
- **From unit 13.** `a4/m2/paths.lus:10`, as the audit wrote it, needs a
  fact `FilledCells(cells)` found. `found_in_scope` in the kernel's
  `equality.rs` takes only propositions and ghost externals, so
  `contents::fact` never sees it. Its line stands in `tests/meetings/waits.txt`.
- **Library and model.** The `Full` and `Filled` lemmas as rules.
- **Needs.** Unit 31.
- **Size.** M, about 2,500 lines.

#### 33. Steps of an address

- **Subject.** `s3 f2` with `s1 f7`:
  - each kind of step gives its relation (`Same | Inside | Covers |
    Apart | Overlap | Doubt`), its cut and its mend;
  - the class of an address is read from the congruence closure;
  - `Field`, `Cut`, `Mend`, `Sized` and `Array` become one form of an
    operation the checker writes.
- **Compiler.**
  - `addresses.rs` (`Step`, `relation`, `class`).
  - `tokens.rs` `cut_down`, `mended_at` and `piece_at` become loops
    over steps.
  - `form.rs` and its matches in the kernel.
- **Rows.**
  - a6.20: `at_cell` and `at_offset` with the laws of a range of a
    range, as rules, read by a program over two cells.
  - Also phases 24d: an equation of two addresses with no local links
    their roots.
- **Library and model.** `at_cell` and `at_offset` and the range laws in
  `tests/std/memory.lus`.
- **Needs.** Units 26 and 31.
- **Size.** M, about 2,500 lines (`s3 f2`: `addresses.rs` doubles from
  200 lines, about 250 generalized in `tokens.rs`; `s1 f7` small to
  medium).

#### 34. Arrays by range and by cell

- **Subject.** Phases 24d's moves:
  - an access to an array is cut where a cell or a range is asked, and
    any number of pieces are mended in order of address;
  - the contents of the pieces are spelled as `memory.md` says;
  - tokens in the contents of accesses at any depth;
  - a content that is no constructor of `Content` is opened.
- **Compiler.** The range and cell steps of unit 33, with their moves as
  instances (`cut`, `mend`, `as_cell`, `as_array`, `spread`,
  `gather`).
- **Rows.**
  - a4.42: `a4/m2/array_cut.lus`.
  - a5.15: the range moves read by a program that cuts and mends.
  - a5.2: `a5/m2/candidates_deep_cell.lus`.
- **Library and model.** The range moves as instances in `memory.lus`
  and `tests/std`. A model row and lemma for each new `external`.
- **Needs.** Unit 33.
- **Size.** L, about 3,500 lines (phases 24d).

#### 35. The facts of tokens and apartness

- **Subject.** What the checker knows of its tokens:
  - the five facts are hypotheses of every hole;
  - `bounded`, `apart`, `agree`, `below_frozen` and `placed` are stated
    where their token comes in;
  - two addresses are apart by the laws of `memory.lus`;
  - a `Pointer` in hand is bounded.
- **Compiler.** The facts stated at the binding that brings a token in,
  read as hypotheses where a hole speaks of what they speak of.
- **Rows.**
  - a5.18: `a5/m2/checker_facts.lus`.
  - a6.21: two cells of one array apart.
  - a4.1: `a4/m2/address_bound.lus`.
- **From the library (#965).** `library/programs/allocations_apart.lus` (examples/files, widths,
  lanes, error): a frame local and a constant are two allocations.
- **Library and model.**
  - The roles of the facts.
  - The laws of apartness in `memory.lus`, proved in `model/`. They can
    be prepared ahead (section 3).
- **Needs.** Unit 34.
- **Size.** M, about 2,500 lines.

#### 36. Some-types

- **Subject.** A some-type in memory and in types:
  - `Pointer` over a some-type;
  - a cell of a some-type and its access;
  - `x.pointer` with the positional parameters left out;
  - the cut through a some-type;
  - views and their two moves;
  - the erased address of a full type;
  - the layout of a some-type.
- **Compiler.** `some.rs`, `cells.rs`, the views, and the layout's
  reading of a bare former as its some-type.
- **Rows.**
  - a1.27, a1.28: `a1/p2/some_pointer.lus`.
  - a4.5, a4.15, a4.21, a4.25: `a4/m2/some_type_cell.lus`.
  - a4.22, a4.23, a4.24: `a4/m2/views.lus`.
  - a7.21: `a7/m2/some_type_layout.lus`.
- **From the library (#965).** `library/programs/some_type_by_name.lus` (array_list, twelve lines),
  a second program of a1.27, a1.28 and a4.5.
- **Library and model.** None.
- **Needs.** Units 13 and 33.
- **Size.** L, about 3,000 lines.

#### 37. Records by their branch (done)

- **Subject.** A value of several constructors:
  - in the branch `.C` of a `match` on `v`, `v.f` names a field of `.C`;
  - its paths are counted in that branch;
  - a use as a whole replaces dependent fields one after another;
  - a record whose one constructor refines an index is cut and mended.
- **Compiler.** `records.rs` and the refinement in `rows.rs`.
- **Rows.**
  - a4.16, a4.17: `a4/m2/records_branch.lus`.
  - a4.18: `a4/m2/records_dependent.lus`.
  - a4.30: `a4/m2/index_record.lus`.
- **Library and model.** None.
- **Needs.** Unit 13.
- **Size.** M, about 2,000 lines.

#### 38. A variant in a cell

- **Subject.** Phases 24e:
  - where an access states `.C`, the cell is the record of `.C`, cut
    and mended with a shell that keeps the tag;
  - a `match` on an address;
  - a write with `.Uninitialized` fields starts `.D`;
  - a variant is shown full and moved out whole.
- **Compiler.** A cut at a constructor, as a step of unit 33. The tag
  through the walk. `rows.rs` for a scrutinee that is an address.
- **Rows.**
  - a4.26, a4.32, a4.33, a4.34, a4.35, a4.36: `a4/m2/variants.lus`.
  - a2.11: `a2/p2/match_address.lus`.
  - a5.17: `a5/m2/match_address.lus`.
  - a4.2 and the `whole_coin` half of a4.4: `a4/m2/full_variant.lus`.
- **From unit 37.** The mend owes the index equation where the fields fix
  an index that does not convert with the cell's, and casts the content
  along it (`memory.md`, An index). Today that is LUS2001:
  `type (n: Natural) { Holds(k: Natural): Self(k) }` in a cell of
  `Self(3)`, after `mutable at.k = m`.
- **From unit 14, once the text settles it (section 2).** A path to an
  erased field of a record in a cell can be read nowhere. Where nothing
  runs, no path goes through an address (LUS2011). Where code runs, the
  value is ghost. `memory.md` says such a path is a projection of the
  content. The rule on erased paths lets a projection of an access's
  content through, since it reads no memory. `cells::content_field`
  already has that branch, and nothing reaches it today.
- **Library and model.** None.
- **Needs.** Units 32, 33 and 37.
- **Size.** L, about 3,500 lines (phases 24e).

#### 39. Niches

- **Subject.** Layout:
  - one decoder of a layout node (`s3 f6`);
  - the niche of a field read by decided arithmetic from its ghost
    fields (`f != 0`, `f == c`, two bounds);
  - a tuple takes niches as a record does.
- **Compiler.** `layout.rs`, `rep.rs` and `valid.rs` read one decoder.
- **Rows.** a7.18: `a7/m2/niche.lus`.
- **Library and model.** None.
- **Needs.** Unit 4.
- **Size.** S, about 1,500 lines.

#### 40. Functions and lambdas

- **Subject.**
  - A function with no value takes the kind of the expected type.
  - `function () { }` with nothing expected has no value.
  - A lambda may mention a key.
  - A lambda for a tracked function type: its tokens are its binders,
    and its result is found at its end.
  - A lambda's environment `Kept` (1.15).
- **Compiler.** The lambda in `functions.rs`, its captures in
  `count.rs`, and the search inside a lambda.
- **Rows.**
  - a1.3: `a1/p2/function_no_value.lus`.
  - a2.1: `a2/p2/fn_no_binders.lus`.
  - a2.2: `a2/p2/fn_expected_kind.lus`.
  - a2.3: `a2/p2/fn_key_capture.lus`.
  - a2.4: `a2/p2/fn_tracked_lambda.lus`.
  - a2.5: `a2/p2/fn_environment.lus`.
  - a5.31: `a5/m2/kept.lus`.
- **From the library (#965).** Two programs:
  - a `match` in a tracked lambda on a token `Out(old)` is LUS2029 where
    it passes outside the lambda (arc 1178):
    `library/programs/tracked_lambda_match_on_indexed.lus`;
  - a lambda given as an entry waits for an unknown that a token of its
    statement fixes (`syntax.md`, `7dfe977`; arc 749, examples/flag 68):
    `library/programs/lambda_binder_from_token.lus`.
- **Library and model.** `make` of `trade.lus` and `create` of
  `invariant.lus` take the shape of 1.15. `spawn` takes it in unit 44.
- **Needs.** Units 16 and 19.
- **Size.** L, about 3,000 lines.

#### 41. Loops carry types

- **Subject.** 1.10 at a loop's head, by `s3 f5`:
  - the body is walked once with the parts as unknowns;
  - `meetings::differing` decides them over the summary;
  - a part a step waits on and that waits on that step is opened;
  - a token invariant found at the entry and each call;
  - a loop's exit where a field is a token whose index the loop opened.

  `loops.rs` splits into writes, labels and loops (`s3 f9`). The other
  items of phases 24g come with it: a token given back in a label's
  entry, and a token in a field of a carried local.
- **Compiler.** `loops.rs` `signature` and `join_in`, one reserved erased
  binder per part, and `meetings.rs` as it is.
- **Rows.**
  - a3.24, a3.25, a3.26, a3.27: `a3/p2/loop_tally.lus`.
  - a3.18: `a3/p2/token_invariant.lus`.
  - a2.13: `a2/p2/meet_loop_exit.lus`.
  - a3.29: `a3/p2/fill.lus`.
- **From unit 11.** `Dependents` in `loops.rs` uses the same
  prefix-of-scope test the hypotheses index used. It was left out of
  `Logs` because it holds no values. It goes with the split of
  `loops.rs`: it is read from the `Context` of frames, or kept in `Logs`
  if an attempt can change it.
- **From unit 12.**
  - Possible defect, untested: inside a loop, a plain binding `i = q`
    that shadows a written variable is passed at a call as the current
    value. `syntax.md`, Blocks, says a binding hides a name and does not
    write it. The unit writes the program first.
  - Not built: a call that comes back (`values.md`, `loop`, Where nothing
    runs; a3.23) inside a `tracked` function.
  - The kernel lets the next function rule claim a join point's binders,
    and decides which function is "the body awaited" by order. Unit 12
    fixed the instance (`read_back` in `writer/writes.rs` holds the
    awaited body). The awaited body becomes a value the rule is given,
    not a position, so a function written back cannot claim it.
- **From unit 12, by way of unit 22.** Where a call of a loop does not fit
  its telescope, its LUS2001 is blamed on the `.Zero` end of the `match`,
  not on the call: `tests/loops/telescope.lus`, `count` against `early`.
  The error comes from the check at the loop's exit. The types at the
  loop's head are decided by the meeting of its entry and its calls, so a
  bad call is accepted by whatever the meeting chose. Blaming the call
  needs the head decided from the entry and each call before they are
  checked, which is this unit's walk with the parts as unknowns. The
  mark turns with it.
- **From unit 37.** A `Telescope` is `Copy` but writes its frame in the
  region, so two copies given different values overwrite each other.
  Unit 37 met it once and built a second telescope. A telescope that
  cannot be copied rules it out.
- **Library and model.** None.
- **Needs.** Units 15, 16 and 28 (for `fill`).
- **Size.** L+, about 4,000 lines (`s3 f5`: "large, but it replaces the
  rounds").

#### 42. Logs and the trace

- **Subject.** 1.10's logs:
  - `#[log(index, operation, grows, unit = …, associative = …)]` with
    its lemmas checked;
  - a log carried at a meeting by taking the entry off its end;
  - the `did` of `Effects(append(did, done))` found;
  - a function writing a log stands where its entries are asked.
- **Compiler.** The log rule in `meetings.rs`, used by unit 15's
  meetings and unit 41's loops.
- **Rows.**
  - a1.20: `a1/p2/attribute_log.lus`.
  - a1.26: `a1/p2/written_log.lus`.
  - a2.18: `a2/p2/meet_log.lus`.
  - a2.19: `Effects` with its log.
  - a3.28: a loop over the `Effects`.
  - a5.44: `a5/m2/trace.lus`.
- **From unit 1.** `attributes::read` checks `log`'s place and arguments, then
  stops with LUS9004 (unit 2). This unit replaces that with the meaning,
  and checks the semantic half of the place: a former of class `tracked`.
  `Declared::Sort { class, .. }` already carries it.
- **Library and model.** `effects.lus` readable and copied into
  `tests/std`. `#[log]` on `Effects` and `ArrayList`.
- **Needs.** Unit 41.
- **Size.** M, about 2,500 lines.

#### 43. Measures for every definition

- **Subject.** 1.18:
  - every definition that calls itself, at the top level, erased, or in
    a cycle, gets an inferred measure where no list goes down;
  - the finished body is rewritten once to a fuel function;
  - LUS5005, with LUS5001 kept only for a name used other than as a
    call;
  - more candidates: a literal bound, a side that leaves by `.break()`,
    an untyped literal;
  - a measured loop on words computes where its measure is closed.
- **Compiler.** `termination.rs` tries the lists, then `measure.rs`
  reads the recorded calls of any definition. Cycles get one shared
  order.
- **Rows.**
  - a2.21: `a2/p2/term_measure.lus`.
  - a3.30: `a3/p2/top_level_measure.lus`.
  - a3.31: `a3/p2/measure_candidates.lus`.
  - a3.32: `a3/p2/measure_cycle.lus`.
  - a3.36, a3.57: `a3/p2/measured_word_loop_computes.lus`.
- **Library and model.** None.
- **Needs.** Unit 29 (words read through their view).
- **Size.** L, about 3,000 lines.
- **Risk.** Cycles (1.18: "the part Lean found hardest").

#### 44. Waits, part one: obligations, signals, the wait

- **Subject.** 1.14, rules 1 to 4:
  - `Obligations` and its split by `spawn`;
  - signals with levels;
  - a wait only on a signal below every level owed;
  - a turn that waits may give the next turn any measure below the
    measure of the call that entered the loop, in the order of its
    cycle. A loop entered from outside its cycle has no such bound. A
    signal no longer counts as owed for the rest of the turn;
  - a turn that waits is a call of its own loop's name from that loop's
    own body. A call of an outer loop's name from an inner loop or a
    lambda is an ordinary call of the cycle, and goes down;
  - `unbounded` entered only while owing nothing.
- **Compiler.**
  - A new `Measure` in `termination.rs`. The checker keeps the
    caller's measure as a ghost value (it already proves the entry
    measure below the caller's at the entry call) and compares each
    waiting turn against it.
  - The ranks the compiler claims are the cycle's place in the order of
    cycles, then the measure, then the position in the body. Every call
    and every `spawn` goes down in them.
  - `Below` is decided by the arithmetic. `Obligations` is of its thread
    (unit 20).
- **Rows.**
  - a2.20, a2.24, a3.33, a3.34, a5.32, a5.33, a5.34: programs over the
    new declarations: a lock, a join, a spin, a wait out of order.
- **From the model (#964).** A signal is named by the address of its flag.
  The program allocates the flag, then makes the signal with that
  pointer: the allocation is not inside the make. Set, observe, wait and
  a call name a signal by that location, with no counter and no extra
  word. `model/README.md` has one item per ghost operation, saying what
  the emitted code must make true.
  `language/concurrency.md`, Waits, does not state how a signal is
  represented. It says only that a turn observes a signal unset in its
  atomic step, so the text does not change. The declarations of
  `threads.lus` (`Signal` over the flag's `Pointer`) and their rows in
  `model/` carry it.
- **Library and model.**
  - `threads.lus`:
    - `Signal`, `SignalState`, `make_signal`, `set_signal` and `Below`
      are added;
    - `spawn` and `join` take `Obligations`;
    - `lock` is a fair lock by tickets, and `try_lock` is added;
    - `Blocking`, `May` and `Forever` go.
  - The model's rows and lemmas of each new `external`, and the
    `external` of the visibility of stores.
- **Needs.**
  - Units 20, 40 (`spawn`'s environment) and 43.
  - The sentence of the rule in `language/concurrency.md`, Waits, which
    #959 is writing. Until it lands, the text still says the signal
    counts as owed for the rest of the turn.
- **Size.** L+, about 3,500 lines with the library.
- **Risk.** The rule is proved over an abstract system of threads
  (`model/theories/waits/`, `no_fair_infinite_run`; `model/README.md`
  states it). The stage that ties it to the machine is still running
  (#964).

#### 45. Waits, part two: server loops and `main`

- **Subject.**
  - A loop with no measure is accepted where each turn's `did` holds an
    observable event, or makes a limit go down.
  - `Observable` is a role.
  - The tokens in scope in `main` from its first statement, and what it
    may leave at `}`.
- **Compiler.** The measure of observable events in `termination.rs`.
  `main` gets its tokens in the elaborator.
- **Rows.**
  - a3.35: a server loop, and a poll that only meets `.WouldBlock`.
  - a5.45: `Observable` declared.
  - a5.43: a `main` that uses its tokens and leaves owing.
- **Library and model.** The role `Observable` in `effects.lus`.
  `device.lus` and `effects.lus` check.
- **Needs.** Units 42 and 44.
- **Size.** M, about 2,000 lines.

#### 46. Static memory and the levels of the program

- **Subject.** `memory.static`:
  - a cell whose name is its address;
  - its access in scope in `main`;
  - `mutable name.dereference = e` of a top-level name;
  - the levels of a static cell's type are levels of the program, one
    table of the run, LUS2006 over the whole program.

  These are the static memory of phases 25 and the levels of phases 31.
- **Compiler.**
  - A static root of the place (unit 13).
  - The table of program levels in the run. The proposer raises the
    ranks, and the kernel checks each fact by lookup.
- **Rows.**
  - a3.55: `#[role(static)]`, with a program that writes a static cell.
  - a7.11: a static `List(Type)` cell read at two levels.
- **Library and model.** `#[role(static)]` on `static` in `memory.lus`
  and `tests/std`.
- **Needs.** Units 13, 17 and 45.
- **Size.** M, about 2,500 lines.

#### 47. Bytes

- **Subject.** Phases 24f's moves:
  - between a cell and its bytes (`as_bytes`, `as_full_bytes`,
    `as_value`, `as_uninitialized`);
  - a narrower cell by `retype`;
  - `copy_bytes` and `freeze_bytes`;
  - the checker's memory read through them;
  - no import for them.
- **Compiler.** The bytes step of unit 33, with its moves as instances.
- **Rows.**
  - a5.20, a4.47, a3.52, a6.28, a6.29: programs over the moves of
    `bytes.lus` once `tests/std/bytes.lus` holds them.
- **Library and model.** The moves over cells in `tests/std/bytes.lus`.
  A model row and lemma for each new `external`.
- **Needs.** Units 26, 31 and 33.
- **Size.** L, about 3,000 lines.

#### 48. The rest of `Valid`

- **Subject.**
  - A tag byte read from a `u8` of the scope, or one byte at a time.
  - An array in hand is a value.
  - `address_as` keeps the bound.
  - Bytes written out before a stretch of numbers are read at their
    place.
  - Also phases 24f: `rep` at `Unaligned(T)`, and
    `array_of_plain_is_plain`.
- **Compiler.** `valid.rs` and `rep.rs`.
- **Rows.**
  - a6.25, a6.26, a6.27, a6.31: `a6/p2/valid.lus`.
- **From the library (#965).** `rep(pack(x))` is `rep(x)` at every `T`,
  since `layout(Unaligned(T))` is `.Unaligned(layout(T))` (`memory.md`,
  `7dfe977`; bytes 2760): `library/programs/rep_of_pack.lus`.
- **Library and model.** None.
- **Needs.** Units 20, 32 and 47.
- **Size.** M, about 2,500 lines.

#### 49. Vectors

- **Subject.**
  - A list literal of `count(lanes)` items is a vector.
  - `[e; n]` with `n` the count is `splat(e)`.
  - A literal of closed items is one constant vector.
  - `Vector` has its row in the layout table.
  - LUS6015.
- **Compiler.** `literals.rs`, the layout table and the crossing check of
  unit 7.
- **Rows.**
  - a3.8, a3.39, a4.44: `a4/m2/vectors.lus`.
  - a7.20: the layout of a `Vector`.
  - a7.30, its LUS6015 half: a vector of another size given to C.
- **From unit 7.** LUS6015 is one more case of `Prototype::refusals` in
  `luminus_kernel/src/rules/crossing.rs`, which unit 7 built.
- **Library and model.** `simd.lus` readable, and copied into `tests/std`
  with `Aligned`.
- **Needs.** Units 25 and 39.
- **Size.** M, about 2,000 lines.

#### 50. The command

- **Subject.**
  - `luminus check --fix` in rounds.
  - `--target` and `std.target`.
  - A run has no root that `--root` does not give.
  - The net of phases 33: the kernel runs on each block the elaborator
    refuses for a rule, and the run fails where the kernel accepts.
- **Compiler.** `luminus_cli`.
- **Rows.**
  - a7.37: the command.
  - a5.37, its checker half: `a5/m2/target.lus`.
- **From unit 22.**
  - A sort with no site prints as `lowest tracked Type`, one line of
    `printer.rs`, now that unit 5 is on `main`.
  - A field read off a value whose type is not at hand prints by its
    number.
  - A `match` branch in `dump core` prints by the number of its
    constructor.
  - LUS2018 says "the type cannot have this mark" and names no class. One
    LUS2008 in `arc.lus` has an empty message.
  - LUS2001's row lists the ten or eleven sections that write it, and a
    diagnostic prints all of them. Whether a diagnostic names only the
    section where its error was found is a point of the text (section 2).
    This unit builds what the text decides.
- **From unit 17.** The meetings rewrite `under-proof` writes `Equal` by
  name, since the test tool reads a role only by spelling. Once the tool
  asks the run which declaration plays a role, the rewrite reads the role,
  and `tests/modules/roles/` may play `Equal` under another name.
- **Library and model.** `std.target`, written per target.
- **Needs.** Nothing structural.
- **Size.** S to M, about 2,000 lines with the net.

#### 51. The library is the root

- **Subject.** `library/` and `examples/` check, `tests/std` goes, and
  the runner's root is `library/`. Block 8 of phases is done.
- **Compiler.** What the library shows. Block 8 already names some:
  - `lexicographic_accessible` at `prelude.lus:1766`;
  - a decimal numeral read in the square of its digits;
  - the class of a `type` that holds itself at other value arguments;
  - `read_after` off the syntax;
  - the brand of a value against a rollback.
- **Rows.** a5.38: `luminus check --root std=library` on every file.
- **From unit 23.** `rounding.lus` and `examples/error.lus` were said never
  to end because a shared term was read once per occurrence. Unit 23 made
  it read once, but could not confirm they end, since the library does
  not check whole. The row: both end within the limit of a minute.
- **Library and model.** Whatever the library is found to owe.
- **Needs.** Every unit of stage 2.
- **Size.** M to L, unknown, about 3 hours. Weak: it is what is left
  when everything else passes.

### Stage 3: fast checking with the cache

This stage and the next start only with the user's approval.

These units close no row of the maps. `cache.md` is the user's ask, and
phases 31 and 32 hold what was measured. The design stays a hypothesis
each unit researches before it builds.

#### 52. Conversion as one run of the machine

- **Subject.** Phases 32, last items:
  - conversion is not a work list, so a value nested through a field
    that is not its last costs a frame of the thread per level;
  - a recursion opened one call at a time keeps each argument until the
    check ends. Halving 2 to the 4,000 holds more than a megabyte.
- **Rows.**
  - A value nested 100,000 deep through its first field, compared with
    itself.
  - The halving, in bounded memory.
- **Needs.** Nothing.
- **Size.** M, about 2,500 lines. No review measured it.

#### 53. The order of work of a run (done)

- **Subject.** Phases 31, first items:
  - a queue of the modules whose imports are done, in place of a wave
    per height;
  - a module's place in the run is not its number;
  - a checked module stands beside the programs of a test run
    (`Kernel::beside`), so `tests/std` is checked once for each set of
    limits and not 3,500 times.
- **Rows.** The suite runs with each module of `std` checked once per
  set of limits in a run, and a chain of modules pays no start of
  threads per link.
- **Needs.** Nothing.
- **Size.** S, about 1,000 lines.

#### 54. The records of a block, and the store

- **Subject.** Phases 31, the rest:
  - a queue of the blocks whose mentions are ready: a block waits on
    what it read, which its record states, and not on every block
    before it in its file;
  - a record holds what a block read (`Elaborated::reads`,
    `names_read`, the rules on the heads read, its levels) and the
    kernel's verdict, each kept by what was read;
  - blocks written to disk as their words;
  - early cutoff;
  - a record taken in place of `elaborate`.
- **From unit 7.** The C symbol of an `external` is kept beside the frozen block
  (`Elaborated::symbols`), not in it. A record holds the block, and the
  backend reads the block, so the symbol moves into the block here.
- **From unit 2.** `FreezeError::TooLarge` is still LUS9002, but it is a
  limit of the block format (fields of 24 bits), not a budget of the run,
  and no option raises it. Its code and wording wait on the text, which
  names only budgets (section 2). The format's limits are this unit's,
  since it writes blocks as their words.
- **From unit 17.** `Elaborated::roles_read` is recorded and read by
  nothing. The record of what a block depended on reads it beside
  `names_read`.
- **Rows.** A warm run of an unchanged program reads records and
  elaborates nothing. A change of one line redoes its block and its
  readers.
- **Needs.** Unit 53.
- **Size.** L, about 3,500 lines. The store may use SQLite, which is
  settled.

#### 55. Records of costly questions

- **Subject.** `cache.md`:
  - a question written with no names, keyed by a hash that ignores
    names;
  - a decided hole keyed by its goal, holding the facts its proof used;
  - the rule of cost, with counters per kind of question;
  - constants keyed by the structure of their closed term (phases 32).
- **From unit 6.** A `type` nothing binds that the kernel refuses is
  shown to it again by each module that writes it. Such a type is equal
  by its shape, so its verdict is a record keyed by that shape.
- **Rows.** A hole decided once serves a later hole with one hypothesis
  less. A renamed program redoes only its names.
- **Needs.** Unit 54.
- **Size.** L, about 3,500 lines. Weak: the design is still a hypothesis.

### Stage 4: code generation

`luminus_backend` is 24 lines. These units build it.
- How code is emitted is unit 56's decision, made by research. The
  choice is LLVM IR given to the system's tools, or an encoder of the
  compiler's own.
- The trusted list already names LLVM, for the re-reads of a spin loop.

#### 56. The slice of code

- **Subject.** From a checked program to a running one, for straight
  code:
  - erasure at each copy;
  - the copies of unit 10 lowered;
  - two copies that differ in a variable of the program are one;
  - two lambdas of one source lambda are one code;
  - `luminus build` and `run` with `--target`;
  - a runner of tests that run and print;
  - the backend's layout checked against the checker's (`s3 f6`).

  It also closes phases 27's last owed item: a field bound out of a
  value held `ghost` is known to be held so where code runs.
- **Rows.**
  - a7.17, a7.23.
  - a5.37, its build half.
  - A `main` that returns a status, run on both targets.
- **Needs.** Stages 1 and 2.
- **Size.** L+, about 4,000 lines. Weak: no precedent here.

#### 57. Control

- **Subject.** `compilation.md`, Control:
  - a `match` as a jump on the tag;
  - a statement that takes a value apart;
  - a call of a loop as a jump, with join points;
  - the order of a call that is no term.
- **Rows.** a7.25, with programs that run.
- **Needs.** Unit 56.
- **Size.** L, about 3,000 lines.

#### 58. Values and symbols

- **Subject.** `compilation.md`, Values and Symbols:
  - the value form of a `constant`;
  - a function value as a code address in the C convention;
  - the symbols of the program.
- **Rows.** a7.26, a7.27.
- **Needs.** Unit 57.
- **Size.** M, about 2,500 lines.

#### 59. The C boundary in code

- **Subject.**
  - The C calls.
  - The C prototype and the C types of declared types.
  - A function value as a C function pointer.
  - Variadic calls.
  - The linker.
  - The `external`s of a program as C symbols.
- **Rows.** a7.29 and a5.36, with programs that call `qsort` with a
  comparator, and `printf`.
- **Needs.** Unit 58.
- **Size.** L, about 3,000 lines.

#### 60. Instructions, the copies of traits, and the attributes of code

- **Subject.**
  - The backend's table of instructions, through which an operator
    stands as one instruction.
  - One copy per instance of a trait's function, with direct calls.
    `minimum` is one `min`.
  - What `inline`, `noinline` and `cold` do.
- **From unit 7.** Declarations under `std` are left out of the table of LUS6006 by
  the root they are under. The backend's table of instructions decides
  instead, by its own entry for the declaration.
- **Rows.** a5.25, a1.13, each seen in the code `luminus build` makes.
- **Needs.** Unit 59.
- **Size.** M, about 2,500 lines.

#### 61. Atomics, threads and the stack

- **Subject.**
  - The atomics of `compilation.md`: the C11 order of each instruction,
    and the fences.
  - `spawn` and `join` over the target's threads.
  - `alloca`, declared with its role and lowered.
- **Rows.**
  - a7.28.
  - a5.46: `alloca` declared in `memory.lus`, and a program that uses
    it.
- **Library and model.** `alloca` in `memory.lus` and `tests/std`, with
  its model row and lemma.
- **Needs.** Unit 60.
- **Size.** L, about 3,000 lines.

---

## What is shared

This is a map of who builds on what. It shows a session what exists, so
it does not write a second one beside it, and whom to tell when it
changes something others call. It gives no one the say over a file:
every part of the codebase is any unit's to change, at its cause, with
no leave asked. What a session owes is to say what it changed in
something others call (`scratchpad/foundation/units.md`). Paths are
under `compiler/crates/`. "Elab" is `luminus_elaborator/src/`, and
"kernel" is `luminus_kernel/src/rules/`.

### The shared mechanisms

| Mechanism | Where | Built by | Used or extended by |
|---|---|---|---|
| The codes, one table | `luminus_diagnostics/src/code.rs` | the phases before the plan | every unit with a new code (below) |
| The table of attributes: names, places, arguments | elab `attributes.rs` | 1 (done) | 2 `budget`, 3 `polarity`, 17 `role`, 19 `property` and `reaches`, 25 `instance`, 29 `unfold_closed`, 42 `log` |
| `not_built` (LUS9004 with its section) | elab `expression.rs` | 2 (done) | every unit that builds a form removes its call |
| `Limits` and the budgets of the run | kernel `run.rs` | 2 | 24 (splits), 43 (measures), 50 (options of the command) |
| `Context` (frames, `FunctionBody` hiding the loops around), `Unknowns` (trail), `Logs` (absorb, truncate) | elab `context.rs`, `unknowns.rs`, `logs.rs` | 11 (done), 12 (`FunctionBody`) | 13, 15, 16, 18 (the attempt's mark), 40, 41 |
| A label's entry taking a part from anywhere in its statement; what a part hands out (`read_after`, with the written names its types mention) | elab `loops.rs` (`label`, `read_after`) | 12 (done) | 15, 41 |
| A value taking its type where nothing is asked: a block's value and a `break`'s | elab `statements.rs` (`takes_its_type`) | 12 (done) | 15, 41 |
| `Run::bound_as`; `holds_bound` (a `Result`, not for a binding in front) | kernel `run.rs`, `typing.rs` | 12 (done) | 15, 41 |
| The table of shapes of a `type` nothing binds; `Elaborated::types` | elab `local.rs`, `elaboration.rs` (`shapes`), `names.rs` | 6 (done) | 6b, 55 (a verdict kept by shape) |
| The C prototype and what does not cross | kernel `crossing.rs` (`Prototype::refusals`), elab `crossing.rs` (symbols) | 7 (done) | 10 (at each copy), 49 (LUS6015), 54 (symbols in the block), 59, 60 |
| The walk of a type: decomposition, driver, memo, polarity | kernel `walk.rs` | 3 (done) | 4 (can be built), 9 (`HoldsChosen`), 19 and 20 (declared leaves), 39 (layout), 44 (`Obligations` of its thread) |
| The lowest level as a sort: `Form::Sort(Option<Class>, Option<Site>)`, no site being the lowest | `luminus_terms/src/form.rs` | 5 (done) | 21 (the content of an invariant), 44 |
| What a mark changes: `Check::marks_one`, `Check::mark_inside` | kernel | 5 (done) | 19, 20, 40 |
| `Obligation::Unchanged` and `Given::TrackedBinder` (a tracked function holds its binders as the fields of a value held `tracked`) | kernel `count.rs` | 5 (done) | 21, 40, 41 |
| The oracle's `Mark` mutant: a mark written only where it changes how the value is held | kernel oracle tests | 5 (done) | every unit that changes a class |
| `needs_tag`, with its own memo | kernel `matching.rs` | 3 | 4, 38 |
| What can be built, a property of the walk (never, waits, yes; `Property::either`): `Check::built`, `Check::constructors_built`, `Check::constructor_built`, `Check::alone` | kernel `built.rs`, `matching.rs` (`alone`) | 4 (done) | 10, 16, 37, 39 |
| A value taken apart in front of its statement, any constructor | elab `front.rs` (`taken_apart`) | 4 (done) | 16, 26, 34 |
| The one reader of entries, by place; LUS2058, LUS2059 and their fixes | elab `call.rs` | 8 (done) | 16 (binders the search fills), 25 (instance binders), 40 (lambdas) |
| Bringing an older program in line with the rule of entries | `scratchpad/foundation/fix_entries.py` (`tests/CLAUDE.md`) | 8 (done) | every unit that moves an audit program into `tests/` |
| A site read whole: `Read::of_site` gives `OfSite { path, mentioned }` | `luminus_terms`, kernel `level.rs` | 6b (done) | every reader of a site, the oracle's copy |
| The stack's limit bounds the stacks in use, reset with the budgets at each definition (`Check::within`) | `luminus_structures/src/stack.rs` | 6b (done) | 52 |
| The fields of a value by its constructor, read one way: `Check::fields_by_constructor`; a branch's field placed at its pattern (`Check::field_stands_at`) | kernel `typing.rs` | 37 (done) | 14, 36 (`cells.rs`, `places.rs`), 38 |
| A use of a refined local sent along its fields to the branch's field local | kernel `count.rs` (`used`, `through_refined`) | 37 (done) |
| Which fields of a record a write changes, one rule for the use whole and the mend | elab `pieces.rs` (`unwritten`) | 37 (done) | 38 | 19, 21, 40 |
| A constant as the root of a place (`places::Root::Constant`, `At::Constant`); every read takes its equation apart in one place (`places::known_read`); the field of a record in a cell (`cells::field`: `Field::Cell` or `Field::Content`) | elab `places.rs`, `cells.rs` | 14 (done) | 36, 38, 46, 47 |
| A `Frozen` at or above the address asked answers a request (`tokens::thawed`, through `addresses::relation`) | elab `tokens.rs` | 14 (done) | 16, 26, 33, 34 |
| `outer` typed as the record's address (`Known::Outer`, `Wrong::NotAFieldAddress`); `pack` and `unpack` known to the kernel (`Known::Packing`, `Run::packing`, which unit 23 folds into `Stating::Packing`); the frame of `Unaligned(R)`; the value form `AddressAtOffset` | kernel `known.rs`, `cells.rs`, `run.rs` | 14 (done) | 23, 47, 48 |
| What the checker computes and where: `Known::StaticAddress`, `Check::compiled_here`, `Check::computed_here`, `path_decided`, the walk's `HoldsChosen` | kernel `known.rs`, `count.rs`, `walk.rs` | 9 (done) | 9b, 10, 40, 46 |
| `Place { root, steps }`: a field, an index or `.dereference`, each step decided by its kind and the type it reaches; three consumers (read, write, `.pointer`) | elab `places.rs` | 13 (done) | 14, 26 (forgetting at an index), 36, 37, 38, 46 (a static root), 47 (bytes) |
| Which binders get a cell: decided once for every kind (statement locals, pattern and branch fields, function and lambda parameters), from the scoped walk of `blocks.rs` and the binder's type | elab `blocks.rs`, `places.rs` | 13 (done) | 14, 36, 37, 38, 46 |
| The walk over an expression, split by subject | elab `expression.rs` (operands), `statements.rs`, `functions.rs`, `signatures.rs`, `tuples.rs`, `constructors.rs`, `casts.rs` | 13 (done) | every unit that adds a form |
| An array value keeps how it was written, so it writes back as an array | kernel `value.rs`, `writer/quote.rs` | 13 (done) | 34, 49 |
| The registry of roles: `Role` (a closed enum with the name each role is written by), `Elaboration::role`, `role_in_work`, `Names::role_of`, `Roles` held by `Program`; the expected type of a role (17b) | elab `roles.rs`, `names.rs`, `definition.rs` (`state_role`) | 17 (done), 17b |
| The renames of unit 17, for a branch cut before it: `Name` → `Role`; the unknowns' `Role` → `Purpose`; `known_name`, `knows`, `equal_in_file` → `role_mention`, `role_in_scope`, `equal_of_role`; `pointer_home` → `operators::is_pointer`; `cells::library_in(.., home)` → `cells::role`; `Header::knows` → `Header::library`, with `Header::role_module` new | `scratchpad/foundation/unit-17-rename.py` | 17 (done) | every branch cut before step 2 | every unit that reads a member of the library: 18 to 21, 23, 25, 26, 31, 32, 35, 42 to 47 |
| The printer of core terms and `luminus dump core`; the `data` of a message and the test mark that reads it (`//~ ERROR LUS2001 expected="u32"`); `Run::fitted` and `Differ` (the two types a fit refused); `StuckAt::Call`; the test of one meaning per code | elab `printer.rs`, `luminus_diagnostics`, kernel `run.rs` | 22 (done) | every unit writes its messages through it |
| The driver of deciders: `Decider`, `Answer { Proved, Fails, NotMine, Waits }`, the table `decider(Role)` | elab `deciders.rs`, `unify.rs` (`settle`) | 18 | 19, 20, 24, 27, 30, 32, 48 |
| The one role of a number's operation: `Known::Operation { operation, of }`, in place of `Computed`, `Interpreted`, `FractionFunction` and `FractionOrder`; `Known::View` for the number of a fixed integer and `bits_of` | `luminus_terms/src/form.rs`, kernel `known.rs` | 23 (done) | 28, 29 (the views), 30, 43 |
| The one reader of numbers, `Reading::Linear` or `Reading::Whole`; `arithmetic.rs` keeps only the layers of a number. The rules of numbers are in `numbers.rs`, those of lists and arrays in `cells.rs` | kernel `reading.rs`, `arithmetic.rs`, `numbers.rs`, `cells.rs` | 23 (done) | 28, 29, 30, 31, 32 |
| What a block states it read: the one hook `Run::stated(Stating, block, member)` and `Check::stated_mention`, in place of six hooks and maps; `Stating::Packing` is unit 14's `packing` | kernel `run.rs`, `oracle/admit.rs` | 23 (done) | 10 (the named member made optional for `layout` and `replicate`), 17b, 29, 31, 47, 54 (what a block depended on) |
| The engine over the count's log, one analysis each | kernel `count.rs` (`replay`) | 21 | 12 (what may not end), 19 (LUS4028), 40 (captures), 44 |
| The table of instances, an operator as an instance's field | elab `operators.rs` | 25 | 26, 34, 47, 49 |
| Moves of a token as calls through traits | elab `tokens.rs` (`halved`, `joined`, `emptied`, `thawed`) | 26 | 34, 35, 47 |
| The search: candidates, fixed arguments, requests | elab `tokens.rs` (`read`) | 16, then 16b | 26, 33, 34, 35, 40, 41, 47 |
| Meetings: anti-unification at the ends of a block and a `match`, the read back over a variable; the destination of a block by its node (`loops::hand_on`, `ends_at`); a level of the writer (`loops::WriterLevel`) | elab `meetings.rs`, `paths.rs`, `loops.rs` | 15 | 41 (a loop's head), 42 (logs) |
| Rules with conditions; contents as lemmas matched by head | kernel `computation.rs`, `rules_in_force.rs`; elab `contents.rs` | 31 | 32, 33, 34, 47, 48 |
| Steps of an address: relation, cut, mend | elab `addresses.rs` (`Step`) | 33 | 34, 35, 38, 47 |
| The decoder of a layout node | kernel `layout.rs`, `rep.rs`; elab `valid.rs` | 39 | 36, 48, 49, 56 |
| The copies a program makes | a new pass (unit 10's plan names it) | 10 | 56 (lowers them) |
| Measures: lists, then an inferred measure, the turn that waits | elab `termination.rs`, `measure.rs` | 43 | 44, 45 |
| The runner's marks, `FixRound`, `tests/meetings/waits.txt` | `luminus_cli/tests/programs.rs` | the phases before the plan | every unit |
| The records of a block and the store | `luminus_cache`, `luminus_cli` | 54 | 55, 56 |

### The codes

All codes are in one table, `luminus_diagnostics/src/code.rs`. Its rows
are in the order of their numbers, by family (1xxx, 2xxx, ...). A unit
adds a new code as the last row of its family, with the next number of
that family. Then a collision shows by itself:
- two branches that each add one insert after the same row, and they
  conflict at the rebase;
- the second branch takes the next number;
- if two rows ever take one number, `Code` is an enum whose discriminant
  is the number, so the build fails (E0081).

The text can still collide: two units can each write "LUS2058" in
`language/` for two different errors, as happened. A test in
`luminus_diagnostics/tests/diagnostics.rs` holds each code to one
meaning. Every `LUSnnnn` the text writes stands in a section its row of
`code.rs` names, and a number the table lacks fails. Unit 22 adds this
test, since it already works on the messages and what each code shows.

### What each unit not yet started stands on and meets

"Stands on" is what it must use and not write again. "Meets" is the units
that change the same mechanism or the same large file:
- elab: `equality.rs`, `rows.rs`, `loops.rs`,
  `definition.rs`, `tokens.rs`, `unify.rs`;
- kernel: `typing.rs`, `count.rs`, `convert.rs`, `layout.rs`.

Unit 17's step 2 renames `Name` to `Role` across about 790 uses in 18
files of the elaborator. Every branch open while it lands rebases over
that rename, so it lands alone and early.

| Unit | Stands on | Meets |
|---|---|---|
| 22 printer | codes; `data` of a report | every unit, lightly, at its messages; 17 (the rename) |
| 4 rule 5 | the walk (3), `needs_tag` (3) | 3 (`walk.rs`); 37, 38 (`rows.rs`); 39 (`layout.rs`) |
| 5 marks, lowest | the walk (3) | 3; 2 (`convert.rs`) |
| 6b two faults | the table of shapes (6) | 17 (`definition.rs`) |
| 9 constants | `not_built` (2) | 30 (`literals.rs`) |
| 10 copies | constants (9), the C prototype (7), `Check::alone` (4) | 39 (`layout.rs`) |
| 12 loops | `Context`, `Logs` (11), places (13) | 13, 15, 41 (`loops.rs`); 21 (`count.rs`) |
| 14 rest of paths | places (13) | 36, 38, 46 (`places.rs`); 37 (the fields of a value by its constructor, in `cells.rs`, `places.rs`) |
| 15 meetings | `Context` (11) | 12, 41 (`loops.rs`); 42 (`meetings.rs`) |
| 16 the search | `Unknowns` (11), entries (8) | 8, 18 (`unify.rs`); 16b, 26, 33 (`tokens.rs`) |
| 16b any head | the search (16) | 26, 33, 34 (`tokens.rs`) |
| 17b roles' types | roles (17) | 31, 47, 48 (the lemmas that become rules or instances) |
| 18 deciders | roles (17), entries (8) | 8, 16, 28, 30 (`unify.rs`); 27, 28 (`equality.rs`) |
| 19 judgments I | the walk (3), roles, deciders (18), the engine (21), what a mark changes (5) | 20 (`walk.rs`, `definition.rs`); 37, 40 (`count.rs`) |
| 20 judgments II | as 19 | 19, 44 |
| 21 atomic regions | roles (17), the lowest sort (5) | 12, 19, 37, 40 (`count.rs`) |
| 23 numbers | roles (17) | 3, 33 (`form.rs`); 17 (`state_known`); `typing.rs` |
| 24 cases | deciders (18) | 30, 31 |
| 25 instances | the attribute table (1), roles, numbers (23) | 26, 49 (`operators.rs`) |
| 26 moves | instances (25), declared leaves (20), the search (16b) | 33, 34, 47 (`tokens.rs`) |
| 27 casts | deciders (18) | 28 (`equality.rs`); `casts.rs` |
| 28 shared equalities | deciders, numbers (23) | 27 (`equality.rs`); 18, 30 (`unify.rs`) |
| 29 views | numbers (23), the attribute table | 5, 52 (`convert.rs`) |
| 30 literals at keys | numbers, cases (24) | 28 (`unify.rs`); 9 (`literals.rs`) |
| 31 rules with conditions | roles, cases (24) | 32 (`contents.rs`) |
| 32 `Full`, `Filled` | rules (31), deciders | 31, 48 |
| 33 steps of an address | moves (26), rules (31) | 26, 34 (`tokens.rs`, `addresses.rs`); 23 (`form.rs`) |
| 34 arrays | steps (33), instances (25) | 35, 47 (`tokens.rs`) |
| 35 facts | arrays (34) | 34, 47 |
| 36 some-types | places (13), steps (33), the layout decoder (39) | 14, 38 (`places.rs`); 37 (the fields of a value by its constructor) |
| 37 records by branch | places (13), rule 5 (4): `Check::built` | 4, 38 (`rows.rs`) |
| 38 a variant in a cell | places, steps, `needs_tag`, `Full` (32), the fields of a value by its constructor and the cut of an index record (37) | 36, 37 (`rows.rs`, `places.rs`) |
| 39 niches | the walk (3), copies (10), `Check::constructors_built` (4) | 4, 10, 36, 49 (`layout.rs`) |
| 40 functions and lambdas | entries (8), the search (16b), judgments (19), the engine (21), `Given::TrackedBinder` (5) | `functions.rs`; 19, 21, 37 (`count.rs`) |
| 41 loops carry types | meetings (15), the search, `Logs` (11) | 12, 15 (`loops.rs`); 42 |
| 42 logs and the trace | meetings (15), the attribute table | 41 |
| 43 measures | views (29), `Limits` (2) | 44, 45 (`termination.rs`) |
| 44 waits I | the walk's property (20), measures (43), lambdas (40) | 43, 45 |
| 45 waits II | logs (42), waits I (44) | 44 |
| 46 static memory | places (13), roles (17) | 14 (`places.rs`) |
| 47 bytes | moves (26), steps (33), rules (31) | 34, 35 (`tokens.rs`); 48 |
| 48 the rest of `Valid` | the layout decoder (39), `Full` (32), bytes (47) | 47 |
| 49 vectors | instances (25), the layout decoder (39), the C prototype (7) | 39 |
| 50 the command | `Limits` (2), `FixRound` | none |
| 51 the library as root | everything | everything |
| 52 conversion | | 2 (`compare_equalities`), 5, 29 (`convert.rs`) |
| 54, 55 the cache | the copies (10), the table of shapes (6) | each other |
| 56 to 61 code | copies (10), the layout decoder (39), the C prototype (7), instances (25) | each the next |

### What may run side by side

The user wants four to five units at a time, and the language whole
before the cache and the code generation. So there are five lanes. Each
lane is a chain: a unit starts when the unit before it in its lane has
landed, and when its other needs have landed, named in brackets. Two
units in different lanes do not rewrite the same large file at the same
time. Where they meet, it is in a few lines. Done, and so out of the
lanes: 1 to 9, 11 to 14, 17, 22, 37 and 6b.

1. **Copies and cells:** 10 → 9b → 39 → 36 [33] → 38 [32, 33] → 49 [25]
2. **Meetings and the search:** 15 → 16 [18, 21] → 16b → 26 [20, 25] → 33 [31] → 34 → 35 → 47 → 48 [32]
3. **Decisions:** 18 → 24 → 27 → 28 [23] → 30 → 31 → 32 → 50
4. **The count:** 21 → 19 [18] → 20 → 40 [16b] → 41 [15, 28] → 42 → 45 [44]
5. **Numbers and roles:** 23 → 17b → 25 → 29 → 43 → 44 [20, 40] → 46 [45]

Then 51 alone, and the language is whole. The cache (52, 54, 55) and the
code (56 to 61) start only once the user approves them, and not before.
Until then every unit of stages 1 and 2 that can run, runs.

These must not run side by side, whatever the lanes say:
- 16 and 18, both in `unify.rs`. 18 started first, so 16 waits for it.
- 15 and 41, both in `loops.rs`.
- 16, 16b, 26, 33, 34, 35 and 47, all in `tokens.rs`.
- 16, 19, 21 and 40, all in `count.rs`. 21's engine comes before 19 and
  40 extend it, and before 16 moves the search's support out of
  `count.rs`.
- 10, 36 and 39, all in `layout.rs`.

This is the order units are launched in, not a limit on what a session
may touch.

Today 10, 15, 18, 21 and 23 run, one at the head of each lane.

### Where to start the research, by unit

`units.md` asks each plan to show, for each mechanism it adds, what
established projects or papers do, what was weighed, and the cost. Most
units start from the sources that `decisions.md` and the reviews (`s1`
to `s3`) cite beside their mechanism. Below is a place to start for each
unit not yet done. These are starting points, not answers.

| Unit | Where to look |
|---|---|
| 9b | Zig's `comptime`: which branches compile-time evaluation may take. Rust's const evaluation (the Miri engine). |
| 10 | rustc's monomorphization collector (`rustc_monomorphize::collector`). Zig's analysis per instance. |
| 15 | Anti-unification (Plotkin 1970, Reynolds 1970), as `meetings.rs` cites. |
| 16, 16b | VeriFast's matching of heap chunks and its auto-open. Viper and Silicon's heap chunks. Iris Proof Mode's framing. |
| 17b | Agda's `BUILTIN`, checked against an expected type. Lean's builtin attributes. |
| 18 | Lean's discrimination trees for dispatch by head. Agda's postponed problems, blocked on a meta (`s2 f3`). |
| 19, 20 | rustc's `structural_traits.rs` and its search graph, coinductive for auto traits (`s1 f1`). |
| 21 | `rustc_mir_dataflow`: one engine, an analysis each (`s1 f6`). |
| 23 | Rocq's `Register` and `Primitive`. The linear forms of `lia` (`s1 f3`). |
| 24 | Lean's `omega`, which refutes a negated disjunction whole. The `cases` and `split` tactics. |
| 25 | Rust's orphan rule and coherence. Lean's instance resolution by head. |
| 26 | Iris `Fractional` and `AsFractional` (`s3 f3`). |
| 27 | Lean's `▸` and Agda's `subst`. Observational type theory (Pujet and Tabareau), which the kernel follows. |
| 28 | Nelson–Oppen combination, as in Z3. Agda's injectivity analysis. |
| 29 | Rocq's `zify`: `InjTyp`, an injection with its range. |
| 30 | Rust's const generics with where-clauses, checked at the definition. |
| 31, 32 | Lean's `simp` with conditional lemmas and a discharger. Isabelle's simplifier. Dafny's sequence axioms (`s3 f4`). |
| 33, 34, 35 | VeriFast's array slices and auto-lemmas over offsets. Viper's quantified permissions (`s3 f2`). |
| 36 | Rust's unsized types and fat pointers. Σ-types and existential packages (Agda; Cyclone's existential types). |
| 38 | rustc MIR's `Downcast` projection and `SetDiscriminant`. RefinedC on tagged unions. |
| 39 | rustc's layout of niches (`rustc_abi`, `Scalar` valid ranges). |
| 40 | Closure conversion with an explicit environment. Rust's closure capture analysis and `FnOnce`. |
| 41 | Liquid Types (Rondon, Kawaguchi and Jhala, PLDI 2008). Kildall's dataflow (`s3 f5`). |
| 42 | Anti-unification modulo associativity and unit (Cerna and Kutsia 2020). |
| 43 | Lean's `GuessLex`. Size-change termination (Lee, Jones and Ben-Amram). |
| 44, 45 | Reinhard and Jacobs, *Ghost Signals* (CAV 2021). Jacobs, ISoLA 2020. `model/theories/waits/`. |
| 46 | The global universe-constraint graphs of Rocq and Lean, checked by lookup. |
| 47, 48 | CompCert's memory model (Leroy and Blazy). The validity invariants of RustBelt and Miri. RefinedC. |
| 49 | Rust's `std::simd`. LLVM vector types. |
| 50 | `rustfix` and `cargo fix`, which apply fixes in rounds. |
| 52 | Grégoire and Leroy, *A compiled implementation of strong reduction* (ICFP 2002). The Krivine machine. Lean 4's kernel `whnf`. |
| 54, 55 | salsa and rustc's red-green. *Build systems à la carte* (Mokhov, Mitchell and Peyton Jones). Hashing modulo alpha (Maziarz et al., PLDI 2021); `cache.md`. |
| 56 to 61 | Cranelift and `rustc_codegen_llvm`. The LLVM LangRef. The System V AMD64 and AAPCS64 calling conventions. The mapping of C11 atomics to hardware (Batty et al.). |

## 2. Rows that fit no unit, or that need a word

Every row of the maps is placed. Four groups need a word.

- **Rows with no program a test can read.** There are fourteen rows of a
  message:
  - a1.5, a1.31, a1.32, a1.33;
  - a3.45;
  - a5.11;
  - a6.8, a6.19, a6.34, a6.36, a6.38;
  - a7.32, a7.33, a7.34.

  `tests/CLAUDE.md` says tests read no message, so none can stand in
  `tests/` as the brief asks. Unit 22 gives the runner a mark on a field
  of a report's `data`. That is the one mechanism that makes them
  testable, and `errors.md` already says what each error shows as data.
  a1.5 is a test of `luminus_syntax` instead.
- **Rows whose program is a declaration of the library.** About forty,
  among them:
  - a2.9, a2.19, a2.22, a2.26;
  - a3.1, a3.9, a3.28, a3.33 to a3.35, a3.52, a3.55;
  - a4.27, a4.28, a4.40, a4.41;
  - a5.12 to a5.16, a5.18, a5.20, a5.29, a5.32 to a5.34, a5.45;
  - a6.5, a6.9, a6.20, a6.21, a6.28, a6.29, a6.35;
  - a7.11, a7.13.

  The unit that closes each one writes a program that reads the
  declaration. Section 1 names it where the map did not.
- **Rows of code generation.** a1.13, a5.25, a5.36, a7.17, a7.23 and
  a7.25 to a7.29. Their programs are tests that run, which exist only
  once unit 56 builds a runner of them.
- **a7.40.** Its program, `a7/m2/variadic.lus`, is built by unit 7. So
  unit 2 marks LUS9004 on a probe of a form still unbuilt, and that
  probe moves as forms are built. The last form built retires it. After
  that, LUS9004 has no program, which is right: nothing is left unbuilt.

**Items that no map names but that are owed.** Each is placed:
- **From the reviews:**
  - `s3`'s two defects: units 13 and 16;
  - `s1 f5`: unit 20;
  - `s1 f7`: unit 33;
  - `s2 f5`: unit 13;
  - `s2 f7`: unit 11;
  - `s3 f6`: unit 39;
  - `s3 f7`: unit 26;
  - `s3 f9`: unit 41.
- **From phases.md:**
  - 24d's items: units 33 to 35;
  - 24e: unit 38;
  - 24f: units 47 and 48;
  - 24g: units 15 and 41;
  - 25: units 3, 4, 42, 46 and 50;
  - 27: units 9, 10 and 56;
  - 31 and 32: units 46 and 52 to 55;
  - 33: units 22 and 50;
  - block 8: unit 51.
- **From #965, the library as the root**
  (`scratchpad/foundation/audit/library/findings.md`). Each cause is
  placed: unit 16b, and programs or rows in units 3, 5, 8, 9, 10, 14, 15,
  18, 23, 27 to 30, 32, 35, 36, 40 and 48. Two causes are not minimized:
  - the conversion of a chain against a lambda's expected type (logical
    2147);
  - LUS4021 at a tracked call whose proposition hole is decided (memory
    1927, 1951).

  Small programs of the same shapes pass, so neither has a unit. Unit 51
  meets them if no earlier unit removes them, and the printer of unit 22
  is what makes them cheap to minimize.
- **One placement that could move.** The net of unit 50 finds valid
  programs the elaborator refuses. It is placed where phases.md had it.
  If stage 1 shows such refusals, it is worth more early.

**What the text does not settle**, raised by a5 and a4. Section 3 lists
these fixes. Each must land before the unit named:
- what a fixed part leaves, `p - q`, where a `Part` has no `-` (unit 16);
- the code of the mend's second rule, a4.29 (unit 16);
- the code of coherence, a5.23 (unit 25);
- which code a failed memory order is, LUS3001 or decided equality's
  (unit 21).

From #965, settled in the text at `7dfe977` (decisions 2.3), each cited
in its unit: the head of a request and an argument open in part (16b), a
lambda that waits on its statement's tokens (40), `rep(pack(x))` (48),
LUS2053 (18), and `give().made` (15). A term read twice is no rule but a
cost of `reading.rs` (23). `library.md`, `main`, lists no `Blocking`,
which the library expects: unit 44 replaces `Blocking`.

From unit 9: whether an or-pattern that covers every constructor is a
branch on a value of the program, which `values.md`, Keys, refuses with
LUS2034 under a checker call (unit 9b).

From unit 14: whether a path to an erased field of a record in a cell
reads, where nothing runs, as a projection of the access's content
(`memory.md` says it is one; the rule on erased paths refuses it)
(unit 38).

From unit 22: whether a code's row names every section that writes it,
and a diagnostic prints them all, as today (ten for LUS2001), or a
diagnostic names only the section where its error was found (unit 50).

From unit 2: what code a limit of the block format gives
(`FreezeError::TooLarge`, today LUS9002), since `errors.md`, Limits,
names only budgets of the run (unit 54).

---

## 3. What may be built beside the main line

These touch the model, the library or the text, not `compiler/`. A
session may build them while the main line runs. The cores are shared,
but none of these builds the compiler.

- **The text (`language/`).**
  - The four points above, each before its unit.
  - The import line of the `fill` example in `values.md`: `(Pointer,
    Access) = std.memory;` (a3, defects).
  - None of these needs a program; each is a sentence and its argument.
- **The library.**
  - Put `examples/` in the order of the declaration, with its entries
    named where the callee runs, before unit 8, as `7e0868d` did for
    `library/`. A name at its place is read the same today, so this is
    safe ahead.
  - Find what keeps `logical.lus`, `memory.lus`, `atomic.lus`,
    `threads.lus` and `device.lus` from checking with the library root,
    and fix what is a defect of the library (a5.38). What is a defect of
    the compiler stays with its unit.
  - Write `threads.lus` in the shape of 1.14 (signals, the lock by
    tickets) before unit 44. It cannot check until unit 44, but its
    text and its model rows can be ready.
- **The model.**
  - **The polarities unit 3 declares**, as lemmas proved on the Mac:
    `Trade` monotone in the sides it is positive or negative in, and
    `Pointer(T)` depending on `T` only through its size. `Array`'s
    `strict` binder is owed too. The lemma for `Trade`'s `Get` was false
    as stated. #964 proved what holds, and unit 4 refuses `Self` under
    a `positive` argument (LUS5004).
  - **The rule of a turn that waits** (1.14). Its first stage stands:
    `waits/termination.v` proves it over an abstract system of threads,
    in the fixed form unit 44 builds, and `waits/counterexample.v` shows
    that the turn with no bound does not end. The stage that ties it to
    the machine is running (#964), before unit 44.
  - The lemma of `text_frozen` with no premise, for unit 9.
  - The laws of apartness of `memory.lus`, for unit 35.
  - The lemmas of the signals and of the visibility of stores, for
    unit 44.
  - The lemma of `alloca`, for unit 61.
  - Each lemma lands in the commit of its unit, since the hook refuses a
    new `external` without its row. It can be proved ahead and held on a
    branch.

---

## 4. The total, and where the estimate is weakest

| Stage | Units | Hours |
|---|---|---|
| 1. Defects | 20 (1 to 16, 6b, 9b, 16b, and 22) | about 51 |
| 2. The checker whole | 35 (17 to 51 with 17b, less 22) | about 96 |
| 3. The cache | 4 (52 to 55) | about 12 |
| 4. Code generation | 6 (56 to 61) | about 18 |
| **Total** | **65** | **about 177** |

The hours are session time on the main line, a third of it in builds and
tests. They do not count the coordinator's reading of plans and reports.
At one session at a time, that is about 21 working days of 8 hours, or
about 7 days around the clock.

**Where the estimate is weakest, most uncertain first.**
1. **Code generation (units 56 to 61).** Nothing exists, no session has
   built a backend here, and the choice of how code is emitted is still
   open. Each size is a guess at the scale of a phase.
2. **The cache (units 52 to 55).** The design is a hypothesis to be
   researched. Units 54 and 55 could each turn out to be two.
3. **The library as the root (unit 51).** It is whatever remains, which
   is unknown until stage 2 is done.
4. **Waits (unit 44).** The rule is proved over an abstract system, and
   its tie to the machine is still running. The library's threads change
   with it.
5. **The two L+ units: loops carry types (41), the slice of code (56).**
   Each is at the edge of a session. Roles was the third, and its cut was
   taken: 17 and 17b.
6. **Rows judged by reading.** Some maps judged a row "whole by reading".
   Some of these may prove `part` once a neighbor is built. a6's map
   notes that the leaves of judgments are refused by the text and
   accepted by the compiler only because the library lags. Such a row
   joins the unit of its mechanism and makes it grow.

---

## 5. For the user: the plan in a page

The compiler checks about two thirds of the language today. What is left
comes in 65 pieces of work. Each is about one session of two to three
and a half hours, and has a fixed list of rules it must make true.

**Stage 1: fix what is wrong (20 pieces, about 51 hours).**
- First the compiler stops accepting wrong programs, and stops crashing.
- The worst defect is a soundness hole: an `external` type former counts
  as positive, so `Bad = ghost type { Make(n: Neg(Self)) }` proves
  `Empty` from nothing.
- Third in line is a printer of terms, so errors show what differs.
  The sessions that checked the library lost most of their time to
  messages that showed nothing.
- Some fixes also bring the structure they need:
  - one walk over a type, in place of seven;
  - one notion of a path in memory;
  - the elaborator's state split by how long it lives.
- **When done:** no known wrong program passes and no known program
  crashes. "Not built yet" gets its own code, LUS9004, so any LUS9003
  left is a real bug.

**Stage 2: check the whole language (35 pieces, about 96 hours).**
- The library declares what the compiler reads, in place of the compiler
  knowing names:
  - roles;
  - instances;
  - the moves of tokens;
  - the properties of formers;
  - rules with conditions.
- Then the rest of the language:
  - proofs closing with `_` by cases and contradiction;
  - casts along any function;
  - arrays cut by range;
  - variants in a cell;
  - loops that carry history;
  - measures inferred for every recursion;
  - waits proved to end;
  - bytes and vectors;
  - error messages that print the terms.
- Three wrong acceptances wait here for the mechanism that owns them,
  placed first in the stage: a `Mask` stored, a read inside an atomic
  region, and a lambda capturing a fact of a thread.
- **When done:** every rule of `language/` is checked. The library
  itself is the root of the tests, and `tests/std` is gone.

**Stage 3: check fast (4 pieces, about 12 hours, the least certain
estimate after stage 4).**
- Work is done in the order its inputs are ready.
- A checked module is shared across the test run.
- What a block computed is kept, keyed by its shape, not its names.
- **When done:** a warm run of an unchanged program does almost
  nothing, and a one-line change redoes only what read it.

**Stage 4: make code (6 pieces, about 18 hours, the least certain
estimate).**
- First a slice from a checked program to a running one. Then:
  - control flow;
  - values;
  - the C boundary;
  - the instructions;
  - atomics and threads.
- **When done:** `luminus build` and `run` work on arm64 and x86-64, and
  the tests run programs, not only check them.

**Beside the main line**, with no compiler work:
- **The model.** The rule of a turn that waits is proved over an
  abstract system. Tying it to the machine is running, before piece 44.
  Also prove the lemmas of the `external`s the pieces add.
- **The library.** It is already in the order piece 8 requires; the
  examples follow. Then find why five library files do not check.
- **The text.** Settle the few small points it still leaves open, each
  before the piece that needs it.

**Total:** about 177 hours of sessions, about a week around the clock
with one session at a time.
