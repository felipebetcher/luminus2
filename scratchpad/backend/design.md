# The backend: research and design

The part that makes machine code from an `Admitted` block. Nothing of it
is built yet. This document is to be read whole and decided from.

## Bottom line

- **The old backend.** Nothing of it is copied or ported; it is evidence
  only. The lowering read the old core terms and repeated rules the new
  compiler holds once (erasure, instances, layout): 67 of its fixes went
  there. The code form gets a design of its own (B.5 of
  `scratchpad/plan.md`), and the LLVM emitter, the C ABI and the driver
  of `clang` are written here, each read against what `clang` does.
- **The layout.** One, the rules' `layout(T)`, read from the erased
  copies, and checked against `clang`'s `offsetof` and `sizeof`.
- **How LLVM is reached.** The backend writes LLVM IR as text and hands it
  to `clang -O2`, which optimizes, assembles and links. The compiler links
  no LLVM library. This machine needs nothing more: `/usr/bin/clang` is
  Apple LLVM 21. It reads the IR syntax that LLVM 21 added, and it builds
  objects for both targets. Nothing was installed.
- **Is text IR a hack?** No. It is LLVM's own documented form, and GHC and
  MLton ship backends on it. GHC supports LLVM 13 to 23 with one printer.
  Its cost is real but small: LLVM promises no compatibility for the text
  across versions, and it promises it for bitcode. So the supported
  `clang` is a range, checked by a test. If the text ever costs too much,
  the same emitter can write bitcode instead, as Zig does, and still link
  no LLVM.
- **A second way to generate code** is opened by the backend's own form,
  not by the choice of text. The code form (below) is what an LLVM, C or
  Cranelift emitter reads. rustc is built the same way: its MIR goes
  through one layer of traits to LLVM, GCC or Cranelift.
- **The forms on the way.** The `Admitted` blocks; the **erased copies**
  of a build, written by the rules' walk of copies; the **code form**, a
  graph of blocks with parameters over scalars, made by the backend;
  LLVM text; then `clang`.
- **As fast as C.** Shown here for `binary_search.lus` by a prototype in
  IR written by hand. Lowered straight, it retires 1.46 times the
  instructions of the same search in C. Two rules of the lowering bring
  it to 1.00. The facts of the proofs change nothing in this program. In
  the old benchmarks they made four programs faster than C, and one 8.2
  times faster than the same program without them.
- **What the checker owes.** A build from the command line. The copies a
  build makes, kept as the erased copies: today the walk of copies checks
  them and throws them away. One copy for each instance (`failing.md`, E4). What
  a scalar is in the machine, which the rules' `Layout` does not say. Later,
  the facts of accesses that `noalias` needs.
- **The moves.** Six. Move 1 is about 4,000 to 5,000 lines in the rules
  and the command; moves 2 to 6 are not sized until the code form's
  design (B.5). The first program,
  `hello.lus`, runs at the end of move 2. `binary_search.lus` runs at the
  end of move 3, and runs as fast as its C at the end of move 4.

## 1. The old backend

Read: `/Users/me/dev/luminus/compiler/crates/lus_backend`, its `src/`
and `tests/`, `docs/compiler.md` sections 1 and 3.6 to 3.8,
`bench/RESULTS.md`, `bench/run.sh`, and its git log by area.

### What it is

87,028 lines with its tests, of which 33,466 are tests. The source by
part:

| Part | Lines | What it reads | Commits | Fixes |
|---|--:|---|--:|--:|
| `lower` (lowering from the core) | 23,555 | `lus_term`, `lus_kernel` (the old core and its evaluation) | 325 | 67 |
| `rir` (runtime IR, with `verify`, `parse`, `print`, `build`, `interp`) | 16,976 | itself, `layout` | 89 | 15 |
| `llvm` (the emitter of LLVM text) | 8,882 | `rir`, `layout`, `abi` | 69 | 10 |
| `abi` (the C ABI of two targets) | 1,691 | `rir`, `layout` | 22 | 3 |
| `layout` | 1,553 | `rir` | 30 | 5 |
| `driver` (the call of `clang`) | 894 | `llvm`, `layout` | 12 | 1 |

The imports were counted with `grep` over `use` lines. Only `lower`
names a crate outside the backend. Commits and fixes come from
`git log --oneline -- PATH` and the subjects that start with `fix`. A
commit may touch several parts: the five parts under the lowering took 23
distinct fixes, and 9 of those changed the lowering too. Of the 15 fixes
of `rir`, three are of its text form (a long line, a long string, a long
constant) and two of the verifier.

The pipeline (`docs/compiler.md` 3): the kernel's yes, then `lower`
writes the runtime IR directly from the core, with no form between. Five
passes follow: `elide`, `forward`, `inline`, `facts`, and the
verifier. Then `llvm` writes one module of text, and `driver` runs
`clang -O2 -Wno-override-module -ffp-contract=off`. The runtime IR is
"first order, monomorphic, SSA with block parameters". A record is its
leaves, so taking a record apart costs nothing.

It has a text form, a parser and an interpreter so that a test can
write a program with no checker, which the old project needed because
the lowering came late (`docs/compiler.md` 3.6). The interpreter's
strict mode traps where a fact is false: `nuw` and `nsw`, `inbounds`,
alignment, a power of two, `unreachable`.

### Where the fixes went

The subjects of the 67 fixes of `lower` read as the old core read
through a second copy of a rule: "read a key that is a constant as its
name unfolds", "two types conversion cannot compare in its limits are
two keys", "a match on an erased value of one constructor is no
instruction", "a field of a former into tracked Type has no bytes at any
instance", "the judge tells a some-type by the name of its value". The
lowering had its own erasure (`lower/erase`, 1,413 lines, 15 fixes), its
own instance keys (`lower/types`, `lower/instance`), its own replay of
index unification (`lower/trace`) and its own leaves of a type
(`lower/leaves`, 2,463 lines, 11 fixes). Each is a rule the new compiler
holds once: classes (`luminus_rules`, `class.rs`), copies (`copies.rs`)
and layout (`luminus_rules_layout`). The fixes of `llvm`, `abi` and
`layout` are about the target: "hold the tag beside fields as a word",
"a float in a variant in memory moves as a float", "a vector is aligned
to its size up to 16 bytes", "order a read of a sequential cell after
earlier loads on arm64".

### What carries over

- **Write again: the lowering.** Its input is gone. It reads `lus_term`
  terms through `lus_kernel` evaluation, and the new compiler has neither.
  Four of its parts are rules the new compiler already holds (above). What
  is left of it, the walk of a body into blocks, is written again over the
  erased copies (section 3). Its rules are worth reading as a list of the
  cases met: a loop meets its back edges in one block, a tail call inside
  a cycle is a jump, a value of more than 4,096 leaves is held in a slot.
- **Nothing else is copied or ported.** The rest of the old backend is
  evidence, read for the cases it met and the faults it fixed, and
  nothing of its code is taken. The new backend's parts are designed and
  written here:
  - **The code form** gets its own design (B.5). The old runtime IR is
    one answer to read beside MLton's SSA and Cranelift's blocks.
  - **The LLVM emitter, the C ABI and the driver** are written here. Each
    is checked as the old ones were, against `clang`: an answer of the
    ABI against the `declare` line `clang -S -emit-llvm` writes, on both
    triples (the old `abi/mod.rs` header: "`clang` is the specification
    here").
  - **The layout is the rules' alone.** The rules' `layout(T)` is
    computed at every copy anyway (`copies.rs`: "a binder that runs ...
    has a layout"). The `Layout` of the prelude holds offsets, tags, the
    niche and its values (`library/prelude.lus`, `Layout`), so the
    backend reads it from the erased copies. A second layout in Rust
    would be a second copy of a rule. What finds a wrong layout is a
    comparison with the C compiler: for each type a C program can name,
    `offsetof` and `sizeof` printed through `clang`.
  - **The benchmarks** are written again in the new language, with
    their C beside them.

## 2. How LLVM is reached

### The ways, compared

| Way | Linked or installed | Across LLVM versions | Build speed | Debug info | Cross-compiling | Source |
|---|---|---|---|---|---|---|
| IR as text to `clang` | `clang` on the path; nothing linked | no promise for text; a supported range, held by tests | `clang` parses text; the optimizer dominates at `-O2` | metadata in the same text | `--target` of `clang` | read: GHC `CmmToLlvm`, MLton `llvm-codegen.fun`, the old `driver.rs`, LLVM Developer Policy |
| C API or a binding | libLLVM of one version, at the compiler's build (recalled: over 100 MB) | the C API is "best effort" | fastest: no text, no process | through the API | in process | read: Developer Policy, "C API Changes"; Zig issue 16270 ("150 MiB to 5 MiB") |
| Bitcode by our own code to `clang` | `clang` on the path; nothing linked | bitcode is read by every later LLVM ("since version 3.0") | no text to parse | metadata; on an upgrade, dropped and never miscompiled | `--target` | read: Zig `lib/std/zig/llvm/bitcode_writer.zig` and `src/codegen/llvm.zig` 940-1030; Developer Policy |
| Emitting C | a C compiler | C is stable | parse C, then the same LLVM | `#line` only | the C compiler's | read: Lean 4 `LCNF/EmitC.lean`, KaRaMeL `AstToCStar.ml`; Koka `Backend/C` listed |
| Cranelift | a Rust crate, linked | its own | fast, made for debug builds | its own | its targets | read: rustc `rustc_codegen_cranelift/src/num.rs` 160-164 and its README |
| QBE | a C program, about 17,000 lines here | its own | fast | little | amd64, arm64, rv64 | read: `qbe/doc/llvm.txt` |
| A backend of our own | nothing | ours | ours | ours | ours | recalled: the cost, years of a team |

What each cannot do that the language needs:

- **C cannot promise the tail calls of a cycle.** `compilation.md`,
  Control: a call in tail position to a definition of the enclosing cycle
  "is a jump, so such calls run in constant stack". Lean 4's C turns only a
  call of the function itself into `goto _start` (read:
  `LCNF/EmitC.lean`, `isTailCall`, `emitTailCall`). LLVM's `musttail`
  under `tailcc` needs neither the same prototype nor the same ABI
  attributes in caller and callee (read: LangRef, `call`, the `musttail`
  rules "if the calling convention is `swifttailcc` or `tailcc`"). clang's
  `musttail` in C asks for matching prototypes (recalled). The old compiler
  rejected C for this reason (read: `docs/compiler.md` 1).
- **C cannot say what the proofs prove.** An unsigned sum in C wraps, so
  C has no `nuw`. A C `enum` loaded from memory may hold any number, so a
  `switch` keeps a default. C has no `range` on a parameter. Section 4
  lists the facts.
- **Cranelift and QBE do not optimize to C's level.** Cranelift has no
  place for `nuw`: rustc's Cranelift backend lowers `AddUnchecked` to a
  plain `iadd` (read: `rustc_codegen_cranelift/src/num.rs` 162). QBE says
  it is "about the first 70%, not the last 30%" (read: `doc/llvm.txt`).
  Neither vectorizes (recalled for Cranelift).

### The decision

Text IR, given to `clang -O2`. The reasons:

1. It links nothing. `CLAUDE.md` asks for as few outside libraries as the
   work allows. The C API would make libLLVM a build dependency of the
   compiler, pinned to one version, and Zig, which has one, is removing
   it (read: issue 16270: "fully eliminate LLVM, Clang, and LLD
   libraries", for the build, the size and bugs).
2. It is proven at this scale. GHC writes text and supports LLVM 13 to
   23; each new LLVM was one line of `configure.ac` and a changelog entry
   (read: `configure.ac` 544-545, `changelog.d/llvm-22`, `llvm-23`). The
   old backend ran on it for its whole life and took 10 fixes in its
   emitter.
3. It can be read. "What you read is what runs" (README) holds down to
   the `.ll` file, which `luminus build --emit-ir` keeps.
4. Its one weakness has a known fix. Text has no compatibility promise;
   bitcode has (read: Developer Policy, "IR Backwards Compatibility": "The
   textual format is not backwards compatible ... The current LLVM version
   supports loading any bitcode since version 3.0"). If the text breaks
   with the LLVM versions too often, a bitcode writer reads the same
   emitter's data. Zig's writer of the bitstream is 431 lines; its
   records are spread over a builder of 15,172 lines that also prints the
   text (read). A writer for our subset is a few thousand lines, and is
   not written until the text costs more.

### What it costs to install and to keep working

- **Here (`arm64-apple`).** `/usr/bin/clang` is "Apple clang version
  21.0.0 (clang-2100.4.1.1)", "Apple LLVM version 21.0.0". It read a
  module with `captures(none)` (LLVM 21), `icmp samesign` (20), the
  `range` attribute and `getelementptr inbounds nuw` (19), text and
  bitcode alike (probed). Linking uses the system `ld`. There is no
  `llc` and no `opt`. The backend needs neither: `clang` takes a `.ll` and
  runs the same `-O2` pipeline as for C. **Nothing was installed.** The
  owner allowed Homebrew's LLVM for prototypes, but the prototype settled
  its question without `opt`.
- **`x86_64-linux`.** A Linux machine needs `clang` of LLVM 21 or later
  from its packages. `/usr/bin/clang` here builds an ELF object from the
  same IR (`--target=x86_64-unknown-linux-gnu`, probed). It does not link
  one: there is no Linux sysroot or linker here. Apple's clang has the
  AArch64, ARM and X86 targets only (it refused `riscv64`, probed). So a
  build for the other target stops at the object, as the old one did
  (`docs/compiler.md` 3.8).
- **Keeping it working.** The module states its triple and data layout
  from the backend's table of targets. A test builds one module that
  uses every attribute and instruction the emitter writes. A `clang` that
  refuses it is not supported, and the build says so at its first run.
  Apple numbers its LLVM its own way (the old driver warned and went on),
  so the test, not the number, decides. Debug information is metadata
  in the same text, with no promise across versions. Only bitcode has
  one: its metadata is dropped on an upgrade, never miscompiled
  (Developer Policy).
- **The C ABI is ours.** LLVM does not classify a struct that crosses to
  C; whoever emits LLVM does (read: `qbe/doc/llvm.txt`, "LLVM does NOT
  provide full C compatibility for you"; rustc's
  `rustc_target/src/callconv`, `aarch64.rs` 209 lines and `x86_64.rs`
  338; the old `abi/mod.rs` header). For our two targets that is a
  classification written here (the old `abi/` took 1,691 lines), checked
  against `clang`. Emitting
  C would get it free; it is the one thing C would give that LLVM does
  not.

### A second way of generating code

It hangs on the code form of section 3, not on how LLVM is reached. An
emitter reads the code form and writes one target language: LLVM text
first, then bitcode, C, or Cranelift for fast debug builds. rustc has
the same seam: MIR, then `rustc_codegen_ssa`, 31,212 lines of traits
and shared code, then `rustc_codegen_llvm` (32,267),
`rustc_codegen_gcc` (39,897) or `rustc_codegen_cranelift` (22,692)
(read: line counts of `reference/repos/rustc/compiler`). A C emitter
would put each cycle of tail calls in one C function with a `switch`,
since C promises no other jump between functions. That is the one
structural cost of C, and it is paid in that emitter alone.

## 3. The forms on the way

```
Admitted blocks            the terms, frozen; what the rules admitted
  | the rules' walk of the copies of a build    (luminus_rules, copies.rs)
erased copies              what runs, at each copy, with the rules' answers
  | lowering                                    (luminus_backend)
code form                  functions of blocks with parameters, over scalars
  | passes: a matched callee in place, copies of held blocks elided, the
  | facts of the whole program, the verifier
code form, verified
  | the LLVM emitter                            (luminus_backend)
LLVM module, text          one module of the target
  | clang -O2 [-target T] [-c]
object, then executable    clang drives the linker
```

### The erased copies

**What it is.** For each copy a build runs: the member, the value forms
of its instance binders as closed terms, and its body with only what
runs left in it. A sequence keeps its statements, a case its arms that
run, a join point its calls. In place of each type stands its layout
(the rules' `Layout`, as data) and what each scalar is in the machine.
Each call names the copy it calls, or the declared function with its C
prototype. Each constant is its value form.

**Who writes it.** The rules. The walk of copies (`luminus_rules`,
`copies.rs`) was meant to visit exactly this: "Only the parts that run
are walked ... At each node it asks what a copy owes". Read whole, it
does not: it skips a call that runs whose result is held at `tracked`,
and it walks fewer copies than a build needs ("The erased copies,
read"). At each node it finds
the class, the layout, the arm a key decides, and the prototype of a
declared function (`Crossed`). Today it keeps only what stopped a copy
(`CopiesWalked`), and the rest is dropped. The backend must not walk a
block again (`compiler/architecture.md`: "nothing walks a block
again"), and it holds no check. So the walk writes what it found. That
is the principle "whoever searches leaves evidence": the backend answers
by lookups. It is also where the old backend went wrong, by keeping a
second erasure.

**Why a form, and not a table beside the terms.** A frozen block holds
each structure once, shared by shape (`luminus_terms`, `share.rs`). So
one node may stand at two places whose variables have different types,
and a table of facts keyed by node would be wrong. A table read in walk
order would need two walks in lockstep, two copies of the rule of what
runs. A written form has neither problem. Idris 2 makes one too: its
`CompileExpr` replaces each erased argument by `CErased` (read:
`src/Compiler/CompileExpr.idr`, `eraseConArgs`). So does Lean 4: LCNF
has a `mono` phase before code (read: `LCNF/Passes.lean`, the phases
`base`, `mono` and `impure`).

**Where its type lives.** In a new crate of group base,
`luminus_copies`, which holds the data and nothing else. The rules
depend on it to write it, the backend to read it, and `luminus_cli`
hands it from one to the other. The backend then depends on base crates
alone, as today's table says.

**What it ends at.** A closed set: every copy reached from `main` and
from the symbols of the root module, each once, each with every answer
its lowering needs. Written only when the run is a build, so a check
pays nothing for it.

### The erased copies, read

Read whole at `214d903cd`: `luminus_rules/src/copies.rs`, its one
caller (`admission/ends.rs`, at the end of a block), the rule of demand
(`luminus_rules_use_count`, `replay/compiled.rs`, `demanded`) and the
rule of typing that logs a call as one that may demand a copy
(`luminus_rules_typing`, `forms/call.rs`, `chooses_at_compile_time`).
Counted with a probe, not landed, over `luminus build --root
std=library`:

| | `hello.lus` | `binary_search.lus` |
|---|---|---|
| blocks whose end walked copies | 2 | 3 |
| copies walked (found walked before) | 4 (0) | 13 (2) |
| nodes visited | 0 | 73 |
| layouts computed, kept as a yes | 0 | 23 |
| classes asked, kept nowhere | 0 | 82 |
| cases whose every arm is walked; decided by a value | 0; 0 | 3; 0 |
| declared functions crossed, kept for the run's verdict | 4 | 18 |
| calls compiled in the root module, without an instance binder | 2 of 6 | 9 of 26 |
| nodes of `main` visited | 0 | 0 |

Every node visited is in a copy of `binary_search` or of what it calls.
With every call that runs made to demand its copy (the probe forced
it), each program gained only copies of declared functions: here
`main` calls nothing else with a body. What no walk visits is `main`,
and, inside a copy, a call whose result is held at `tracked` (below).

**(a) The walk visits every node the lowering needs: no.** It fails
twice: inside a copy, and in which copies it walks.

Inside a copy, `walk_part` goes into every form, but it decides by the
class of a binder whether the value bound there is walked. A statement
`x = v` walks `v` only where `x` is held `linear` or `free`
(`copies/cases.rs`, `copy_sequence`, `Statement::Bind`), and an
argument is walked only where its binder is (`copies/walk.rs`,
`copy_call`). The text decides otherwise. `compilation.md`, first
paragraph: a binder held at `ghost` or `tracked` is erased, and "a call
of a total definition whose result has no byte and whose body reaches no
`external` is no code"; so a call that reaches an `external` is code
whatever its result is held at. Every effect is such a call: `puts`
gives back tokens, which `puts(text = "hi");` binds at `tracked`. A
probe, not landed, built this program:

```
(Effects, Event, puts) = std.effects;

say = function (T: free Type = _, value: T, done: List(Event) = _, effects: Effects(done) = _) -> (effects: Effects(_) = _) {
    puts(text = "hi");
};

main = function (effects: Effects(.Nil)) -> (effects: Effects(_) = _) {
    seven: u8 = 7;
    say(value = seven);
};
```

The copy `say(T = u8)` was walked, and the three values its sequence
binds were not, each a call: `thaw` and `freeze`, which are erased, and
`puts`, which runs. Its `puts` was crossed only because `say`'s own
block demanded that copy, its values not waiting on `T`. A call whose
instance values wait on `T`, bound so, is demanded by no one: its copy
is never walked, and its layouts and its crossing are never asked. The
probe did not go on to build a program the checker accepts for that
reason.

Which copies are walked is narrower than a build, three more ways:

1. `main` is no copy. A copy is demanded only by a call (`compiled.rs`,
   `demanded`), and `main` is never called (LUS2041).
2. A call of a definition with no instance binder is logged as no copy
   (`call.rs`: `chooses_at_compile_time`), and `demanded` returns none
   for it (`any`): its body is checked by its own block, and walked by
   no copy.
3. A definition that runs named as a value, not called, demands
   nothing (`walk_part`, `Form::Mention`): `spawn(worker)`, a function
   handed to C. Section 5 did not name this one.

These three are the rule of demand, and the build mode of section 5
answers them: in a build the walk starts at `main` at the end of its
block, which is checked after every block `main` reaches; a definition
with no instance binder is the copy whose every value is none, which
`walk_copy` already reads; and a definition named as a value is
demanded as a call of it would be. The first failure is not of that
kind.

**(b) Writing the erased form needs no second walk and no second rule of
what runs: no.** The walk holds a rule of what runs of its own, the
class of the binder, and it is not the text's (above), nor the count's:
the count marks where code is compiled by the path it stands on
(`luminus_rules_use_count`, `compiled_here`, `paths.here().compiled_code()`),
and it logged the call of `puts` in `say` as compiled. Writing the
erased form from this walk would write that second rule into the code.
The rest holds: each other answer is in hand at the node where the walk
makes it (the arm a known value takes, the callee and the copy it
demands, the prototype of a declared function); `has_layout` computes
the layout (`Laid`) and keeps that it exists, and `stuck_at` computes a
constant and keeps that it is not stuck, so a writer would keep them;
and each part would carry the index of the node it fills, in a flat
array, so the walk stays one loop over its stack.

What would make (a) and (b) hold: one rule of whether a part is code,
read by the count and by the walk, in place of the class of the binder
in the walk. The class of a binder then says only whether the binder has
a layout. Where that rule lives, and whether it is decided per copy
(the class of a type can change with the instance) or once for the
definition, is a design of the rules, and it changes what the walk
demands: a check may then walk copies it does not walk today, and stop
at some.

**(c) A check that is no build pays nothing: yes.** The walk runs at the
end of every block today, in a check as in a build, and it stays as it
is. What a build adds hangs on `main`: the rules decide `main`'s type
(`Check::main_fits`) only where the checker asks, and it asks only for
the `main` of the root module of a build (`luminus_checker_state`,
`main_of_build.rs`). The walk from `main`, the demand of every call
that runs, and the writing run inside that walk alone.

One cost to keep in sight. A copy is walked once in a check
(`walked_before`, over `Copies` of the check). A library generic that a
library block demands is walked at that block's end, and again from
`main` in a build, which writes it. And a copy that `main` and a symbol
of the root module both reach is walked once for each, until a build
keeps one set of the copies it walked.

### The code form

Its design is B.5 of `scratchpad/plan.md`, and is not made here. What
the lowering needs of it: first order, monomorphic, SSA with block
parameters. A value is its scalars: a record is its leaves, and a
variant is its tag and its leaves. A value of more than 4,096 leaves is
held in a slot and passed by its address (`luminus_backend` `lib.rs`).
Each function has its blocks; the first is its entry. MLton's SSA has
gotos with arguments (read: `mlton/ssa`, `mlton/backend/rssa.sig`
listed), Cranelift's blocks have parameters, and LLVM's phis are written
from them.

The lowering ends at a verified code form. A program the verifier
refuses is a fault of the compiler, LUS9003. These rules of the
lowering are from the prototype (section 4):

- **A turn of a loop ends in one block.** The calls of the loop and the
  ways out of its body meet there, with a flag of which, and from there
  either jump to the top or leave. This is the shape `clang` gives a C
  `while` whose body returns. It is the old backend's "meet in one block
  first, so the loop has one back edge" (`docs/compiler.md`, `lower/body`),
  extended to the exits.
- **A matched callee is put in place.** Take a call whose result only a
  `match` reads, of a small callee that is in no cycle and returns a
  constructor on each path. The callee's blocks stand at the call, and
  each return jumps to the arm of its constructor with its fields, so no
  tag is made. This is GHC's case of a known constructor and rustc's MIR
  inliner with jump threading (recalled). The old backend's
  `lower/inline` did it (read: `docs/compiler.md` 3.6). The library counts on it:
  `decide_order_of_fixed_integer` says "A `match` on the result runs
  them in this order, with no tag made between". The size bound changes
  speed, never meaning.

### LLVM text

The old emitter's rules hold (read: `docs/compiler.md` 3.7):

- Every function is `internal fastcc`, and `tailcc` where it is in a
  cycle. A tail call inside a cycle is `musttail`.
- `main` is the C `main`. A symbol is an entry with the C types of its
  prototype.
- A variant is SSA scalars, never an `alloca`, so no address of the
  caller's frame reaches a `musttail` callee (LangRef: the callee may not
  touch the caller's allocas).
- A function of a cycle with more than three result scalars writes them
  through an address it is given.
- The atomics and the arm64 barriers are as `lib.rs` says.
- A fact of a proof is written only where `--no-attributes` is off, in one
  place (`llvm::facts::proof_facts_written` in the old code).

## 4. As fast as C or faster

### What makes it so

1. The same optimizer as C. `clang -O2` runs one pipeline on C and on
   our text. What is left is the shape of the IR and what it says.
2. The shape of the IR. The prototype below measures how much shape alone
   decides: 46% more instructions, with nothing wrong in the code.
3. Nothing hidden. No collector, no reference counts, no bounds checks at
   runtime: the checker proved them (README).
4. Copies. Each key and `Type` binder is compiled per instance
   (`compilation.md`, Instances). So `decidable_order.decide` is a direct
   call that LLVM inlines, not a call through a record of functions.
5. Facts that C cannot write, from the proofs.

### The facts, and what they bought

| Proved by the checker | Told to LLVM | C can say it? | Measured in the old benchmarks |
|---|---|---|---|
| `Fits` of `fixed_integer_sum`, `difference`, `product`; the fits of `convert` | `add`/`sub`/`mul nuw` or `nsw`; `trunc nuw`/`nsw` | only `nsw`, of signed types | windows 0.81 of C, sieve 0.90 |
| `inside: i < n` of `index` | `getelementptr inbounds nuw` | yes: clang writes the same for `a[k]` (seen in `clang -emit-llvm` here) | nothing over C |
| rule 5: a constructor that cannot be built | `unreachable`; the default of a `switch` | only `__builtin_unreachable` by hand | kinds 0.46 |
| the tag holds `0 ..= n-1` (the niche of a tag) | `!range` on its load | no | (part of kinds) |
| a field's ghost fact bounds it (`compilation.md`, the niche) | `!range` on its load; `range` on a parameter | no | not measured |
| a parameter is a power of two | `llvm.assume(ctpop(x) == 1)` | by hand | buckets: 8.2 times faster with the fact than without; equal to C, which writes the mask by hand |
| `Pointer` is never null | `nonnull` | `__attribute__((nonnull))` by hand | not measured |
| a value that runs is initialized | `noundef` | clang writes it on parameters | none |
| the whole access to a parameter's cells from entry to exit | `noalias`, `dereferenceable(n)`; `readonly` for a part that only reads | `restrict`, by hand, unchecked | not measured; owed (section 5) |
| a definition ends, and so do its callees | `mustprogress willreturn` | `mustprogress` for loops only | not measured |
| an atomic's order | its order in LLVM, and the arm64 barriers | C11 | correctness, not speed |

Source: `bench/RESULTS.md` (read). Measured on 29/11/2026 at
`c39a57aaf`, x86_64 Linux, clang 21.1.8, valgrind's `cachegrind`. Over 17
programs, the geometric mean of Luminus over C in instructions was 0.94.
11 were equal, 4 had fewer instructions (kinds 0.46, windows 0.81, sieve
0.90, sort 0.99), and 2 had at most 2% more (fannkuch, trees).

`noalias` is the fact with a history. rustc turned it off for `&mut`
twice: first for an LLVM miscompilation (issues 31545 and 31681), then in
2018 (PR 54639, for issue 54462: a function inlined into an unrolled loop
kept its scopes, and LLVM concluded that pointers did not alias). It turned it back on for LLVM 12 and later (PR 82834,
Rust 1.54) (searched: the rust-lang PRs and issues 54878 and 45029). rustc
reads it off the type: `&mut T` with `T: Unpin`, and `&T` with no
`UnsafeCell`, are `noalias`, and never a return value (read:
`rustc_ty_utils/src/abi.rs`, `arg_attrs_for_rust_scalar`). The old
Luminus read it off the body instead, since a `Pointer` is a word that
may be made again from a number (`docs/compiler.md` 3.7: "Nothing is
read off the signature"). Both lessons hold: write it only where the
rules proved it, and keep `--no-attributes` and a test that runs each
program both ways.

### The prototype: `binary_search.lus`

Files in this folder:

- `binary_search_straight.ll`: the copy of `binary_search` at `u64`, as a
  straight lowering of the erased copy would write it: the loop in place,
  `decide` a call whose `Comparison` the `match` takes apart, every fact
  marked `FACT`.
- `binary_search_matched_in_place.ll`: the same with the matched callee
  put in place.
- `binary_search_one_end_of_turn.ll`: that, and each turn of the loop
  ending in one block.
- `binary_search_u64.c`: the same search in C, with the same order of
  comparisons. `examples/binary_search.c` (Rosetta Code) is `int` and
  closed, so a `u64` C is needed to compare like with like.
- `harness.c`: 2^20 sorted values and 2^22 keys, half of them present.
- `measure.sh`: builds each variant with and without its facts, checks
  that every build prints the same, and prints the instructions retired
  (median of five runs of `/usr/bin/time -l`) and the loop's assembly.

On this machine (arm64, Apple clang 21, `clang -O2`):

| Build | Instructions retired | Over C | Instructions in the loop |
|---|--:|--:|--:|
| C | 841,020,428 | 1.00 | 9 |
| straight | 1,227,585,834 | 1.46 | 11 to 16, with the tag made and tested |
| straight, no facts | 1,227,944,935 | 1.46 | the same |
| matched callee in place | 926,892,460 | 1.10 | 10 |
| the same, no facts | 926,869,828 | 1.10 | 10 |
| one end of a turn | 841,069,678 | 1.00 | 9, the same as C |
| the same, no facts | 840,856,613 | 1.00 | 9 |

What it shows:

- **Shape is what costs here.** Straight, LLVM inlines `decide` but keeps
  its result: it builds the tag of `Comparison` with `csel` and `csinc`,
  then compares it with 2 and with 1. With the callee in place, the tag is
  gone. What was left was one instruction: LLVM rotated the loop and kept
  the test `lower < upper` apart from `upper - lower`. With one end of a
  turn, it fuses them (`subs`, `b.ls`), as it does for the C.
- **The facts buy nothing here.** C's `a[k]` gets `inbounds nuw` too, and
  nothing in a binary search vectorizes. The facts pay where a loop
  vectorizes, a remainder becomes a mask, or a `switch` drops its default
  (the old benchmarks, above).
- **Other things tried changed nothing.** `nounwind mustprogress willreturn
  nofree nosync memory(argmem: read)`, `"target-cpu"="apple-m1"`, an index
  of 0 in place of `poison` for `.None`, and one back edge for the loop
  without the exit.
- The count is steady: five runs of the C build differ by under 0.1%.

### How it is measured here

In instructions retired, which the load of the machine does not move
(`CLAUDE.md`: "a time never is"):

- **arm64-apple:** `/usr/bin/time -l` prints "instructions retired" for
  any program, with no privilege (probed; `bench/run.sh` of the old
  project used it).
- **x86_64-linux:** `perf stat -e instructions:u`, or valgrind's
  `cachegrind --cache-sim=no` where there is no counter (the old
  `RESULTS.md`).

Each program with a C counterpart is built three ways: `luminus build`,
`luminus build --no-attributes`, and `clang -O2` on the C. The three must
print the same before anything is counted. The result is the ratio over
C, per program, with its geometric mean. A ratio over 1.00 is a finding,
and the loop's assembly explains it, as above. The programs: the
examples that have a `.c` (today `binary_search`), and the old `bench/`
written again.

## 5. What the checker's side owes the backend

1. **A build from the command line** (`failing.md` at `0d6e0ffa2`,
   B11). `luminus check` builds nothing: only the test runner calls
   `Sources::build`, for a program marked `//~ BUILD`
   (`luminus_cli/tests/runner/mod.rs` 563; `sources.rs` 478). So from the
   command line `main` is entered under no `Mask`, no `Obligations` and no
   access to static cells (`luminus_checker`, `root_module.rs` header).
   Seven examples say LUS4018 there: `arc_shared`, `counter`, `flag`,
   `halves`, `mutex_counter`, `register` and `seq_cell` (run here). The
   runner builds every example and owes none (`OWED` is empty), so they
   pass as builds. B11 puts the fix at 20 to 40 lines. The commands the
   backend needs are the ones `compilation.md` names, after the old
   compiler's (`docs/compiler.md` 3.9):
   - `luminus build [--root NAME=DIR]... [--target arm64-apple|x86_64-linux]
     [--no-attributes] [--emit-ir] [-l NAME] [-L DIR]... -o OUT FILE
     [INPUT]...`: checks FILE as the root of a build, then makes OUT.
     `INPUT` are C files, objects and static libraries, in order
     (`compilation.md`, Declared functions).
   - `luminus run [--root NAME=DIR]... [-l NAME] [-L DIR]... FILE
     [INPUT]...`: the same, then runs it, with its exit status.
   - `luminus dump copies FILE` and `luminus dump code FILE`: the erased
     copies and the code form, for reading and for tests.
   Before there is any code, `luminus build` is B11's fix: it checks FILE
   as a build and says that no code is made yet.
2. **The erased copies of a build** (section 3). Three changes to the
   walk of copies. It runs from `main` and the symbols when the run is a
   build. It follows every call that runs: today it demands a copy only
   for "a call of a definition with instance binders" (`copies.rs`
   header), so a call of a function with none is not walked from `main`.
   And it writes what it finds.
3. **One copy for each instance** (`failing.md` at `0d6e0ffa2`, E4;
   group 20 before). `compilation.md`, Instances: "Two instances that
   differ only in a variable of the program are one". Today two calls
   that differ only in a variable that a `Type` argument mentions are
   two copies (`copies.rs`, `walked_before`). For the checker that is
   only walks done twice, with the same verdict. For the code that comes
   out it means this:
   - **The code is right.** Such a variable can stand only where no layout
     reads it: behind a `Pointer`, or in an erased part. `compilation.md`,
     Layout, refuses an `Array(T, n)` held by value whose `n` is a variable
     (LUS6002). So the two copies are the same code, byte for byte.
   - **The code is larger.** Each is its own function. `clang -O2` does
     not merge identical functions by default, and neither does `ld64`
     (recalled). The count is bounded by the calls written, not by the
     run, since LUS6004 refuses a cycle whose arguments grow.
   - **The key is the same work as the erased copies'.** A copy that
     outlives its check needs a key written as a closed term, with no
     value of the check in it. Writing it over a binder for each such
     variable is exactly E4's fix. So E4 is part of move 1, not a step
     before it.
4. **What a scalar is in the machine.** `Layout` writes a float as "the
   unsigned integer of its width" and a vector as "the unsigned number of
   its bytes" (`luminus_rules_layout`, `layout.rs` header;
   `compilation.md`, Layout). That is right for memory and for the
   checker, but the code needs `double`, `<2 x i64>` and the floating
   registers of the C ABI. The erased copies carry, beside each scalar's
   layout, its former of the backend's table with its keys: integer of a
   sign and width, float of a precision, vector of lanes, byte, address,
   code.
5. **The C prototype at each copy.** `copies.rs` reads it already
   (`Crossed`) and hands it to the run for LUS6010 and LUS6013. It goes
   into the erased copies too, read there once.
6. **The facts of accesses (later).** `lib.rs` promises `noalias`,
   `readonly` and `dereferenceable` "what the checker proved of the
   accesses of a `Pointer` parameter". Nothing proves it today: `grep`
   finds `noalias` only in `lib.rs`. It is a rule to write: a parameter
   whose whole access the function holds from entry to exit, and through
   which alone it reaches those cells. It is not needed to run anything,
   so it comes last (move 6).
7. **A fault, not a wrong program** (`failing.md` at `0d6e0ffa2`, A2).
   A loop that writes a cell with another token beside it stops with
   LUS9003 at its exit, in a meeting of the checker
   (`luminus_checker/src/meetings/decision.rs` 367). That is a refusal, so
   no code is made from it. The audit found no program the checker
   accepts that would be wrong at run time (its header). So what the
   backend is given, an `Admitted` block, is sound input. A2 blocks a
   form of program that no example uses.
8. **Already there, nothing owed.** Termination per definition
   (`luminus_terms`, `Termination`) gives `mustprogress willreturn`. The
   proof binders of the declarations (`fits`, `inside`) give `nuw` and
   `inbounds` by the backend's table of roles. The niche reading
   (`compilation.md`, Layout) gives the ranges of loads.

## 6. The moves

Move 1's size is an estimate; its rows are sized from the reading of
`copies.rs` ("The erased copies, read"). Moves 2 to 6 are not sized
until the code form's design (B.5).

**Move 1. The build and the erased copies.** First, alone, B11:
`luminus build` checks the root as a build (`luminus_cli`:
`arguments.rs`, `command.rs`; 20 to 40 lines), and the seven examples
check from the command line as the runner checks them. Then the new crate `luminus_copies`: the erased
form and its printer. `copies.rs` becomes a folder: the walk, its build
mode, the writer of the erased form. Group 20's abstraction of
variables (E4). `luminus dump copies`.
Ends at: `luminus dump copies --root std=library` prints the copies of
`hello.lus` and `binary_search.lus`. Every example, built by the runner,
keeps its copies with no error. Size: about 4,000 to 5,000 lines in 12
to 16 files (`luminus_rules`, `luminus_copies`, `luminus_cli`,
`compiler/architecture.md`, the tidy's walls).

**Move 2. The first program runs.** The code form of B.5, its verifier
and its printer, for the subset of integers, addresses, calls and
returns. The lowering of sequences, calls, string
literals and declared C functions taking scalars. The LLVM emitter and
the driver, written for that subset. `main` as the C `main`. A mark for
the runner, of what a built program prints and its exit status, and
`tests/CLAUDE.md` to say it. A run with no `clang` fails; it never
passes.
Ends at: `luminus run --root std=library examples/hello.lus` prints
`hello` and `world`. Not sized until B.5.

**Move 3. Control, values, memory.** The table of instructions of
`fixed_integers.lus` (by roles). `match` as a `switch`. Variants as
scalars in the tag, niche and untagged shapes. Loops in place, with one
end of a turn. Join points and labels. Calls between copies. Tail calls
in cycles (`tailcc`, `musttail`). `Pointer`, `read`, `write`, `index`,
`slice`, `alloca`, cells, array literals. The C ABI for structs, written
here and checked against `clang`. Constants in read-only
data.
Ends at: `binary_search.lus` runs, and so do `bits`, `widths`, `words`,
`tagged`, `table`, `slots`, `same_cell`, `lend`, `error` and `heap`.
Not sized until B.5.

**Move 4. As fast as C.** The pass that puts a matched callee in place.
The facts from proofs, in one place, with `--no-attributes` and the test
that runs each program both ways. The measure of section 4, with the
examples that have a C counterpart and the old `bench/` written again.
Ends at: `binary_search.lus` at 1.00 of its C or under, in instructions
retired, as the prototype says it can be. A table of every benchmark
against C. Not sized until B.5.

**Move 5. The rest of `compilation.md`.** Floats, vectors, atomics with
the arm64 rules, `spawn` and `join`, static cells and declared values,
`device` as volatile, C functions with `...`, the symbols of the root
module, values held by address over 4,096 leaves and the copies of them
elided.
Ends at: every example builds, and every example that runs on this
machine runs (`floating`, `lanes`, `counter`, `flag`, `halves`,
`mutex_counter`, `arc_shared`, `seq_cell`, `exposed`, `files`).
`register.lus` writes a device, so it is built and not run. Not sized until
B.5.

**Move 6. The facts of accesses.** The rule of section 5, item 6, in the
rules, read by the backend as `noalias`, `readonly` and
`dereferenceable`. Measured against the benchmarks, with and without.
Not sized until B.5.

Not in a move yet: debug information (DWARF in the same text, positions
through `luminus_structures::Lines`), running on `x86_64-linux`, which
needs a Linux machine, and a bitcode writer, which waits until the text
costs more than it.

## 7. What I am not sure of

- **What a part that runs is, in one rule.** The walk of copies decides
  it by the class of a binder, and the text and the count otherwise
  ("The erased copies, read"). The erased copies wait on that rule.
- **That the two rules of shape are general.** They come from one
  program. Each has a reason outside it: clang's shape for C, GHC's case
  of a known constructor, and the library's own comment. Move 4 measures
  them on every benchmark.
- **Whether a test of facts needs the interpreter.** Running each program
  with and without facts finds a false fact only where it changes the
  output. The old interpreter's strict mode traps wherever a fact is
  false. It costs about 2,400 lines and a parser of the code form, about
  4,600. I would wait for the first false fact.
- **Apple's LLVM and upstream LLVM.** I probed only Apple clang 21 with
  IR features of LLVM 19 to 21. Upstream LLVM 21 on Linux was not tried
  here.
- **When `noalias` is sound for a `Pointer`.** A pointer may be made
  again from a number (`from_exposed`), and LLVM's provenance for
  `inttoptr` is loose. The rule of move 6 must say why no such pointer
  reaches the cells during the call. That is not settled.
- **The sizes.** They are scaled from the old code. The lowering may come
  out smaller, since erasure, instances and layout leave it.
- **Whether text IR is slow to parse for large programs.** Not measured.
  At `-O2` the optimizer is expected to dominate (recalled).

## Sources

Read here, with the place:

- The old backend: `/Users/me/dev/luminus/compiler/crates/lus_backend`
  (`src/lib.rs`, `rir.rs`, `abi/mod.rs`, `llvm/`, file sizes, imports),
  `docs/compiler.md` 1, 2, 3.6 to 3.9, `bench/RESULTS.md`, `bench/run.sh`,
  and `git log` by area.
- This compiler: `README.md`, `CLAUDE.md`, `compiler/architecture.md`,
  `language/compilation.md`, `luminus_backend/src/lib.rs`,
  `luminus_rules/src/copies.rs` (header and types),
  `luminus_rules/src/admission/admitted.rs`,
  `luminus_rules_layout/src/layout.rs` (header), `library/prelude.lus`
  (`Layout`, `Scalar`, `Comparison`), `library/fixed_integers.lus`
  (`fixed_integer_sum`, `decide_order_of_fixed_integer`),
  `library/memory.lus` (`index`), `luminus_checker/src/definitions/root_module.rs`,
  `luminus_checker_state/src/main_of_build.rs`, `luminus_cli/src/sources.rs`
  and `target.rs`, `luminus_cli/tests/runner/mod.rs`, `tests/CLAUDE.md`,
  `scratchpad/specification/failing.md` (group 20 at `6828d7efd`; B11, A2 and E4 at `0d6e0ffa2`).
- LLVM: Developer Policy, "IR Backwards Compatibility" and "C API
  Changes" (fetched from llvm.org); LangRef, the `call` instruction and
  `musttail` (from `llvm/docs/LangRef.md` on GitHub), and `tailcc`.
- Zig: `src/codegen/llvm.zig` 940-1030, `lib/std/zig/llvm/bitcode_writer.zig`,
  the size of `Builder.zig` (GitHub mirror, commit `738d2be`, November
  2025); issue 16270 (fetched).
- GHC: `compiler/GHC/CmmToLlvm.hs`, `CmmToLlvm/Version/Bounds.hs.in`,
  `configure.ac` 544-582, `changelog.d/llvm-22` and `llvm-23`; the file
  list of `GHC/Llvm`.
- rustc: `rustc_ty_utils/src/abi.rs` 316-410;
  `rustc_target/src/callconv` (sizes of `aarch64.rs` and `x86_64.rs`);
  `rustc_codegen_cranelift/src/num.rs` 142-164 and its README; line counts
  of the codegen crates.
- Lean 4: `src/Lean/Compiler/LCNF/Basic.lean`, `Passes.lean`,
  `ToImpure.lean`, `EmitC.lean` (`isTailCall`, `emitTailCall`);
  `IR/Basic.lean` header; `IR/EmitLLVM.lean` 1045 ("add 'musttail' ...
  using the C API", a TODO).
- Idris 2: `src/Compiler/CompileExpr.idr` (`numArgs`, `eraseConArgs`,
  `CErased`); the list of `src/Compiler` (Scheme, RefC, ES).
- MLton: the lists of `mlton/ssa`, `mlton/backend`, and the head of
  `codegen/llvm-codegen/llvm-codegen.fun`.
- KaRaMeL: `lib/Monomorphization.ml`, `AstToCStar.ml`, `CStar.ml` heads.
- QBE: `doc/llvm.txt`; size of its C sources.
- Koka: the list of `src/Backend/C` (`FromCore.hs`, `Parc.hs`); not read
  further.
- rustc's `noalias` history: a web search over rust-lang PRs 54639 and
  82834 and issues 54462, 54878 and 45029. I read the search results, not
  the threads.

Recalled, not read here: Lean 4 ships its own `clang`; clang's
`musttail` in C asks for matching prototypes; Cranelift does not
vectorize; GHC's case of a known constructor; rustc's MIR inliner and
jump threading; text IR parses slower than bitcode.

## What this round left on the machine

- Installed: nothing.
- In this folder, kept: this design and the prototype
  (`binary_search_straight.ll`, `binary_search_matched_in_place.ll`,
  `binary_search_one_end_of_turn.ll`, `binary_search_u64.c`, `harness.c`,
  `measure.sh`). `measure.sh` writes `build/` beside itself. That folder
  is not committed, and it was removed after the last run.
- In `reference/repos`, which no commit holds: new clones of `zig`, `qbe`
  and `koka`, and the sparse clones of `ghc`, `idris2` and `mlton`
  widened. Each is listed in `reference/fetch.sh`.
