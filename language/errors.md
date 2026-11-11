# Errors

Every error and every warning has a code that never changes, and a code is a
warning in every case or in none. The first digit is the phase: 0 syntax, 1
names and modules, 2 types, 3 holes, 4 usage, 5 recursion, 6 layout, 7 the
kernel. A code that starts with 9 is a limit or a fault of the
compiler, and says nothing about the program. An error names what the
section of its rule says it shows, and a failed hole also says what asked
for it: a `_` the program wrote, an operator, the measure of a loop, or a
cast of [Equal types](proofs.md#equal-types).

**Terms.** An error writes a term so that it resolves where the error stands: a
name the file binds from another module bare, a name of a module the file binds
behind that name, `memory.Access`, and any other name behind the module's whole
path, `std.memory.Access`
([Modules and visibility](syntax.md#modules-and-visibility)). It writes an
operator where one stands for the call ([Operators](values.md#operators)), in
`{ }` where what stands around it would bind otherwise; `x` for `natural(x)`
and `integer(x)` where the place reads `x` so; and a literal of `Integer` as
its number. A constructor is `.name` or `.(...)` where the term around it gives
its type, and has its type before the dot elsewhere, `Point.(x = 0, y = 0)`;
one with no name is called the constructor of its type. `luminus dump core`
writes every call by its name, and every constructor with its type before the
dot.

**What a run reports.** Every syntax error of every file. A file with a
syntax error is not checked further, and neither is a module that reaches it.
Each top-level definition gives at most one error. A definition that failed
keeps its declared type, so what mentions it is still checked, and a `type`
that failed after its parameters keeps the type they give, with no
constructor. What cannot be checked is listed: a definition as `not checked:
MODULE.NAME (mentions NAME)`, with the first name it mentions that has no
type, and a module that reaches a file with a syntax error, a module not
found or a module on a cycle as `not checked: NAME (imports NAME)`. Errors
come in the order of the modules, a module after the ones it reaches and
ties by path, and inside a module by position; the same source gives the
same bytes. The exit status is not zero when there is an error, and a run
with an error compiles nothing.

**Warnings.** A warning says that what is written reads otherwise than it
means. The program is checked, built and run as written. A warning carries an
edit that writes what it means and keeps what the program does, so the way to
silence one is its fix. A run says the warnings of the files of the paths it
names, never of a file it reaches only through a root, in the order of the
errors. A run with warnings and no error exits with 0 and compiles. Under
`--deny-warnings` a warning counts as an error, for the exit status and for
what is compiled. The table writes "warning:" before what a warning names.

The text form writes `error[LUS2001]` and `warning[LUS2053]`. `luminus check
--format json` writes one object on each line for each error and warning,
with `code`, `severity` (`"error"` or `"warning"`), `error`, `file`, `start`,
`end`, `message`, `data`, `notes` and `edits`, and an object `{"not_checked":
NAME, "because": NAME}` for what was not checked. `start` and `end` have
`line` and `column`, from 1, and `offset`, from 0, all in bytes. `data` holds
what the error names, a number that may pass `2^53` as a string. A note has
`file`, `start`, `end` and `message`.

**Fixes.** An edit has `file`, `start`, `end` and `replacement`: the bytes
from `start` to `end` give way to the replacement. The edits of one error or
warning are applied together or not at all, and may stand in another file of
the run. `luminus check --fix` applies them in rounds, writes only the files
of the paths the run names, and checks again after each round. A round that
brings an error with no edit that the round before did not have is taken
back, and the fixes stop.

**Limits.** Checking a valid program ends by the rules. Each run of the
checker and of the kernel also works within budgets, every one finite: a
depth, the calls evaluated for one definition, the steps of a `constant`, the
cells of the checker's memory, the facts of
[Decided arithmetic](proofs.md#decided-arithmetic) and the formers of
[Depth](proofs.md#depth). No number of a budget is of the language: each is a
setting of the run. The checker never overflows its stack. The moves, the
builds and the splits of the search, and the equations of constructors that
[Decided equality](proofs.md#decided-equality) takes apart, spend the work of
the definition. A definition raises its budgets in its source by the attribute
`budget` ([Definitions](syntax.md#definitions)), which the checker and the
kernel both read. No answer depends on a budget: a larger one may turn LUS9002
or LUS9005 into acceptance or into an error of the program, and never changes
what an accepted program means or refuses what a smaller one accepted.

A definition that passes a budget is LUS9002, and so is
a hole or a search that passes a budget of [`loop`](values.md#loop),
[Decided arithmetic](proofs.md#decided-arithmetic),
[Decided equality](proofs.md#decided-equality), [No size](proofs.md#no-size),
[Depth](proofs.md#depth) or
[The search for tokens](tokens.md#the-search-for-tokens), and a definition the
kernel cannot finish within its budgets of depth and steps: no rule was
broken, so it is no LUS7001.

| Code | Error | Section |
|---|---|---|
| LUS0001 | syntax error | [Grammar](syntax.md#grammar) |
| LUS0002 | a character that starts no token | [Grammar](syntax.md#grammar) |
| LUS0003 | a string not closed on the line it starts on | [Grammar](syntax.md#grammar) |
| LUS0004 | an unknown escape in a string | [Grammar](syntax.md#grammar) |
| LUS0005 | a statement that is not allowed here | [Grammar](syntax.md#grammar), [Modules and visibility](syntax.md#modules-and-visibility) |
| LUS1002 | a path from a root reaches no file | [Modules and visibility](syntax.md#modules-and-visibility) |
| LUS1003 | modules form a cycle | [Modules and visibility](syntax.md#modules-and-visibility) |
| LUS1004 | unknown name | [Modules and visibility](syntax.md#modules-and-visibility) |
| LUS1005 | a name is not `public` | [Modules and visibility](syntax.md#modules-and-visibility) |
| LUS1006 | a forward declaration has no definition | [Definitions](syntax.md#definitions) |
| LUS1007 | a name is defined twice, or bound twice by one pattern | [Definitions](syntax.md#definitions), [`match`](syntax.md#match) |
| LUS1010 | a module or a root where a type or a value is asked | [Modules and visibility](syntax.md#modules-and-visibility) |
| LUS1013 | a root that is not a directory, two roots with one name, one directory under two names, or a name that is a file and a folder | [Modules and visibility](syntax.md#modules-and-visibility) |
| LUS1014 | an unknown attribute | [Definitions](syntax.md#definitions) |
| LUS1015 | an attribute that does not fit where it stands | [Definitions](syntax.md#definitions) |
| LUS2001 | type mismatch | [Conversion and equality](theory.md#conversion-and-equality), [Equal types](proofs.md#equal-types) |
| LUS2002 | cannot infer | [Application](syntax.md#application), [Tuple types](syntax.md#tuple-types) |
| LUS2006 | universe levels form a cycle | [Universes](theory.md#universes), [Invariants](concurrency.md#invariants) |
| LUS2008 | wrong number of arguments | [Application](syntax.md#application) |
| LUS2009 | no binder or field of that name | [Application](syntax.md#application), [`match`](syntax.md#match) |
| LUS2010 | a value that is not a function is called | [Application](syntax.md#application) |
| LUS2011 | a value has no such field | [Modules and visibility](syntax.md#modules-and-visibility), [Cells and paths](memory.md), [Tuple types](syntax.md#tuple-types), [`loop`](values.md#loop) |
| LUS2012 | a block has no value, and one is expected here | [Blocks](syntax.md#blocks), [`loop`](values.md#loop) |
| LUS2013 | a match on a value whose type has no constructors to look at | [`match`](syntax.md#match) |
| LUS2014 | a constructor has no branch | [`match`](syntax.md#match) |
| LUS2015 | an integer literal does not fit | [Literals](values.md#literals) |
| LUS2016 | an operator cannot be used here | [Operators](values.md#operators) |
| LUS2017 | a declaration writes bare `Type` | [Definitions](syntax.md#definitions) |
| LUS2018 | a mark that does not fit, or that changes a class where it cannot stand, or `constant` out of its place | [Where marks are written](theory.md#where-marks-are-written), [Inductive types](syntax.md#inductive-types), [Constants and keys](values.md#constants-and-keys) |
| LUS2019 | a class argument does not fit | [Where marks are written](theory.md#where-marks-are-written), [Rules](theory.md#rules) |
| LUS2021 | a hole in a runtime position | [Application](syntax.md#application) |
| LUS2022 | a default on a binder the call cannot leave out, or an invariant of a loop that runs | [Application](syntax.md#application), [`loop`](values.md#loop) |
| LUS2023 | a tuple type where a value is expected | [Tuple types](syntax.md#tuple-types) |
| LUS2024 | an unknown constructor | [Application](syntax.md#application) |
| LUS2025 | a constructor with nothing to give its type | [Application](syntax.md#application) |
| LUS2027 | a block has a value, and none is expected here | [Blocks](syntax.md#blocks), [`loop`](values.md#loop) |
| LUS2029 | a `constant` is stuck | [Constants and keys](values.md#constants-and-keys) |
| LUS2030 | a key or a constant given a term that is not closed | [Constants and keys](values.md#constants-and-keys) |
| LUS2031 | a declared value that nothing can give | [Definitions](syntax.md#definitions) |
| LUS2034 | a write to a constant, or a call the checker runs, on a path that depends on the input | [Constants and keys](values.md#constants-and-keys) |
| LUS2035 | a computed value that cannot reach runtime code | [Constants and keys](values.md#constants-and-keys) |
| LUS2036 | a tuple value where a type is expected | [Grammar](syntax.md#grammar), [Tuple types](syntax.md#tuple-types) |
| LUS2037 | a value parameter or an index and a field of a type share a name | [Inductive types](syntax.md#inductive-types) |
| LUS2038 | `.pointer` or an index on what is no place | [Cells and paths](memory.md) |
| LUS2039 | a part written with a zero | [Literals](values.md#literals) |
| LUS2040 | a write to a top-level definition | [Blocks](syntax.md#blocks) |
| LUS2041 | a call of `main`, `self` inside it, or its name as a value in code that runs | [`main`](library.md#main) |
| LUS2045 | data taken out of a proof | [Rules](theory.md#rules) |
| LUS2047 | a field of a proposition is not objective | [Rules](theory.md#rules) |
| LUS2051 | a lemma that states a rule is no rule of computation | [Conversion and equality](theory.md#conversion-and-equality) |
| LUS2053 | warning: `= _` on a binder that no call can find | [Application](syntax.md#application) |
| LUS2055 | an entry is missing or given twice | [Application](syntax.md#application) |
| LUS2056 | the names of an or-pattern or of a row reached on two paths do not agree | [`match`](syntax.md#match) |
| LUS2057 | warning: a binder held `ghost` that reads as counted: write `ghost` | [Where marks are written](theory.md#where-marks-are-written) |
| LUS3001 | an arithmetic hole fails | [Decided arithmetic](proofs.md#decided-arithmetic) |
| LUS3002 | an equality hole fails | [Decided equality](proofs.md#decided-equality) |
| LUS3003 | `NoSize` fails | [No size](proofs.md#no-size) |
| LUS3005 | `Valid` or `Kept` fails | [`Valid`](proofs.md#valid) |
| LUS3006 | the depth of a type is not below a level | [Depth](proofs.md#depth) |
| LUS3007 | `Objective` fails | [`Objective`](proofs.md#objective) |
| LUS3008 | an arithmetic hole is not decided | [Decided arithmetic](proofs.md#decided-arithmetic) |
| LUS4001 | usage of a binder does not match its class | [Classes](theory.md#classes), [`loop`](values.md#loop), [`main`](library.md#main) |
| LUS4002 | an erased definition is used at runtime | [Where marks are written](theory.md#where-marks-are-written) |
| LUS4003 | a runtime match on an erased value | [Rules](theory.md#rules) |
| LUS4004 | a lambda or a local function captures a runtime variable | [Functions](syntax.md#functions) |
| LUS4005 | a read of a cell that is not full | [Cells and paths](memory.md) |
| LUS4006 | a cell that cannot die | [Cells and paths](memory.md), [`main`](library.md#main), [The stack](library.md#the-stack) |
| LUS4008 | two addresses neither the same nor apart | [The search for tokens](tokens.md#the-search-for-tokens) |
| LUS4018 | there is no access here | [Cells and paths](memory.md), [The search for tokens](tokens.md#the-search-for-tokens) |
| LUS4019 | an access is not whole | [Cells and paths](memory.md), [The search for tokens](tokens.md#the-search-for-tokens) |
| LUS4020 | several tokens answer a request | [The search for tokens](tokens.md#the-search-for-tokens) |
| LUS4021 | a call that takes or gives a value used once stands where nothing is counted | [Rules](theory.md#rules), [Constants and keys](values.md#constants-and-keys) |
| LUS4022 | a value that holds tokens is opened outside its module | [The search for tokens](tokens.md#the-search-for-tokens) |
| LUS4023 | tokens differ where paths meet, or a loop cannot tell which token comes back | [`match`](syntax.md#match), [`loop`](values.md#loop), [The search for tokens](tokens.md#the-search-for-tokens) |
| LUS4024 | a step that an open atomic invariant does not admit | [Invariants](concurrency.md#invariants) |
| LUS4025 | a mask, an open invariant or a `Blocking` is stored | [Invariants](concurrency.md#invariants) |
| LUS4026 | an order that its instruction does not admit | [Atomics](concurrency.md#atomics) |
| LUS4028 | a lambda captures a fact that is not objective | [Functions](syntax.md#functions) |
| LUS4029 | an instruction that a sequential invariant does not admit | [Invariants](concurrency.md#invariants) |
| LUS4030 | a write in an erased position to a local bound outside it | [Blocks](syntax.md#blocks) |
| LUS5001 | recursion is not structural | [Termination](syntax.md#termination) |
| LUS5002 | a call of a loop in code that runs is not in tail position, or the name of a loop is used as a value | [`loop`](values.md#loop), [Functions](syntax.md#functions) |
| LUS5003 | something that may not end is in an erased position | [Termination](syntax.md#termination) |
| LUS5004 | a type mentions itself where it is not strictly positive | [Inductive types](syntax.md#inductive-types) |
| LUS5005 | cannot prove that it ends | [`loop`](values.md#loop) |
| LUS6002 | a runtime binder, or a call that needs a size, has no layout | [Compilation](compilation.md) |
| LUS6004 | a definition of a cycle gives an instance binder an argument that grows from a binder it reaches again | [Constants and keys](values.md#constants-and-keys) |
| LUS6005 | `main` has the wrong type, or the file has no `main` | [`main`](library.md#main) |
| LUS6006 | an `external` symbol has two C types | [Compilation](compilation.md) |
| LUS6008 | an instance erases a binder the generic body reads | [Compilation](compilation.md) |
| LUS6010 | an array crosses to C by value | [Compilation](compilation.md) |
| LUS6011 | a code address crosses to C | [Compilation](compilation.md) |
| LUS6013 | a C function with `...` is given what C promotes there | [Compilation](compilation.md) |
| LUS6014 | a declared C function is used as a function value | [Compilation](compilation.md) |
| LUS6015 | a vector of other than 8 or 16 bytes crosses to C | [Compilation](compilation.md) |
| LUS7001 | the kernel refuses a definition the checker accepted, a defect of the compiler | [Principle](README.md#principle) |
| LUS9002 | a budget of the run is passed | [Errors](#errors), [`loop`](values.md#loop), [Decided arithmetic](proofs.md#decided-arithmetic), [Decided equality](proofs.md#decided-equality), [No size](proofs.md#no-size), [Depth](proofs.md#depth), [The search for tokens](tokens.md#the-search-for-tokens) |
| LUS9003 | an error inside the compiler, or the budget of facts of an arithmetic passed | [Cells and paths](memory.md), [Decided arithmetic](proofs.md#decided-arithmetic) |
| LUS9005 | the evaluation of a `constant` was cut short | [Constants and keys](values.md#constants-and-keys) |
