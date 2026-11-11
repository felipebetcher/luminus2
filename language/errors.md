# Errors

Every error and every warning has a code that never changes, and a code is a
warning in every case or in none. `luminus codes` lists every code, with what
it names and the sections of its rule. The first digit is the phase: 0 syntax, 1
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
come in the order of the modules, and inside a module by position; the same
source gives the same bytes. A module stands after the ones it reaches: the
order is by height, the longest chain of modules below a module, then by
path, so two modules stand the same way whatever else the run holds. An
error of the roots (LUS1013) stands at the root as the run was given it,
before every file. The exit status is not zero when there is an error, and a run
with an error compiles nothing.

**Warnings.** A warning says that what is written reads otherwise than it
means. The program is checked, built and run as written. A warning carries an
edit that writes what it means and keeps what the program does, so the way to
silence one is its fix. A run says the warnings of the files of the paths it
names, never of a file it reaches only through a root, in the order of the
errors. A run with warnings and no error exits with 0 and compiles. Under
`--deny-warnings` a warning counts as an error, for the exit status and for
what is compiled. `luminus codes` writes "warning:" before what a warning
names.

The text form writes `error[LUS2001]` and `warning[LUS2053]`, what the code
names and the message, then the place, the line of the source with the place
marked under it, the sections of the rule, and each edit of the fix with the
text it takes away. `luminus check --format json` writes one object on each
line for each error and warning, with `code`, `severity` (`"error"` or
`"warning"`), `error`, `rules`, `file`, `start`, `end`, `message`, `data`,
`notes` and `edits`, and an object `{"not_checked": NAME, "because": NAME}`
for what was not checked. `error` is what the code names, and `rules` the
sections of its rule, each as `syntax.md#grammar`. `start` and `end` have
`line` and `column`, from 1, and `offset`, from 0, all in bytes. `data` holds
everything the message names, by name, a number that may pass `2^53` as a
string. A note has `file`, `start`, `end` and `message`.

**Fixes.** An edit has `file`, `start`, `end` and `replacement`: the bytes
from `start` to `end` give way to the replacement. The edits of one error or
warning are applied together or not at all, and may stand in another file of
the run. An error has edits only where they are sure to write what was meant.
`luminus check --fix` applies them in rounds, writes only the files of the
paths the run names, and checks again after each round. In one round, a fix
whose edit shares a byte with an edit of a fix before it, or inserts where
that one inserts, waits for the next round; two fixes that ask for the same
edit are both applied by it. A round that brings an error with no edit that
the round before did not have is taken back, and the fixes stop.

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
