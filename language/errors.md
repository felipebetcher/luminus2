# Errors

Every error and every warning has a code that never changes, and a code is a
warning in every case or in none. `luminus codes` lists every code, with what
it names and every section that writes it. A diagnostic names the one section
whose rule the program broke at its place: the code of a type mismatch is
written by ten sections, and an error names the one it was found by. A
section writes a code only where its own rule asks the check that fails with
it; where it says what another section's rule makes of its form, it links to
that section and does not write the code. So a value used once that a form
uses twice or never names [Classes](theory.md#classes), a hole that fails
names the procedure that failed, whatever asked for it, and a comparison
names the rule that asked it. The
first digit is the phase: 0 syntax, 1
names and modules, 2 types, 3 holes, 4 usage, 5 recursion, 6 layout, 7 the
admission of a block. A code that starts with 7 or 9 says nothing about the
program: LUS7001 is a block the rules accepted and then refused where it is
admitted, a defect of the compiler
([What is trusted](README.md#what-is-trusted)), LUS9002 is a budget passed (Limits, below), LUS9003 a fault of the compiler, and LUS9004
a form the compiler does not build yet, which names the section of its rule.
An error names what the
section of its rule says it shows, and a failed hole also says what asked
for it: a `_` the program wrote, a binder a call leaves out, an operator,
the measure of a loop, or a cast of [Equal types](proofs.md#equal-types).

## Terms

An error writes a term so that it resolves where the error stands: a
name the file binds from another module bare, a name of a module the file binds
behind that name, `memory.Access`, and any other name behind the module's whole
path, `std.memory.Access`
([Modules and visibility](syntax.md#modules-and-visibility)). It writes an
operator where one stands for the call ([Operators](values.md#operators)), in
`{ }` where what stands around it would bind otherwise; `x` for a view of `x`
into a number system ([Decided arithmetic](proofs.md#decided-arithmetic))
where the place reads `x` so; and a literal of `Integer` as
its number. A constructor is `.name` or `.(...)` where the term around it gives
its type, and has its type before the dot elsewhere, `Point.(x = 0, y = 0)`;
one with no name is called the constructor of its type. A call bound in front
of its statement ([Blocks](syntax.md#blocks)), and what a call used as a
statement leaves with no name, are written as the call as written: its tokens
without comments, one space where the source has any, none after `(` or `[`
or before `)`, `]` or `,`, and no `,` before a closing bracket. `luminus dump core`
writes every call by its name, and every constructor with its type before the
dot.

## Messages

A syntax error says "found `t`, expected ...", but these:

| Written | Message |
|---|---|
| `(e)` | a list of one entry is not a value: write `{ e }` |
| `name : e` in an argument list | an argument by name is `name = e` |
| `[a, ..rest]` as a pattern | write `.Prepend(a, rest)` |
| `x.f = e;`, alone or nested in a pattern | a path is not a pattern: a write is `mutable x.f = e` |
| `mutable x.pointer = e;` | `.pointer` is no step of a write: a write goes to a place |
| `as` after the scrutinee | put `as` on the branch |
| `loop {` or `loop (` | a loop has a name: `loop name { ... }` |
| `->` in the head of a `loop` | a loop has no result type: the binding does |
| `break` alone | a loop is left by its name: `name.break(value)` |
| `;` after a constructor | constructors are separated by `,` |
| a constructor with no name beside another | a constructor with no name is the only one of its type: name each |
| `public (a, b) = e;` | `public` goes before each name |

A message prints a type as written, implicit arguments left out. Where the
two sides of a mismatch print the same, it prints the first argument that
differs, by name, on both sides (LUS2001).

## What a run reports

Every syntax error of every file. A file with a
syntax error is not checked further, and neither is a module that reaches it.

Every error that rests on no other error is reported, each once, at its own
place; an error that rests on another is not, so no error is a consequence
of one already said. A part that fails, a statement, a binder, an entry, a
pattern or a call, stands for what follows as a value assumed of what it
declares: a definition or a binding written with a type keeps that type,
and a call keeps its result type. What needs more of a part that failed
than the type it declares, its value or the type of one that declares
none, rests on it and is not checked. So two
calls that are no term in one type are two errors, and so are an error in a
forward declaration and one in its definition, which are two places. An
error of the type a forward declaration writes, as a value of the top
level that nothing can give ([Definitions](syntax.md#definitions), The
top level), is said there and not again at its definition, which holds a
value of that type. The binders of a call are checked in the order of the
declaration, and one whose type reads a binder that failed is not. A definition that failed
keeps its declared type, so what mentions it is still checked, and a `type`
that failed after its parameters keeps the type they give, with no
constructor; one that failed with no type binds its name to nothing.

The errors of the files the paths name are all reported. Of a file the run
reaches only through a root, an error is reported where a definition of those
files that failed rests on it. A definition rests on what it mentions, on
the declaration of each role a form of it reads, and on a lemma whose rule
of computation is on a head it mentions, since it may have converted by
that rule; and through each of those that failed in turn, on what they rest
on. The first error on each such path is reported once, at its own place,
with a note at the definition that reached it. A definition that stood
rests on no failure, since a definition stands only over definitions that
stood. A failure of a root that nothing of the paths rests on is no error of the
run, of a check or of a build: what a build compiles, and what its proofs
rest on, is what its paths reach. A module is checked whole wherever a path reaches
it, so the cost of a run follows the modules it reaches; to check every
definition of a root, name its files as paths.

What cannot be checked is listed, of the files the paths name: a definition
as `not checked: MODULE.NAME (mentions NAME)`, with the first name it
mentions that has no type, and a module that reaches a file with a syntax error, a module not
found or a module on a cycle as `not checked: NAME (imports NAME)`. An entry
of a pattern on a module that is refused still binds its name, to nothing, so
what mentions it is not checked. A cycle of modules (LUS1003) is said once,
where the first of its modules by path writes the path to the next, and it
lists the modules along it. Errors
come in the order of the modules, and inside a module by position; the same
source gives the same bytes. A module stands after the ones it reaches: the
order is by height, the longest chain of modules below a module, then by
path, so two modules stand the same way whatever else the run holds. An
error of the roots (LUS1013) stands at the root as the run was given it,
before every file, but a name under a root that is both a file and a
folder, which only a path that names it finds: that error stands at the
path ([Modules and visibility](syntax.md#modules-and-visibility)). The exit status is 1 when there is an error, 2 on a wrong
use of the command line, and 0 otherwise; a run with an error compiles
nothing.

## Warnings

A warning says that what is written reads otherwise than it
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
marked under it, the section of the rule, and each edit of the fix with the
text it takes away. `luminus check --format json` writes one object on each
line for each error and warning, with `code`, `severity` (`"error"` or
`"warning"`), `error`, `rules`, `file`, `start`, `end`, `message`, `data`,
`notes` and `edits`, and an object `{"not_checked": NAME, "because": NAME}`
for what was not checked. `error` is what the code names, and `rules` the
section of the rule it broke, as `syntax.md#grammar`, in a list of one. `start` and `end` have
`line` and `column`, from 1, and `offset`, from 0, all in bytes. `data` holds
everything the message names, by name, a number that may pass `2^53` as a
string. A note has `file`, `start`, `end` and `message`.

## Fixes

An edit has `file`, `start`, `end` and `replacement`: the bytes
from `start` to `end` give way to the replacement. The edits of one error or
warning are applied together or not at all, and may stand in another file of
the run. An error has edits only where they are sure to write what was meant.
`luminus check --fix` applies them in rounds, writes only the files of the
paths the run names, and checks again after each round. In one round, a fix
whose edit shares a byte with an edit of a fix before it, or inserts where
that one inserts, waits for the next round; two fixes that ask for the same
edit are both applied by it. A round that brings an error with no edit that
the round before did not have is taken back, and the fixes stop.

## Limits

Checking a valid program ends by the rules. Each run of the
checker also works within budgets, every one finite. No
number of a budget is of the language: each is a setting of the run. Passing
any budget, the evaluation of a `constant` among them
([Constants and keys](values.md#constants-and-keys)), is LUS9002, where it
was passed: no rule was broken, so it is no error of the program and no
LUS7001. The checker never overflows its stack. A definition raises its
budgets in its source by the attribute `budget`
([Definitions](syntax.md#definitions)). No answer depends on a budget: a
larger one may turn LUS9002 into acceptance or into an error of the program,
and never changes what an accepted program means or refuses what a smaller
one accepted. A budget counts the work a check does, and a check does the same
work each time it is run. An answer a check takes from another one, kept on
the disk or by an editor, is charged what it cost where it was made, so a
budget is passed or not whatever was kept.
