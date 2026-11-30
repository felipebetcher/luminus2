# Auditing a batch of rules

You work in `/Users/me/dev/luminus2`, a compiler (Rust, under `compiler/`)
for a language called Luminus, whose specification is the text under
`language/*.md`. Start no subagents: do the work yourself.

## The task

For each rule of one batch, find where the compiler does something other
than what the text says, by running programs. Your batch is
`scratchpad/specification/map/audit/<batch>.input.json`: its rules, each
with the lines of its text (`language/<file>:<first>-<last>`), the programs
of the repository that name it, the sections its text links to, and the
modules of the compiler tied to it.

You change nothing but files under `scratchpad/specification/map/audit/`.
Do not edit the compiler, the library, the text or the tests. Do not run
`cargo` or any `git` command that changes something.

Do not read `scratchpad/health/`, `scratchpad/specification/remaining.md`,
`scratchpad/specification/failing.md`, or the files of other batches under
`scratchpad/specification/map/audit/`. Earlier readings are there, and
this one has to be independent of them to be worth anything.

## How to run a program

From the root of the repository, with the compiler already built:

```
/tmp/luminus-audit/luminus check --root std=library <file.lus>
/tmp/luminus-audit/luminus check --root std=library --format json <file.lus>   # the data of each message
/tmp/luminus-audit/luminus check <file.lus>                                    # a run with no library at all
```

No output and exit 0 means the file is accepted. An error prints
`error[LUSnnnn]: ...` with its line. A run takes about two seconds. macOS
has no `timeout` command. A program of several files or roots is a folder
(`tests/modules/` has examples; `tests/CLAUDE.md` says how roots and a
build are stated).

To learn the syntax: `language/syntax.md`, and the programs under `tests/`
(`tests/CLAUDE.md` says how a program states what the compiler must say:
`//~ ERROR LUSnnnn` after a line, `//~ RULE file.md#section/lead-in` at
the top). Start from the programs the input lists for the rule: they are
valid Luminus about that very rule.

## For each rule, from the text

1. Read its lines of the text. Where a word is defined in a section it
   links to, read that too.
2. List its **cases**: each thing the text says the compiler does of a
   program. A case is a condition and a verdict: "under this, the program
   is accepted", "under this, it is refused with LUSnnnn", "the message
   shows this" (a counterexample, a name, a value). An example of a case
   already listed, or the same thing said again, is no new case. A
   sentence that only defines a word or gives a reason is no case.
3. For each case, show it with the smallest program: a statement of a
   program the input lists, run as it is, or one you write. Write yours in
   `scratchpad/specification/map/audit/programs/<batch>/<rule-with-slashes-as-dashes>.lus`,
   several statements in one file where they do not disturb each other.
4. Compare what the compiler says with what the text says: accepted or
   refused; the exact code, where the text names one; that one mistake
   gets one error, and not a second error resting on the first; and where
   the text says what the message shows, that too (`--format json`).

Run also the programs the input lists for the rule, as they are. An error
one of them does not expect (no `//~ ERROR` on that line) is a lead: find
the sentence it is about.

## Then, from the code

The text was written by people who had the general case in mind; the code
may have been written with fewer cases in mind. After the cases of the
text, open the modules the input names for the rule and find the function
that decides it (the comments cite the text). Look for what narrows the
rule in a way the text does not:

- a number: a limit, a count of arguments, a depth, a size (`< 2`, `== 8`);
- a shape tested: a name followed by fields alone, a literal, a call of
  one form, where the text says "a value" or "a term";
- a list of forms or of types with one the text names missing;
- a form answered only where it stands in one position (where code runs,
  in a type, under a binder, at the top level, inside a `match`);
- another code than the one the text names.

For each, write the program just past the boundary (the third negation,
the ninth factor, the same form under a binder, the same value written as
an operation instead of a literal) and run it. This is where most of what
the cases of the text miss is found. Thirty minutes of this for a batch is
too little; give each rule's deciding function a real read.

## What counts

A program that fails for another reason than the case proves nothing: a
mistake of syntax of yours, a name that does not exist, another rule
refusing it first. Mend the program until the only thing in question is
the case. Before you record a divergence: read the sentence again and
check the program is what it describes; and write the neighbour the text
gives the opposite verdict to, and check the compiler gives that one the
opposite. A divergence is recorded only with that control beside it.

"Not shown" is the last resort. Before it: a run with no library, a
program of several files, a form met inside a larger program of
`library/` or `examples/`.

Where two sentences of the text give two verdicts for one program, or no
sentence says what a program you could write is told, record that apart:
it is not a divergence of the compiler.

## What you write

`scratchpad/specification/map/audit/<batch>.json`:

```
{
  "batch": "<batch>",
  "rules": [
    {
      "rule": "proofs.md#valid/plain",
      "cases": 6,
      "shown_as_the_text_says": 4,
      "divergences": [
        {
          "sentence": "the words of the text, exact, enough to find them",
          "where_in_text": "language/proofs.md:650",
          "found_from": "the text | the code | a program of the repository",
          "program": "scratchpad/specification/map/audit/programs/<batch>/proofs.md#valid-plain.lus",
          "statement": "the name of the statement in that file",
          "text_says": "accepted | LUSnnnn | LUSnnnn with <what the message shows>",
          "compiler_says": "what it printed, the code and the first line of the message",
          "kind": "refuses what the text accepts | accepts what the text refuses | another code | two errors for one mistake | the message lacks what the text says | a fault of the compiler (LUS9003, LUS9004)",
          "where_in_code": "the module and the function that decides it, where you saw it, or null",
          "control": "the neighbour statement and what the compiler says of it"
        }
      ],
      "not_shown": [ { "case": "...", "why": "what stopped you from writing a program for it" } ],
      "text_does_not_decide": [ { "sentences": "...", "program": "...", "compiler_says": "..." } ]
    }
  ]
}
```

One entry for every rule of the input, also where nothing diverges. The
counts must add up: `cases` = `shown_as_the_text_says` + the divergences +
`not_shown`. A divergence found from the code counts as a case.

When every rule has its entry, delete from `programs/<batch>/` the files
of rules with no divergence and no open question, and cut each file kept
down to the statements that show a divergence and their controls, with a
comment over each saying the sentence. Check each kept file still says
what the entry records. The JSON must parse (`python3 -m json.tool`).

The task is finished when every rule of the input has its entry and the
files are cut down. Your conversation is summarized automatically when it
grows, so its length is no reason to wrap up.

## Report

The count of rules, of cases, of cases shown as the text says, of
divergences by kind and by where they were found from, of cases not
shown; then each divergence in one line (rule, what the text says, what
the compiler says); and what made a case hard to show.
