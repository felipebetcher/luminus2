# Tests

A test is a program in Luminus and what the compiler must say of it. There
are three kinds:

- the program is accepted;
- the program is refused, with a given code at a given line, written on
  that line as `//~ ERROR LUS2051`;
- the program runs and prints a given output.

No test reads the text of a message, so a message can be reworded and no
test changes.

Each `.lus` file under this folder is one test, in the folder of what it
is about. Its marks say its kind: with none, the program is accepted and
nothing is reported. A warning is marked `//~ WARNING LUS2053`, and a
line with several errors has a mark for each. The marks are exactly what
is reported, each with its line and its code: one more or one fewer fails
the test. Where the compiler gives a fix, the runner applies it and
checks again, and the test fails if the fix leaves its error or brings an
error that has no fix. So a fix is tested by the program whose error it
fixes, with nothing more written.

A program under `syntax/` is about what the parser says of it: it is read
and not checked further, so it may mention names nothing defines. Every
other program is checked in full.

Run them all, one folder or one program, by a part of the path:

```text
cd compiler
cargo test -p luminus_cli --test programs
cargo test -p luminus_cli --test programs -- syntax/recovery
cargo test -p luminus_cli --test programs -- a_stray_brace
```

The compiler builds no program yet, so no test of the third kind exists.
