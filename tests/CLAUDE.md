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
is about, but for the two cases below. Its marks say its kind: with none,
the program is accepted and nothing is reported. A warning is marked `//~ WARNING LUS2053`, and a
line with several errors has a mark for each. The marks are exactly what
is reported, each with its line and its code: one more or one fewer fails
the test. Where the compiler gives a fix, the runner applies it and
checks again, and the test fails if the fix leaves its error or brings an
error that has no fix. So a fix is tested by the program whose error it
fixes, with nothing more written.

A program under `syntax/` is about what the parser says of it: it is read
and not checked further, so it may mention names nothing defines. Every
other program is checked in full.

**A test of several files** is a folder that holds a `main.lus`. Every
`.lus` file under the folder is a file of that one test, with its own
marks. The folders in it are the roots of the run, each under its own
name: `app/shapes.lus` is the module `app.shapes`. The files that stand
in the folder itself, `main.lus` among them, are the paths the run
names: they are under no root, so nothing reaches them, and they are
where the warnings of the run are said. A file under a root that no
path reaches is not loaded, and a mark in it fails the test.

Where a test is about the roots themselves, its `main.lus` lists them,
one on a line, relative to the folder, and the run has exactly those:

```text
//~ ROOT outer=tree
//~ ROOT inner=tree/deep
//~ ROOT outer=other //~ ERROR LUS1013
```

An error of a root is marked on the line that lists it.

**The prelude.** Every test has the root `std` at `tests/std`, unless
its folder has a folder `std` of its own or lists its roots. So a
program writes `Equal`, `Unit` and the other names of the prelude bare
and declares none of them. `tests/std/prelude.lus` holds the
declarations of `library/prelude.lus` that the compiler reads today, as
they are written there; a phase that makes more of the library readable
adds here what its programs need. `tests/std/fixed_integers.lus` holds
those of `library/fixed_integers.lus` the same way, and its `public`
names are bare in every program too, below those of the prelude. The
externals behind the operators of the machine have keys, which the
compiler does not read yet: `tests/operators/machine` has a `std` of
its own that declares them with plain binders, its prelude a link to
this one. When the compiler reads the library whole, the runner's root
becomes `library/` and `tests/std` goes. No file under `tests/std` is
a test.

Run them all, one folder or one program, by a part of the path:

```text
cd compiler
cargo test -p luminus_cli --test programs
cargo test -p luminus_cli --test programs -- syntax/recovery
cargo test -p luminus_cli --test programs -- a_stray_brace
```

The compiler builds no program yet, so no test of the third kind exists.
