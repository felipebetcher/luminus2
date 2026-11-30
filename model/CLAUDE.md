# Working in `model/`

This folder proves in Rocq what the library assumes: each `external` of
memory and of concurrency is a lemma. `README.md` is the trust statement: for
each external its lemma, where the lemma states less, and what the model
assumes. What each file holds is at the top of the file.

## Building

Rocq is installed with opam, as Rocq and Iris say to install it: the opam
switch `luminus-model` holds the exact versions of `luminus-model.opam`.
In a terminal whose shell opam set up (The switch, below), `rocq` is on the
`PATH` and the build is `make`, from `model/`:

```
make -j6                  # everything
make theories/access.vo   # one file and what it needs
make clean
```

A shell that does not read the profile (a script, an agent's command, a
container) has no `rocq` on its `PATH`. There opam's own command runs a
tool in the switch:

```
opam exec --switch=luminus-model -- make -j6
```

A whole build takes about six minutes at `-j6` on a machine of ten cores,
and uses every core it is given and much memory. Run one build at a
time on the machine, and none beside another heavy build. What a build
writes is ignored by `.gitignore`.

A proof is checked only when it is built. A change to a definition, a
statement or a proof is built before it is committed. A change to a comment
needs no build, but Rocq lexes a comment: a `"` opens a string that runs to
the next `"`, and `(*` opens a nested comment. Keep both paired.

A new file goes in `_RocqProject`, in an order where each file follows what
it imports. `_CoqProject` is a link to it.

## The switch

To make it on a new machine (needs `opam` 2.1 or newer):

```
opam init --bare --shell-setup --enable-shell-hook
opam repo add rocq-released https://rocq-prover.org/opam/released --dont-select
opam repo add iris-dev https://gitlab.mpi-sws.org/iris/opam.git --dont-select
opam switch create luminus-model --empty --repos default,rocq-released,iris-dev
opam install --switch=luminus-model --deps-only ./model
```

The first line adds opam's line to the shell's profile (`~/.zshrc` or
`~/.profile`), which puts the tools of the selected switch on the `PATH` of
every new terminal; on a machine where opam is already initialised,
`opam init --shell-setup --enable-shell-hook` adds it and changes nothing
else. `rocq --version` in a new terminal then says 9.2. The last line runs
from the root of the repository and compiles OCaml, Rocq, std++, Iris and
gpfsl. On macOS `zarith` needs `brew install gmp pkgconf`
first; on Debian `apt-get install libgmp-dev`. In a container with no `bwrap`
or as root, give `opam init` `--disable-sandboxing` and set `OPAMROOTISOK=1`.

Versions move together. gpfsl names one Iris and that Iris one std++: take a
version of gpfsl, read the Iris its opam file names, then the std++ that Iris
names. Change `luminus-model.opam` and run the `opam install` line again. The
copy in `theories/gpfsl/` is of the commit `48b7183f`; a new gpfsl means
merging its changes into the copy.

## What an external owes here

An `external` added to `library/`, or one whose signature changes, owes:

- a row in `README.md`, in the section of its library file: its kind, its
  lemma and file, the statement against the external (same, less with what
  differs, or none with what it owes), and the premises the proof does not
  use. A name has a row of the kind `name`, with its reading where the lemma
  stands. `rows.sh` fails where an external has no row or a row names one
  that is gone, and the hook in `.githooks/` runs it on every commit;
  `sh model/rows.sh --count` prints the count.
- the lemma, in the form `README.md` gives under "How a row is read": the
  binders and the premises of the signature, all of them and no other.
- a `Print Assumptions` line in the `assumptions.v` of its folder, which
  prints "Closed under the global context" but for `rounding.v`.
- its line in `statements.txt`.

A `#[polarity(T = p)]` before an external of `library/` owes a row of the
table of polarities of `README.md`, by its file, its former and its binder,
with the lemma that section says each polarity owes; `rows.sh` fails where
a polarity stated has no row or a row names one not stated.

A law the library proves in Luminus from other externals owes no lemma.
`library/` names its types and constructors as the library writes them
(`Pointer`, `.Uninitialized`, and `Stamp.(...)` for a constructor with no
name); write them so in the documents and the comments here. A reference to the rules is a file of `language/` and a
heading.

## `statements.txt`

For each declaration that the column "Lemma" of a table of `README.md` names
(a table whose first column is `External`, in a row whose kind is not
`name`; "the same names" stands for the externals of its row), it holds the
file, the name and a 64-bit FNV-1a hash of the text from the keyword to
`Proof` (to `:=` for a definition, to the end of the sentence for an
inductive or a record), each run of white space one space. A line that changes is a statement to read again against its external.
No test of this repository computes it; write it again with the rows.

## The copy of gpfsl

`theories/gpfsl/` is gpfsl's language and logic, copied and changed; the top
of each file says what the model changed. A change there costs what stands
on it:

- `lang/lang.v`, the expressions and their steps, is read by cases in
  `base_logic/base_lifting.v`, the base rule of each instruction. A new
  instruction costs its progress lemma, its base rule, its rule in
  `logic/lifting.v` and, for an atomic one, in `logic/atomic_ops.v`.
- `base_logic/history.v`, `history_cmra.v`, `memory.v` and `na.v` are the
  ghost state of the memory and do not read the expressions.
- `base_logic/weakestpre.v` and `adequacy.v` read the language as a whole,
  with its state and its observations.
- The rest of the logic stands on none of these, and is only compiled again.

The `TODO` and `FIXME` comments in `theories/gpfsl/` are gpfsl's own, and stay
as gpfsl wrote them.
