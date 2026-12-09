# Luminus

Luminus is a very low-level programming language first. What you read is
what runs: machine integers, addresses, moves, jumps, no garbage collector,
no hidden calls, no implicit destructors.

Proofs and linearity sit on top of that layer. They are erased before code
is generated and cost nothing at runtime.

The target user is a language model. Models write Luminus to produce
programs that are as fast as C and that the checker has verified: no read
out of bounds, no overflow, no leak of a linear resource, no double free.

This is a rewrite of the compiler of
[luminus](https://github.com/felipebetcher/luminus) from nothing.

## A look

A binary search, from `examples/binary_search.lus`. Its type says what C's
does not: every read is inside the array, the midpoint and `mid + 1` do not
overflow, an index that comes back holds the key, the array comes back as it
was, and the loop ends. None of it is checked at runtime.

```
public binary_search = function (
    T: free Type = _,
    items: List(T) = _,
    values: Pointer(Array(T, length(items))),
    read: Access(values, items) = _,
    count: u64,
    count_ok: count == length(items) = _,
    key: T,
    decidable_order: constant DecidableOrder(T) = _,
    sorted: Sorted(decidable_order.order.Less, items),
    solid: Solid(T) = _,
) -> (found: Found(items, key), read = _) {
    lower: u64 = 0;
    upper = count;
    place: Found(items, key) = loop search (upper_ok: upper <= length(items)) {
        .Yes = lower < upper else {
            .No { .None }
        };
        mid = lower + { upper - lower } / 2;
        probe = values[mid];
        match decidable_order.decide(a = probe, b = key) {
            .Equal(proof = same) {
                .Some(value = (index = mid, holds = .(_, same)))
            }
            .Greater {
                mutable upper = mid;
                search()
            }
            .Less {
                mutable lower = mid + 1;
                search()
            }
        }
    };
    (found = place)
};
```

Writing `mid` where `mid + 1` is, the classic way to hang a binary search,
does not compile, and the checker gives the case where the loop hangs:

```
error[LUS5005]: cannot prove that it ends: […]
`truncated_difference(natural(upper), natural(lower))` does not go down at a
call, where […] `natural(upper)` = 1, `natural(lower✝)` = 0 […]
```

## Status

In progress. The command `luminus` checks (`luminus check`), builds a file
as the root module of a program for the target, through LLVM's text and
`clang` (`luminus build`), runs it (`luminus run`), and prints the core
terms, the erased copies and the code of a file (`luminus dump`). Every
example and every program of `bench/` builds; a form the compiler does not
build yet is LUS9004. The library
and the examples are the language this compiler is written for. It checks
every Luminus file here as its marks say: the library, the examples and the
programs of `tests/`. Two examples still pass a budget of the check when it
runs with no shortcut, and some rewrites of one program through a loop are
refused.

## What comes first

1. Every program the theory allows can be written. What the theory or the
   language makes impossible to say is a defect. A form may be refused
   when the same program is written another way at no cost and with
   nothing implicit, such as naming a part as a local first, which is
   often the clearer program. The refusal is then a rule of the language,
   and its error says how to write it.
2. Speed: of the program that comes out, then of the compiler.
3. Simplicity.

When a choice trades machine control or runtime cost for nicer proofs, the
low-level side wins. A proof feature is welcome only if it erases to zero.

## This repository

The compiler, written from nothing, with one implementation of each rule of
the language.

- `language/`: the rules of the language. Its `README.md` lists the files.
- `library/`: the library, in Luminus.
- `model/`: the proofs, in Rocq, of what the library assumes of memory and
  of concurrency.
- `examples/`: programs.
- `tests/`: programs, each with what the compiler must say of it.
- `compiler/`: the compiler, in Rust. `compiler/architecture.md` says how
  it is built.
- `scratchpad/<round>/`: the notes of a round of work, deleted when it
  closes.

The compiler is done when it checks every Luminus file here.

## Checking

The compiler needs the Rust toolchain that `rust-toolchain.toml` names.

```
cd compiler
cargo build

# check a file, with the library as the root `std`
target/debug/luminus check --root std=../library ../examples/hello.lus

# the codes of every error
target/debug/luminus codes
```

## Tests

`compiler/check.sh` runs everything, cheapest first: the rows of the
model, format, lints, then every test. A test is a program in `tests/`
and what the compiler must say of it, written on its lines as marks:
`tests/CLAUDE.md` says how, and which run to make when.

## License

No license yet: all rights reserved. `model/theories/gpfsl/` is a copy of
gpfsl and keeps its BSD licence (`model/theories/gpfsl/LICENSE`).
