# Luminus

Luminus is a very low-level programming language first. What you read is
what runs: machine integers, addresses, moves, jumps, no garbage collector,
no hidden calls, no implicit destructors.

Proofs and linearity sit on top of that layer. They are erased before code
is generated and cost nothing at runtime.

The target user is a language model. Models write Luminus to produce
programs that are as fast as C and that the checker has verified: no read
out of bounds, no overflow, no leak of a linear resource, no double free.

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
