# Unit 7: the C boundary in the checker

Rows: a1.21 (`symbol_bad`), a1.4 (`a1/p2/variadic`), a7.31
(`a7/m2/variadic`), a7.30 LUS6010 and LUS6006 (`c_crossing`).

## Today

- The parser reads `...` and refuses it where `syntax.md` says (a second
  one, a `ghost` type, a function type not the whole type, a lambda). It
  makes a `Variadic` node among the binders.
- The elaborator walks that node as a binder: LUS9003 "does not read this
  binder yet".
- Nothing reads the C symbol, nor the C type of a declaration.

## Design

1. **The symbol, in `luminus_syntax`.** The symbol is the bytes of the
   string after its escapes: at least one, and no zero byte, else
   LUS0001 at the string. That is what the object formats hold (ELF and
   Mach-O string tables end a name at the zero byte), what LLVM takes in
   a quoted `@"..."`, and what Rust refuses for `export_name` (E0648).
   `fstat$INODE64` and versioned ELF names pass. `syntax.md` narrows it
   to letters, digits and `_` with no reason: the text changes, and
   `symbol_bad` tests the empty string and `\0`.

2. **`...` in the elaborator.** The binder list of an external's type
   skips the `Variadic` node; the function type in the core is the one of
   the binders written, with no trace of `...`. Where it stood is a
   number, the count of written binders before it, kept with the C type
   (below), which is the only reader.

3. **The C type of a declaration, one implementation.** A module
   `crossing` that computes the C prototype of an external that runs, as
   data, from its core type and the layouts the kernel computes
   (`layout(T)` through the path `valid.rs` already uses):
   - the binders with bytes in order (erased and token binders absent),
     the place of `...`, and the result;
   - a C type is a scalar (an integer of its bytes and sign, the byte,
     `float`, `double`), a pointer, a function pointer (a prototype), a
     vector of its bytes, or a struct of its fields' C types (packed
     where a field is `Unaligned`);
   - a pointer keeps what it points at: a scalar's C type, or the frozen
     core type of anything else (a struct, an opaque `ghost Type`,
     `Text`, a variable). So `Pointer(u8)` and `Pointer(u32)` differ, as
     in C, and a type that points at itself is finite;
   - `Option(Pointer(T))` is the pointer, read off the layout and not
     the name: a `type` whose one constructor with bytes holds one
     address and whose others hold none is that address.
   Equal C types are equal data, so agreement is one comparison. This is
   the data the backend writes the prototype from, so it is computed
   once, where the declaration is checked, and stays with the block.

   This is a rule of the language, so it is in the kernel, beside
   `layout.rs` (`crossing.rs`): it reads the declaration in the core, and
   the elaborator runs it to report, and the backend later to write the
   prototype. The core's external then holds what the rule reads beyond
   the type: its symbol and the place of `...`.

4. **The refusals of one declaration**, at the binder, from its C type:
   - LUS6010: a binder or the result whose C type is an array (the
     backend's table row `Array`, through the layout, not the name).
   - LUS6013: a binder after `...` that C promotes: a scalar narrower
     than 4 bytes (an integer, the byte, the tag of a variant) or a
     `float`; and a variant, as the text says.
   LUS6015 stays unit 49's, but falls out of the same walk; I leave the
   hook named where it goes, no code.

5. **LUS6006, a table across the run, in `luminus_cli`.** A symbol is a
   property of the program, not of a module, so the module's check keeps
   no part of it: its answer still depends only on what it reaches. Each
   module's check keeps the prototypes of its externals that run (symbol,
   prototype, place) with its result, so a module taken from a base has
   them as one checked now does. After the queue is done, the run walks
   the modules in the order it reports them (modules after what they
   reach, ties by path, then position), which no thread changes. The
   first declaration of a symbol in that order sets its C type; a later
   one that disagrees is LUS6006 at it, with a note at the first. The
   rewrite `another-module` moves the first statements into a module the
   rest reaches, so it keeps that order. One map from symbol to its first
   prototype: O(the externals of the run).

6. **Programs**, in `tests/`, in the folder of what they are about:
   `syntax/` for the symbol (it is a syntax error), and a new folder for
   the C boundary (`tests/externals/`, unless a folder already fits) for
   `variadic` and `c_crossing`, plus a test of two modules for LUS6006
   across files. The a1 `variadic` program is the first line of the a7
   one, so it gets no copy.

## What the plan should know

- No row needs a later unit.
- The text says a *variant* after `...` is LUS6013, though C promotes no
  struct. I follow the text and say so in the report.
- Messages of 6010, 6013, 6006 name the binder, its C type and, for 6006,
  the other declaration.
