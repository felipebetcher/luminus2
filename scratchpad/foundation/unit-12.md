# Unit 12: loops and what may not end

The rules of `language/values.md`, `loop`, that are not about tokens.

## Where the rows stand on `main` (664ca66)

- a3.16, a3.38 `inner_loop_write`: the crash is gone with unit 13. What
  is left is LUS5005 on the inner loop: the measure finder takes a test
  `a < b` only where both operands are names of the head, and `j < 2`
  has a literal.
- a3.21 `call_in_lambda`: LUS9003, the kernel's `JoinCaptured`.
- a3.19 `break_value_in_statement`: accepted.
- a3.22 `loop_name_value`: LUS5002 and LUS1004 where LUS2011 is asked.
- a3.20 `call_in_expression`: LUS5006.
- a3.23 `loop_comes_back`: LUS5002.
- a3.17 `loop_telescope`, a3.37 `written_fuel`: LUS2001 at the call.
- a2.23 `term_mention`: accepted.

## Design

**The telescope (a3.17, a3.37).** A write `mutable x = e` types `e` at
the type of the local it hides, read over the current values of the
names written by the parts in work around it (loops and parts that
write): where that type names the local a written name stood for when
the part began, it names the local the name stands for now. The ends of
a part and the binders of a loop are already telescopes (`Rebinding`),
so a write now fits them. One place: `loops::write`, through the
writer's `written_typed_naming`. `syntax.md`, Blocks, says it.

**Candidates of a test (a3.38).** A test `a < b` gives
`truncated_difference(natural(b), natural(a))` for any operands whose
values are in the scope of the join point's type (a literal, a binder,
an expression over them), not only names of the head
(`measure.rs`).

**The name of a loop (a3.22, a3.21, a3.19).** A loop's name is resolved
as such everywhere its scope reaches: `name.f` for `f` not `break` and
the name alone are LUS2011; a call of it under a function or a lambda
written in the body, where code runs, is LUS5002 (a frame of `Context`
that a function's body pushes hides the loops around from jumps);
`name.break(e)` where the loop is a statement is LUS2027. The title of
LUS5002 drops "or the name of a loop is used as a value".

**A call in a `match` inside an expression (a3.20).** The `match`,
block or loop that holds a call and is no end of the body is bound in
front of its statement as a label is today for the whole value: the
code after it, the rest of the statement included, is the label's body.
The rest of the statement is walked in the label with the part's value
as the label's parameter, so the order the statement runs is kept.
LUS5006 goes from the table and the text.

**A call that comes back (a3.23).** Where nothing runs, `name()` that
is no end of the body is the call of the join point with the current
values, the fuel's `below`, opened in front of its statement as a part
that writes is (`opened`): the written variables are bound again to its
fields, and its value is the call's. The result of a loop in an erased
position is then always the whole tuple, written variables first, so
the call's fields are known before the meeting decides.

**A mention bound to a local (a2.23).** A binding whose value is
whole what may not end (the path of its holding is empty) is a mention
where it stands, as an argument is; a record that holds it in a field
is still passed on (`holds.rs`, `count.rs` replay).

## Mechanisms

Stands on: `Context` frames and `InWork` (`context.rs`, `loops.rs`),
`places.rs` (a write through a path), `measure.rs`, the label
(`loops::label`), `opened`, `holds.rs`.

Changes others build on: the shape of a loop's call does not change (the
written variables, then what is carried, then the invariants by name,
then the fuel). `InWork` gains nothing; a function's body pushes a frame
that hides loops from jumps. The label takes a part anywhere in its
statement, not only the whole value.

## Steps, each landed alone

1. LUS2011, LUS5002 in a lambda, LUS2027, the candidates of a test,
   the mention bound to a local.
2. The telescope, and the written fuel.
3. The `match` holding a call inside an expression.
4. The call that comes back.

## Left to unit 14

`binders.lus` `looped` and the loop half of `reading_is_knowing.lus`:
the test reads the cell of `total`, a new value; the measure over the
cell's value needs that read to be the value, which is reading is
knowing (a4.3). They stay in `waits.txt` for unit 14.
