# The closing run of the meetings: what is open

`main` (`027dd183`) passes the meetings with every pair. The stage
failed 292 checks of them; 136 are fixed, and 156 are left, each one of
the two faults below. Both begin at `7444358f`, where an unknown became
an open entry whose value the kernel checks, so a value of another type,
or one no rule can read there, is refused where before it was written
and nothing asked. Each is shown by the program below on its own; add
the program to `tests/` with the fix. Delete this file when they are.

## A solution of a type hole refused as of another type

LUS9003, "the checker gave an unknown a value it may not hold":
`Given::Type`, from `unify::solved_with` → `Check::solve_to` →
`give_written` → `give_entry` → `shown`. The unknown is a type hole made
by the meetings (`Purpose::Made`, at `Value::sort(None)`), solved to
`(got: u64, ghost Content(u64) = _, held: Access(at, _))`, which the
kernel reads in the entry's scope and finds apart from `Type`.
`usage/kinds`, `tokens/meetings` and the `under-or-pattern` pairs.

```text
(Pointer, Access) = std.memory;
Choice = free type { Left, Right };
Meeting = free type { Here, There };
external meeting_where: function () -> Meeting;
read_back_cell = function (choice: Choice, at: Pointer(u64), value: ghost u64, held: Access(at, value))
    -> (got: u64, held: Access(at, _)) { match meeting_where() { .Here | .There {
    match choice {
        .Left { mutable at.dereference = 1; }
        .Right { mutable at.dereference = 2; }
    };
    match choice {
        .Left { known: Access(at, 1) = _; (got = 1, held = known) }
        .Right { known: Access(at, 2) = _; (got = 2, held = known) }
    }
} } };
```

## A token searched for under a `match` in an or-pattern

LUS9003, "the checker wrote a term its own rules refuse", `Malformed`,
at the inner `match`. Without the inner `match`, or without the
or-pattern, it checks.

```text
(Pointer, Allocator) = std.memory;
Meeting = free type { Here, There };
external meeting_where: function () -> Meeting;
take = function (A: constant Allocator, instance: A.Instance, T: Type, at: Pointer(T), allocation: A.Owned(instance, at, 1) = _)
    -> (allocation: A.Owned(instance, at, 1)) { (allocation) };
by_key = function (A: constant Allocator, instance: A.Instance, T: Type, at: Pointer(T), allocation: A.Owned(instance, at, 1))
    -> (allocation: A.Owned(instance, at, 1)) { match meeting_where() { .Here | .There { match Meeting.Here { .Here { take(A, instance, T, at) } } } } };
```

## The tables of the region past 2^32 entries

A magnitude refuses where the table of words cannot index it
(`State::magnitude`). The other tables of the region, and the runs of
values (`Region::reserve`), stop with a fault at 2^32 entries, as
`luminus_structures::Id` does: the bound of space is asked at the turns
of the machine, and between two a table grows by what one step makes.
For them to refuse, each maker of a value answers a `Result`.
