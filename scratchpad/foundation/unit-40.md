# Unit 40, functions and lambdas: what is left

The rows pass and are in `tests/`; what was built is in `functions.rs`,
`environment.rs`, `compiled.rs` and `language/` (`values.md`, What runs).
One item is left, from unit 9b (`plan.md`, unit 40).

**The item.** `local.rs`, `chooses_at_compile_time`, reads a local
function's binders in an attempt it gives up, to ask the kernel whether
the signature chooses at compile time, and the function is then read
again: as a member over the locals it closes over (`function_over`, the
closed locals as `Item::Closed` binders first) or as a closure
(`functions::function`). A binder whose type holds a block is not read
in the attempt, since a log shrinks at a block's end and no attempt may
span a shrink (`logs.rs`), so such a function is never lifted and a key
or a `Type` binder there is LUS2018. Its program:

    outer = function (n: u64) -> u64 {
        pick = function (T: { Type }, x: u64) -> u64 { x };
        pick(T = u64, x = n)
    };

**What I would do.** Read the signature once, in place, as the closure
does. Where the kernel says it chooses at compile time, write the
member's declared type from that value: a function type whose first
binders stand for the closed locals (a key a key, any other erased) and
whose rest is the signature with each closed local read as its binder.
The kernel writes a value over distinct locals as a function of them
already (`writer/quote.rs`, `quote_over_spine`); a function type over
them is the same reading with a telescope in place of a lambda, a
function of the writer. Then `function_with` takes the signature it is
given (`Typed` and the items that name its binders) instead of reading
it, so the member and the closure share one reading, and
`chooses_at_compile_time` with its attempt and `holds_a_block` go. The
in-place reading is a part of the statement in work: where the function
is lifted, it is given up (`Check::given_up`) and only its value is
read. Cost: the binders once, beside the walk of the signature.

**What the documents do not say.**
- A walk taken up where its statement ends (`walk::chooses`) must not
  wait again on what it waited on: a lambda whose type is itself an
  unknown chooses only where its head is a function type, or the loop
  of `settled_statement` takes up a new walk for ever (seen on
  `elaboration/order.lus`).
- Inside a constant standing every position reads `At::Checked`; a
  function is the standing's whole value only where the innermost
  position is the standing's own (`replay.rs`, `whole`).
- A pattern statement opens its value before its statement ends, so
  `(t, o) = once(step = ...)` cannot open what an environment fixes;
  a call as a statement can (`tests/tokens/lambda_environment.lus`).
