# Unit 17b: the expected type of each role

`s2 f1.4`. A role that is no kernel `Known` is recorded today with no
check (`definition.rs`, `state_role`, the arm `=> None`), so a declaration
of the wrong shape fails at a use: LUS7001 or an error of the elaborator
in a user's program.

## What it stands on

- `luminus_elaborator/src/roles.rs`: `Role`, the `roles!` table, the one
  lookup `Elaboration::role`, `role_in_work`.
- `definition.rs`, `state_role`: where a role is stated, and LUS1015 at
  the attribute (`Code::AttributeDoesNotFit`).
- `expression.rs`, `mention` (the walk of a name), `role_mention`.
- `elaboration.rs`, `attempt` / `give_up`: a question tried and taken
  back, with its unknowns and its diagnostics.
- The kernel's conversion (`luminus_kernel`, `convert.rs`, `convert`) and
  `Check::signature` (the binders of a telescope as a call reads them).

## What it adds

- In `roles!`, beside each variant that is no kernel `Known`, its expected
  type as source text: `Symmetry = "symmetry": "function (T: Type = _,
  a: T = _, b: T = _, equal: a == b) -> b == a"`. A `type` role writes
  its former's type, and the type of each constructor the compiler
  reads, by number: `Option = "Option": "ghost function (T: Type) ->
  Type" { 0: "function (T: Type) -> Option(T)" }`. A kernel `Known`
  writes none: its rule checks it.
- In the text, a name is a binder of the text or a role, never a name of
  the file; `_` is a part the compiler does not read, which the
  declaration fills.
- `Role::expected(self) -> Option<Expected>`, the text of the role, and
  one check, `roles.rs`, `fits_expected(check, role, member) -> Elab<()>`,
  called from `state_role` for every role with a text. Units that add a
  role add its line and nothing else.

## The check

All the texts are one syntax tree, parsed once per process. At the
attribute, inside an attempt that is always given up:

1. The walk elaborates the text's type with the statement in work set to
   the text's, and names read by role (`mention`): a binder of the text,
   else `Role::of_name`, the role checked itself being its own member.
   A name that is no role is a defect of the text. A role the text reads
   that the run does not play is LUS1004 at the attribute, as a
   companion is today.
2. The kernel converts it with the declared type (`convert`): holes are
   solved there.
3. The top-level binders of both, as a call reads them
   (`Check::signature`), agree in name and in whether each is written:
   `call_written` places named and positional entries by those two, and
   about twenty call sites name entries (`tokens.rs`, `operators.rs`,
   `literals.rs`). Conversion reads neither.
4. For a `type`, the same of each constructor the text lists.

Any failure is LUS1015 at the attribute, whose message writes the
expected type. The role then plays nothing, so what reads it is LUS1004.

This is a check of the diagnostics, not of soundness: the kernel types
every term the elaborator writes from a role. So the kernel is not asked
to check it again at admission.

## Research and what was weighed

- **Agda** (`Agda.TypeChecking.Rules.Builtin`, `coreBuiltins`): each
  `BUILTIN` has an expected type, built with combinators that name other
  builtins (`tset --> tset`, `hPi`, `primNat`); `bindBuiltin` checks the
  bound term against it (`checkExpr`, `equalType`), a data builtin also
  its constructors, and a builtin whose type names one not bound is "No
  binding for builtin thing". This unit is that, with the type in source.
- **Lean**: an attribute validates its declaration when added
  (`@[csimp]` asks `@f = @g`, `@[implemented_by]` the same type), and the
  error is at the attribute.
- **Rust** lang items check only the kind of item and the count of
  generics (`rustc_passes`, `lang_items.rs`); a wrong signature fails far
  away, often as an ICE: the case this unit removes.
- **Rocq** `Register ... as` checks nothing.

Weighed:

- Combinators in Rust (Agda's form): a second way to build a type beside
  the elaborator's walk of the source, and about two hundred hand-built
  terms. Refused: one implementation of the reading of a type.
- The expected types as a file of the library: the library would state
  the contract it is checked against. The contract is what the compiler
  writes, so it stays beside the compiler's variant.
- Pinning every name: names like `Fits`, `Is`, `size`, `Pads` would all
  become roles. A hole instead pins what the compiler reads and leaves
  the library free elsewhere. Where the compiler reads a type, as the
  `Decision` a `decide_*` gives, that type becomes a role.
- Arity and kind alone (Rust): too weak, `s2 f1.4` is about binders.

Cost: the texts are parsed once per process. Each role declared costs
the walk of its text and one conversion, O(the nodes of the two types),
about 260 times for `std`: small beside checking `std`.

## Rows

- `tests/modules/role_shape/`: a `std` of its own with a lemma role of a
  wrong shape (`symmetry` with its sides swapped, a binder renamed that
  the compiler names, an instance at another type, a constructor of the
  wrong type), each LUS1015 at its attribute.

## Library

Each role of `library/` and `tests/std` whose declaration does not fit is
fixed there. Roles declared only in `library/` (about forty) get their
text checked by hand against it, since `library/` is not checked whole
yet.
