# Unit 17: roles

The compiler reads a member of the library by the role its declaration
states (`#[role(name)]`), never by its spelling in a scope. Decision 1.1,
`s2 f1`, `language/library.md`, Roles (already written).

## How others do it

| | Duplicate | Missing | Wrong shape | Scope |
|---|---|---|---|---|
| Rust lang items | E0152, fatal, at the second | `require_lang_item`: fatal at the use | kind and count of generics only (E0718); no signature | one table for the crate graph |
| Agda `BUILTIN` | `DuplicateBuiltinBinding`, also when two imports disagree | `NoBindingForBuiltin`, at first use | checked at the pragma, against an expected type | where the binding module is imported |
| Rocq `Register` | silent overwrite | "not found in table", at the use | none | global |
| Lean 4 | no registry: names in the elaborator and kernel | at first use | the kernel trusts the name | global |

What is taken:
- the names of roles are one closed list in the compiler (`Role`, as
  `LangItem` and `coreBuiltins`);
- a duplicate is an error at the later one, and the earlier still plays
  the role (Rust);
- the shape is checked at the declaration, against what the role reads
  (Agda);
- a missing role is reported at the form that needs it (both).
- Agda's check that two imports agree is not needed: every module of
  roles is in every run, so the run knows every declaration before it
  checks anything.

## Decisions

- **The role's name.** `Name` becomes `Role`. The table keeps one text for
  each variant: the role's name as `#[role(name)]` writes it, which is the
  name of the library's declaration (`library.md`). That text is read only
  by the attribute; no scope is searched by it. The checker does not ask
  that the declaration be named as its role.
- **Which modules hold roles.** A file under the root `std` that has a
  top-level `#[role]` is a module of roles. The run finds them when it
  loads: it lists the files under `std`, and parses those whose bytes hold
  `#[role`. Each is loaded in every run.
- **Who sees a role.** A module of roles sees the roles of the modules it
  reaches, and its own from the statement after the one that declares
  them. Every other file waits on each module of roles that does not reach
  it, as on the prelude, and sees its roles. `logical.lus` is reached by
  `memory.lus`, so it does not wait on `memory.lus`, and it needs none of
  its roles.
- **The registry.** Three parts, each in one place:
  - the run's table of declarations, `Program`: each role to the module
    and the statement that declare it, made from the syntax at load;
  - each module's roles, in its `Names`: each role it plays, to its block
    and member. It is filled as each block is admitted, from
    `Elaborated::roles`, and frozen with the module;
  - the roles of the block in work, in the `Elaboration`.

  One lookup, `Elaboration::role(Role)`: the block in work, then the
  file's blocks, then the module the table names, if it is below the file
  (`Below` holds the set of modules of roles below, by number). O(1).
  The nine lookups, `before`, `home`, `LibraryModule`, `Below::library`
  and `Header::library` go. `Header::knows` keeps one meaning, "a file
  under the root `std`", for the place of `role` and the table of
  symbols. It is renamed for that meaning.
- **Two declarations of a role.** Found at load, from the syntax, so it
  does not depend on the order the files are checked in. The declaration
  first in the order of module names, then statements, plays the role.
  Each later one is LUS1007 at its attribute, with a note at the first,
  as two instances at one slot are (`tokens.md`, Coherence). It plays
  nothing.
- **A wrong shape.** It is LUS1015 at the attribute: the role's place is a
  declaration of its shape (`syntax.md`, Attributes). It plays nothing.
  `definition.rs:1259` stops dropping it in silence.
- **An unknown role name.** LUS1015, as an argument of the wrong shape.
- **A missing role.**
  - At a form, it is LUS1004 naming the form, as today for `Unit` and
    `.pointer`.
  - At a declaration, a role the declaration needs beside it (the `Unit`
    and `Empty` of `Equal`) is LUS1004 at the attribute.
  - A list literal and an operator, LUS2002 today, become LUS1004.
- **`state_known`.** The `Known` comes from the attribute's role, and the
  companions from the lookup. `judged_former` stays, keyed by `Role`;
  unit 19 replaces it with `#[property]`.
- **`writes_cells`, `MEMORY`, `BYTES`, `EFFECTS` and `library_paths`
  go.** `BARE` stays. `syntax.md` names the two modules whose names are
  bare in every file, and that rule is about names, not roles. The plan's
  line that `BARE` goes is wrong.
- **Every program loads every module of roles.** Each program of the
  suite takes the modules from the base, but it still parses the files of
  `tests/std` it loads. That grows from 2 to about 11 files. I measure it.
  If it shows in the run of the suite, the base also gives its trees.

## Steps, each passing, rebased as it lands

1. `#[role]` on each role in `library/` and `tests/std` (about 295).
   - `attributes::read` gives the role, and an unknown name is LUS1015.
   - `state_known` reads the role off the attribute. A wrong shape is
     LUS1015.
   - Lookups are still by spelling, so the suite passes as before.
2. The registry and the one lookup.
   - Every module of roles is in every run, and LUS1007 for a duplicate.
   - `Name` becomes `Role` across the elaborator (the ~790 uses).
   - The nine lookups, `writes_cells` and `LibraryModule` go.
   - Rows a5.40, a2.9, a2.22, a3.1 and a2.26.
3. LUS1004 naming the form for a list and an operator (a2.28). The rows
   a1.14 and a5.39 move into `tests/`, and so does the `s2 f1` program of
   a private helper of `std` named like a role. Then the specification
   (`library.md` Roles: the codes and which declaration plays a role;
   `syntax.md`, The graph), `architecture.md` and the elaborator's
   `CLAUDE.md`.
4. Part (b) of the plan's cut: the expected type of each role that is no
   kernel `Known`.
   - It is written once beside its variant, as source text whose names
     are roles.
   - It is elaborated where the role is declared, and the declaration's
     type must fit it. Otherwise LUS1015 at the attribute.
   - The row: the `s2 f1` lemma of a wrong shape, refused at its line.
   - If the session ends before it, step 4 is unit 17b, and that one row
     moves with it.

## Rows and their programs

- a1.14 `tests/elaboration/attribute_role.lus`, a5.39 `role_outside.lus`:
  LUS1015 outside `std`. Both already pass, and they move in.
- a5.40 `tests/memory/role_module_unread.lus` (`alias2`).
- a2.26: `tests/modules/roles/`, a folder with a `std` of its own whose
  declarations play the roles under other names. Its `main.lus` writes
  each form:
  - a number and a list literal;
  - `+`, `<` and `==`;
  - a `match` with hypotheses, and a written fuel;
  - a function with no `->`, and `.pointer`;
  - a local named as a role, which captures nothing.
- a2.28 `tests/modules/modules_no_roles/`.
- a2.9 and a2.22: in `tests/modules/roles/`, a file that binds `Equal`,
  `Empty` and `Accessible` to other things. The branch's hypotheses and
  the fuel still read the roles.
- a3.1: `tests/literals` read the roles. The run through `roles/` shows
  that by the renamed `std`.
- `s2 f1`: a `std` whose private `length` is not the role, and LUS1007 for
  a role declared twice in two files.
