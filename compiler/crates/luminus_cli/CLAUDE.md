# The command

The program `luminus`, and the library it is made of.

- `sources`: the files of a run and the graph of its modules. Each file
  is parsed into its syntax tree and held as a `ReducedFile`
  (`luminus_abstract_syntax`), whose statements the scan and the checker read;
  the tree itself is read here for its text and its syntax errors. The
  files the paths name are read, each is scanned for the paths it writes from a
  root, and the files those end in are read in turn, a wave at a time on
  every thread. It reports a path that reaches no file (LUS1002) and a
  clash of roots or of a file with a folder (LUS1013). The modules bare
  in every file are read before any other, and a root named as one of
  their `public` names is refused (LUS1013) before a path is followed
  through it (`luminus_names::exported`). Every module of roles, a
  file under `std` that declares one, is loaded in every run, and a file
  that no module of roles reaches waits on each (`waits_on_roles`); the
  one declaration of each role is read from their syntax (`Sources::roles`).
  The path `std.target` ends in the module the compiler writes for the
  target of the run (`target.rs`), and no `target.lus` under `std` is
  read. `Sources::written_at` is where a fix may write a file: a file a
  path names, held by the file system.
  A run is a build
  where `Sources::build` names its root module, the file whose `main`
  the program runs, and is checked on the threads its files were read
  on (`Sources::threads`): on one, its modules are checked in the order
  of the run, which a test that forces an order asks.
