# The samples of `one-order.md`

Each line is a program, as the net `measure` names it, and a definition,
`*` for every definition of the program. Each is measured alone:

    LUMINUS_THREADS=1 python3 -I compiler/capped.py \
        compiler/target/debug/build/luminus_cli/<hash>/out/programs-<hash> \
        net=measure measure=OUT seeds=SEEDS definition=NAME PROGRAM

under a limit of 60 s, `definition=` left out for `*`.

- `fed-back-hole.tsv`: 129 definitions that end at `FedBack(Hole)` at
  `40bcc17d`. The first 64 are one in six of every such definition of
  the test folders, `actions/` to `literals/`; the other 65 are drawn
  evenly from those of the folders `literals/` to `usage/` among the
  definitions of one program in four: the programs of `tests/` but
  `syntax/`, a folder holding `main.lus` one program, the rest one each
  `.lus`, sorted by path, `float_keyed_precision`, `floats`, `computed`
  and `deep_rows` left out, every fourth from the second.
- `stands.tsv`: 119 definitions that stand at `40bcc17d`, drawn evenly
  from those of the same one program in four.
- `programs.tsv`: two programs measured whole.
- The three elaboration tests are unit tests of `luminus_elaboration`:
  `a_function_written_for_the_body_hole_is_the_whole_body`,
  `what_is_no_pattern_waits_until_its_hole_is_told`,
  `what_is_no_pattern_reads_through_every_hole_it_waited_on`.
