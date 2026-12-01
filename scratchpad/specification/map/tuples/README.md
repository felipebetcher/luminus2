# Tuples as types

The tools of `../core-forms.json`.

- `parse_run.py RUN > rows.json` reads the output of
  `cargo test -p luminus_cli --test programs -- net=meetings rewrite=reduce-tuple every whole-failure list-sites`
  into one row for each difference, with the new errors of its statement.
- `classify.py rows.json causes.txt > classified.json` gives each row its
  cause: by the message of its error, or by `causes.txt`.
- The library rounds: `write-library=DIR` (an option of the same run) writes
  the library with every site applied; `mix.py library DIR kept.txt OUT`
  keeps as written the statements `kept.txt` lists; `compare.py luminus
  library OUT` says what each file then reports that it did not;
  `bisect_dir.py` finds the fewest statements whose rewrite keeps a failure.
