# Finished

The driver of a finished term: `infer` and `check` walk a term the rules
wrote and hand each part to the rule of its form.

- The walk names every part of a form it reads in one pattern
  (`tidy(scope names_every_part)`), so a part added to a form does not
  compile here until the driver hands it to a rule.
- The walk is one cycle of calls through `nested`. The tidy reads a
  cycle of calls within one module only: split across modules, a call
  that skips `nested` is no longer seen.
