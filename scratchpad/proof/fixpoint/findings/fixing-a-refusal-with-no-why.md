# Fixing: the engine's refusal reaches a verdict with nothing that says why

- Track: explanation (`explore/necessary-explanation`).
- Covers `explains_every_refusal` on the search's EX3, EX4 and EX5. A
  block's verdict is `TakenBack`, and the explanation holds no conflict.
  - EX3: the rule writes `Ret TakenBack` itself.
  - EX4: the block's question asks itself with no assumption.
  - EX5: a frame fails, which the explanation does not keep, and the
    rule passes on the frame's refusal as its answer.
