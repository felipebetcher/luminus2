# Layer 4: sources in the explanation

- Statement: the explanation's, not stated yet (EngineStatements.v,
  layer 4).
- Counterexample: none yet.
- Cause: 6, in the explaining run. There a tell that does not raise a
  value keeps the first teller's sources, and a read records the sources
  of what it saw, which follow the order.
- Fix proposed: in the explaining run, a tell adds its sources to a
  fact's as a set, and a read records what it asked (its threshold), the
  same in every order.
