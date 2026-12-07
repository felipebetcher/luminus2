# The decisions

The search that decides a hole. It takes a problem and gives a
certificate that refutes it, or a counterexample. It reads no term and
is trusted for nothing: the rules read the goal and its hypotheses
into the problem and checks the certificate (`luminus_terms`,
`arithmetic.rs`; `luminus_rules_conversion`, `reader.rs`; `luminus_rules_block_in_work`, `certificate.rs`).
