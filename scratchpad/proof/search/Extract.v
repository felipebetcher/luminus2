(* The design's evaluator (DBounds.v, `go`) extracted to OCaml, with
   natural numbers as native integers. Cantor codes are realised by
   `Codes`: the true pairing where it is small, and beyond that a table
   that gives each pair a fresh number and reads it back. Both are
   bijections on what they meet, so the design's equalities and its
   decoding read the same. *)
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From Stdlib Require Cantor.
From Proof Require Import Design DBounds Machine.

Extract Inlined Constant Nat.add => "(+)".
Extract Inlined Constant Nat.mul => "( * )".
Extract Constant Nat.sub => "fun n m -> Stdlib.max 0 (n-m)".
Extract Constant Nat.pred => "fun n -> Stdlib.max 0 (n-1)".
Extract Inlined Constant Nat.ltb => "(<)".
Extract Inlined Constant Nat.leb => "(<=)".
Extract Inlined Constant Nat.max => "Stdlib.max".
Extract Inlined Constant Nat.min => "Stdlib.min".
Extract Inlined Constant Init.Nat.ltb => "(<)".
Extract Inlined Constant Init.Nat.leb => "(<=)".
Extract Constant Nat.div2 => "fun n -> n / 2".
Extract Constant Cantor.to_nat => "Codes.to_nat".
Extract Constant Cantor.of_nat => "Codes.of_nat".
(* The parity of a fact's code, natively: the unary one costs the code. *)
Extract Constant fact_of_code =>
  "(fun k -> if k mod 2 = 1 then Made (k / 2) else let (b, n) = Codes.of_nat (k / 2) in Owned (b, n))".
(* The fuel of unification is a constant here: Machine.v's is enough for
   every unification but grows too fast to compute, and a unification the
   constant cuts short only blocks. *)
Extract Constant Machine.unify_fuel => "fun _ _ _ -> 4096".
Extract Constant Machine.walk_fuel => "fun _ _ _ -> 4096".

Extraction "engine.ml" go fact_code fact_of_code at_start key_of cell_name code verdict_of Machine.run Machine.conductor.
