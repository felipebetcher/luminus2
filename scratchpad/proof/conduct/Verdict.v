(* What the files of this directory build runs of the design from: facts
   told once, every answer final, no cell in a value, one rule per
   question; and the conductor: one check of each block's question, in
   no frame, each block's rule its try, the verdict its answer. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design.
Import ListNotations.

Definition once : nat -> nat -> nat -> option nat := fun _ a b => if Nat.eqb a b then Some a else None.
Definition always : nat -> nat -> bool := fun _ _ => true.
Definition no_cells : nat -> list nat := fun _ => [].
Definition plain : nat -> declared :=
  fun _ => Declared One (fun a b => if Nat.eqb a b then Some a else None) (fun _ => true) None 0.

(* The verdict of a block, as the value of the fact it is told to: 1
   admitted, 2 + d refused with d. *)
Definition verdict_code (r : result) := match r with Ok _ => 1 | Refused d => 2 + d end.

(* A block's question: its rule is its try, whose verdict is the answer,
   as a value. The conductor checks it with 0, the unit of the join, so
   every verdict agrees. *)
Definition block_declared : declared := Declared One (fun a b => Some (Nat.max a b)) (fun _ => true) None 0.
Definition try_work (work : prog) : prog := Attempt work (fun r => Ret (Ok (verdict_code r))).
Fixpoint conduct (order : list nat) : prog :=
  match order with [] => Ret (Ok 0) | b :: rest => Check b [] 0 (conduct rest) end.

(* A frame's body taken back, where nothing it kept waits outside it. *)
Lemma tried_back improve final cells_of rule declare s body o s1 :
  staged declare s = false -> run improve final cells_of rule declare (framed s) body o s1 ->
  (forall v, o <> Gives (Ok v)) -> settles s1 o = None ->
  tried improve final cells_of rule declare s body o (rejoined s s1).
Proof.
  intros St R N E. pose proof (tried_frame_back improve final cells_of rule declare s body o s1 St R N) as T.
  unfold settled in T. rewrite E in T. exact T.
Qed.

Lemma ask_ok cells_of rule s q v s1 :
  find (open s) (key_of q []) = None ->
  rounds once always cells_of rule plain (viewed s []) q None (Gives (Ok v)) s1 ->
  asked once always cells_of rule plain s (Ruled q []) (Gives (Ok v)) (closed s s1).
Proof.
  intros N R. apply (asked_ruled once always cells_of rule plain s q [] [] (Ok v) s1 eq_refl N R). discriminate.
Qed.
