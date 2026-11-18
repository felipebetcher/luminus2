(* What the files of this directory build runs of the design from: facts
   told once, every answer final, one rule per question, the empty store,
   and the fact a verdict is told as. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design.
Import ListNotations.

Definition once : nat -> nat -> nat -> option nat := fun _ a b => if Nat.eqb a b then Some a else None.
Definition always : nat -> nat -> bool := fun _ _ => true.
Definition plain : nat -> declared :=
  fun _ => Declared One (fun a b => if Nat.eqb a b then Some a else None) (fun _ => true) None.

Definition empty := State [] [0] [] [] [] [].

(* The verdict of a block, as the value of the fact it is told to: 1
   admitted, 2 + d refused with d. *)
Definition verdict_code (r : result) := match r with Ok _ => 1 | Refused d => 2 + d end.

Lemma ask_ok rule s q v s1 :
  find (open s) (key_of q []) = None ->
  rounds once always rule plain (viewed s []) q None (Gives (Ok v)) s1 ->
  asked once always rule plain s (Ruled q []) (Gives (Ok v)) (closed s s1).
Proof.
  intros N R. apply (asked_ruled once always rule plain s q [] [] (Ok v) s1 eq_refl N R). discriminate.
Qed.

Lemma check_holds rule s q a s1 :
  asked once always rule plain s (Ruled q []) (Gives (Ok a)) s1 ->
  checked once always rule plain s q [] a (Gives (Ok 0)) s1.
Proof.
  intros A. pose proof (checked_now once always rule plain s q [] a a s1 A) as C.
  simpl in C. rewrite Nat.eqb_refl in C. simpl in C. rewrite Nat.eqb_refl in C. exact C.
Qed.
