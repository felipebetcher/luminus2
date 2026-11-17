(* The engine's work, over the design (Cost.v's `work_is_linear`): taking
   back a failed body cuts the log by exactly the entries the body added,
   and a tell adds at most one. So taking back costs at most what was
   written, and writing at most one entry a step. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore.
Import ListNotations.

Section Work.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.

Theorem tell_writes_one s f v s1 :
  tell_fact improve s f v = Some s1 -> length (facts s) <= length (facts s1) <= S (length (facts s)).
Proof.
  unfold tell_fact. destruct (find (facts s) f) as [w|]; [destruct (improve f w v) as [u|]; [destruct (Nat.eqb u w)|]|];
    intros e; inversion e; subst; simpl; lia.
Qed.

(* What a failed body takes back is exactly what it wrote: the log after
   it is the log before, and the entries cut are those it added. *)
Theorem undo_takes_back_what_was_written s p o s1 :
  run improve final rule declare s p o s1 ->
  exists written, facts s1 = written ++ facts s /\ facts (undo s s1) = facts s /\
                  length (facts s1) - length (facts s) = length written.
Proof.
  intros H. destruct (grows _ _ _ _ _ _ _ _ H) as [[l e] _]. exists l. split; auto.
  split; [apply grew_undo; eapply grows; eauto |]. rewrite e, length_app. lia.
Qed.

End Work.
