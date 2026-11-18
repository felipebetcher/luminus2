(* What crosses frozen, over the design: what of a block is final when it
   is handed over, and what is not.

   A block crosses to another thread, to the next block or to the next run
   as a store that nobody writes again. That is right exactly for what no
   later run can change.

   - `final_is_frozen`: a fact whose answer is final keeps that answer
     through every later run: every question, check woken and attempt
     taken back. A copy of it, or a pointer to it read on another thread
     with no lock, reads what the live store would.
   - `guards_see_alike`: so what a guard may see (`sealed_facts`) of the
     handed store is what it sees of every later one.
   - `frame_is_given_back`: a run gives back the scope, the contexts in
     force and the questions open as it found them (`extent`), so nothing
     of a block's frame outlives it.
   - `unfinished_snapshot_waits`: a fact not final, handed frozen, makes a
     reader on the other side wait for what the live store gives it. A
     fact that may still improve crosses only by a join after which the
     reader is woken (`Threads.v`), not frozen.
   - And a block's verdict is final only once no check of its own is kept
     (`Verdict.v`, `verdict_on_return_depends_on_order`).

   So the moment of handing over is where three hold of the block:
   - its question has answered;
   - no check it told is still kept (it is settled);
   - every fact it told that another reads is final: told once, or sealed
     by its own last tell. A set that several blocks add to is not one of
     them: each block's part travels in its answer, and whoever reads the
     set joins the parts (Design.v, on facts).
   The first is the engine's. The second is the engine's where an attempt
   settles (the prototype's `settled`; not yet in Design.v). The third is
   the feature author's: a join whose answers are final, or a seal. *)
From Stdlib Require Import List Arith.
From Proof Require Import Design DCore.
Import ListNotations.

Section Frozen.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
(* A final answer takes nothing above it (Design.v, on facts). *)
Hypothesis final_absorbs : forall f v w u, final f v = true -> improve f v w = Some u -> u = v.

Definition stays (f a b : nat) := final f a = true -> a = b.

Theorem final_is_frozen s p o s1 f v :
  run improve final rule declare s p o s1 ->
  find (facts s) f = Some v -> final f v = true -> find (facts s1) f = Some v.
Proof.
  intros R F Fin.
  assert (le_refl : forall f a, stays f a a) by (intros; intro; auto).
  assert (le_trans : forall f a b c, stays f a b -> stays f b c -> stays f a c).
  { unfold stays. intros g a b c X Y Z. pose proof (X Z) as E. subst b. apply Y. exact Z. }
  assert (climbs : forall f a b c, improve f a b = Some c -> stays f a c).
  { unfold stays. intros g a b c E Z. symmetry. eapply final_absorbs; eauto. }
  destruct (told_stays_told improve final rule declare stays le_refl le_trans climbs s p o s1 R f v F)
    as [w [E X]].
  rewrite E. rewrite (X Fin). auto.
Qed.

Theorem guards_see_alike s p o s1 f v :
  run improve final rule declare s p o s1 ->
  sealed_facts final s f = Some v -> sealed_facts final s1 f = Some v.
Proof.
  intros R. unfold sealed_facts.
  destruct (find (facts s) f) as [w|] eqn:F; [| discriminate].
  destruct (final f w) eqn:Fin; [| discriminate]. intros e. inversion e; subst.
  rewrite (final_is_frozen s p o s1 f v R F Fin), Fin. auto.
Qed.

Theorem frame_is_given_back s p o s1 :
  run improve final rule declare s p o s1 -> scope s1 = scope s /\ forces s1 = forces s /\ open s1 = open s.
Proof. intros R. exact (extent improve final rule declare s p o s1 R). Qed.

End Frozen.

(* A fact that improves by the greater, no answer final. *)
Definition greater : nat -> nat -> nat -> option nat := fun _ a b => Some (Nat.max a b).
Definition never : nat -> nat -> bool := fun _ _ => false.
Definition no_rule : (nat -> option nat) -> nat -> prog := fun _ _ => Ret (Ok 0).
Definition one_rule : nat -> declared :=
  fun _ => Declared One (fun a b => if Nat.eqb a b then Some a else None) (fun _ => true) None.

(* Fact 0 says 1 when the block is handed over; afterwards it is told 2.
   A reader that needs at least 2 waits on the frozen copy, and goes on
   in the live store. *)
Theorem unfinished_snapshot_waits :
  let handed := State [(0, 1)] [0] [] [] [] [] in
  run greater never no_rule one_rule handed (Ask (AtLeast (Named 0) 2) Ret) (Stops (Waits 0)) handed /\
  exists s1, run greater never no_rule one_rule handed (Tell (Named 0) 2 (Ask (AtLeast (Named 0) 2) Ret)) (Gives (Ok 0)) s1.
Proof.
  split.
  - apply run_ask_stops. apply asked_here. reflexivity.
  - eexists. eapply run_tell; [reflexivity | reflexivity | apply wake_none |].
    eapply run_ask; [apply asked_here; reflexivity |]. apply run_ret.
Qed.
