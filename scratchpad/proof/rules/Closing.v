(* Two steps meet again, and two runs that end, end alike, for every
   rule where no question assumes anything of itself (Unrounded.v).

   Local confluence from its three cases: two tasks (DiamondTasks.v), a
   task and a group, and two groups (DiamondGroups.v). Then Tiling.v's
   lemma, with alike machines stepping alike (Respect.v): two runs from a
   reached machine that end, end alike, and no run is asked to end. *)
From Stdlib Require Import List Arith Relations.
From Proof Require Import Design Machine Invariants Independence Alike Respect Diamond DiamondTasks DiamondGroups Tiling.
Import ListNotations.

Section Closing.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.
Hypothesis kept : final_is_kept improve final.
Hypothesis unassumed : forall q, assumed (declare q) = None.

Local Abbreviation enabled := (enabled improve final cells_of rule declare).
Local Abbreviation reached := (reached improve final cells_of rule declare).
Local Abbreviation reaches := (reaches improve final cells_of rule declare).

Theorem local_confluence_unrounded m m1 m2 :
  reached m -> In m1 (enabled m) -> In m2 (enabled m) ->
  exists m3 m4, Diamond.at_most_one improve final cells_of rule declare m1 m3 /\ Diamond.at_most_one improve final cells_of rule declare m2 m4 /\
                alike m3 m4.
Proof.
  intros R E1 E2. apply (enabled_does improve final cells_of rule declare) in E1, E2.
  fold (meet improve final cells_of rule declare m1 m2).
  destruct E1 as [i t m1' Hi S1 | h m1' Hh Rh G1]; destruct E2 as [j u m2' Hj S2 | k m2' Hk Rk G2].
  - destruct (Nat.eq_dec i j) as [<- | Ne].
    + rewrite Hi in Hj. injection Hj as <-. rewrite S1 in S2. injection S2 as <-. apply meet_refl.
    + eapply diamond_tasks_unrounded; eassumption.
  - eapply diamond_task_group_unrounded; eassumption.
  - apply meet_sym. eapply diamond_task_group_unrounded; eassumption.
  - destruct (list_eq_dec Nat.eq_dec (gid h) (gid k)) as [E | Ne].
    + rewrite E in G1. rewrite G1 in G2. injection G2 as <-. apply meet_refl.
    + eapply diamond_groups_unrounded; eassumption.
Qed.

Lemma reaches_snoc m a b : reaches m a -> In b (enabled a) -> reaches m b.
Proof.
  induction 1 as [x | x y z H R IH]; intro E.
  - eapply reaches_step; [eassumption | apply reaches_here].
  - eapply reaches_step; [eassumption | apply IH; assumption].
Qed.

Lemma reached_step a b : reached a -> In b (enabled a) -> reached b.
Proof. intros [bl [gv [an R]]] E. exists bl, gv, an. eapply reaches_snoc; eassumption. Qed.

Lemma reaches_runs a b : reaches a b -> clos_refl_trans machine (fun x y => In y (enabled x)) a b.
Proof.
  induction 1 as [x | x y z H R IH]; [apply rt_refl |].
  eapply rt_trans; [apply rt_step; eassumption | assumption].
Qed.

Theorem ends_alike_unrounded m m1 m2 :
  reached m -> reaches m m1 -> reaches m m2 -> enabled m1 = [] -> enabled m2 = [] -> alike m1 m2.
Proof.
  intros R R1 R2 E1 E2.
  destruct (alike_equiv cells_of rule declare) as (Rf & Sy & Tr).
  apply (ends_alike_tiled machine (fun x y => In y (enabled x)) alike reached Rf Sy Tr reached_step) with (a := m).
  - intros a a' b Ha Ha' H Eb.
    apply (alike_step improve final cells_of rule declare a a' b); try assumption;
      apply (reached_invariants improve final cells_of rule declare); assumption.
  - intros a b c Ha Eb Ec. apply (local_confluence_unrounded a b c Ha Eb Ec).
  - assumption.
  - apply reaches_runs. assumption.
  - apply reaches_runs. assumption.
  - intros b Hb. rewrite E1 in Hb. contradiction.
  - intros b Hb. rewrite E2 in Hb. contradiction.
Qed.

End Closing.
