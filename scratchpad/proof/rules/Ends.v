(* Two runs that end, end alike, for plain rules.

   Tiling.v's lemma, instantiated for the machine: a machine reached from
   a conductor steps to reached machines, alike machines step alike
   (Respect.v, `alike_step`), and two steps meet again within one step
   each (Diamond.v, `local_confluence_plain`). No run is asked to end. *)
From Stdlib Require Import List Relations.
From Proof Require Import Design Machine Invariants Independence Alike Respect Diamond Tiling.
Import ListNotations.

Section Ends.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.
Hypothesis kept : final_is_kept improve final.

Local Abbreviation enabled := (enabled improve final cells_of rule declare).
Local Abbreviation reached := (reached improve final cells_of rule declare).
Local Abbreviation reaches := (reaches improve final cells_of rule declare).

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

Theorem ends_alike_plain m m1 m2 :
  simple_decl declare -> reached m -> reaches m m1 -> reaches m m2 -> enabled m1 = [] -> enabled m2 = [] -> alike m1 m2.
Proof.
  intros D R R1 R2 E1 E2.
  destruct (alike_equiv cells_of rule declare) as (Rf & Sy & Tr).
  apply (ends_alike_tiled machine (fun x y => In y (enabled x)) alike reached Rf Sy Tr reached_step) with (a := m).
  - intros a a' b Ha Ha' H Eb.
    apply (alike_step improve final cells_of rule declare a a' b); try assumption; apply (reached_invariants improve final cells_of rule declare); assumption.
  - intros a b c Ha Eb Ec. apply (local_confluence_plain improve final cells_of rule declare laws kept a b c D Ha Eb Ec).
  - assumption.
  - apply reaches_runs. assumption.
  - apply reaches_runs. assumption.
  - intros b Hb. rewrite E1 in Hb. contradiction.
  - intros b Hb. rewrite E2 in Hb. contradiction.
Qed.

End Ends.
