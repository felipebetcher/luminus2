(* Two steps meet again, and two runs that end, end alike, for every
   rule.

   Local confluence from its three cases: two tasks (DiamondTasks.v), a
   task and a group, and two groups (DiamondGroups.v), where a round kept
   as its rule answers is taken as DiamondRounds.v gives it. Then
   Tiling.v's lemma, with alike machines stepping alike (Respect.v): two
   runs from a reached machine that end, end alike, and no run is asked
   to end. Where no question assumes anything of itself, no round is ever
   kept, and the same holds with nothing taken from DiamondRounds.v. *)
From Stdlib Require Import List Arith Relations.
From Proof Require Import Design Machine Invariants Independence Alike Respect Diamond DiamondTasks DiamondGroups DiamondRounds
  Unrounded Tiling.
Import ListNotations.

Section Closing.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable whole : nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.
Hypothesis kept : final_is_kept improve final.

Local Abbreviation enabled := (enabled improve final whole cells_of rule declare).
Local Abbreviation reached := (reached improve final whole cells_of rule declare).
Local Abbreviation reaches := (reaches improve final whole cells_of rule declare).

Lemma reaches_snoc m a b : reaches m a -> In b (enabled a) -> reaches m b.
Proof.
  induction 1 as [x | x y z H R IH]; intro E.
  - eapply reaches_step; [eassumption | apply reaches_here].
  - eapply reaches_step; [eassumption | apply IH; assumption].
Qed.

Lemma reached_step a b : reached a -> In b (enabled a) -> reached b.
Proof. intros [bl [gv [an [Gv R]]]] E. exists bl, gv, an. split; [exact Gv |]. eapply reaches_snoc; eassumption. Qed.

Lemma reaches_runs a b : reaches a b -> clos_refl_trans machine (fun x y => In y (enabled x)) a b.
Proof.
  induction 1 as [x | x y z H R IH]; [apply rt_refl |].
  eapply rt_trans; [apply rt_step; eassumption | assumption].
Qed.

(* Local confluence from its cases, the cases with a round kept given by
   [kept_case]. *)
Ltac confluence E1 E2 kept_case :=
  destruct E1 as [i t m1' Hi S1 | h m1' Hh Rh G1]; destruct E2 as [j u m2' Hj S2 | k m2' Hk Rk G2];
  [ destruct (Nat.eq_dec i j) as [<- | Ne];
    [ rewrite Hi in Hj; injection Hj as <-; rewrite S1 in S2; injection S2 as <-; apply meet_refl
    | eapply diamond_tasks; try eassumption; kept_case ]
  | eapply diamond_task_group; try eassumption; kept_case
  | apply meet_sym; eapply diamond_task_group; try eassumption; kept_case
  | destruct (list_eq_dec Nat.eq_dec (gid h) (gid k)) as [E | Ne];
    [ rewrite E in G1; rewrite G1 in G2; injection G2 as <-; apply meet_refl
    | eapply diamond_groups; eassumption ] ].

(* Two runs that end, end alike, from local confluence. *)
Lemma ends_from_confluence :
  (forall m m1 m2, reached m -> In m1 (enabled m) -> In m2 (enabled m) ->
     exists m3 m4, Diamond.at_most_one improve final whole cells_of rule declare m1 m3 /\
                   Diamond.at_most_one improve final whole cells_of rule declare m2 m4 /\ alike m3 m4) ->
  forall m m1 m2, reached m -> reaches m m1 -> reaches m m2 -> enabled m1 = [] -> enabled m2 = [] -> alike m1 m2.
Proof.
  intros LC m m1 m2 R R1 R2 E1 E2.
  destruct (alike_equiv cells_of rule declare) as (Rf & Sy & Tr).
  apply (ends_alike_tiled machine (fun x y => In y (enabled x)) alike reached Rf Sy Tr reached_step) with (a := m).
  - intros a a' b Ha Ha' H Eb.
    apply (alike_step improve final whole cells_of rule declare a a' b); try assumption;
      apply (reached_invariants improve final whole cells_of rule declare); assumption.
  - intros a b c Ha Eb Ec. apply (LC a b c Ha Eb Ec).
  - assumption.
  - apply reaches_runs. assumption.
  - apply reaches_runs. assumption.
  - intros b Hb. rewrite E1 in Hb. contradiction.
  - intros b Hb. rewrite E2 in Hb. contradiction.
Qed.

Theorem local_confluence m m1 m2 :
  reached m -> In m1 (enabled m) -> In m2 (enabled m) ->
  exists m3 m4, Diamond.at_most_one improve final whole cells_of rule declare m1 m3 /\ Diamond.at_most_one improve final whole cells_of rule declare m2 m4 /\
                alike m3 m4.
Proof.
  intros R E1 E2. apply (enabled_does improve final whole cells_of rule declare) in E1, E2.
  fold (meet improve final whole cells_of rule declare m1 m2).
  confluence E1 E2 ltac:(intros; first [ eapply meet_absorb_kept; eassumption | eapply meet_simple_kept; eassumption
                                       | eapply meet_drop_kept; eassumption | eapply meet_leave_kept; eassumption
                                       | eapply meet_kept_kept; eassumption | eapply meet_kept_plan; eassumption ]).
Qed.

Theorem ends_alike m m1 m2 :
  reached m -> reaches m m1 -> reaches m m2 -> enabled m1 = [] -> enabled m2 = [] -> alike m1 m2.
Proof. apply ends_from_confluence. exact local_confluence. Qed.

(* ------------------------------------------------------------ rules with no round *)

Section Unrounded.
Hypothesis unassumed : forall q, assumed (declare q) = None.

(* Where no question assumes anything of itself, no round is kept. *)
Lemma no_kept m j u e g r p v :
  reached m -> nth_error (tasks m) j = Some u -> decide improve final whole cells_of rule declare m j u = Some e ->
  resolve improve declare m u e = Kept g r p v -> False.
Proof.
  intros R Hj D Rs. destruct (kept_facts improve final whole cells_of rule declare m j u e g r p v R Hj D Rs) as (h & q & key & x & s & _ & _ & _ & Hg & Kh & _).
  destruct (reached_unrounded improve final whole cells_of rule declare unassumed m R) as [U _].
  apply find_group_some in Hg as [Hin _]. pose proof (U h Hin) as N. rewrite Kh in N. exact N.
Qed.

Theorem local_confluence_unrounded m m1 m2 :
  reached m -> In m1 (enabled m) -> In m2 (enabled m) ->
  exists m3 m4, Diamond.at_most_one improve final whole cells_of rule declare m1 m3 /\ Diamond.at_most_one improve final whole cells_of rule declare m2 m4 /\
                alike m3 m4.
Proof.
  intros R E1 E2. apply (enabled_does improve final whole cells_of rule declare) in E1, E2.
  fold (meet improve final whole cells_of rule declare m1 m2).
  confluence E1 E2 ltac:(intros; exfalso; eapply no_kept; eassumption).
Qed.

Theorem ends_alike_unrounded m m1 m2 :
  reached m -> reaches m m1 -> reaches m m2 -> enabled m1 = [] -> enabled m2 = [] -> alike m1 m2.
Proof. apply ends_from_confluence. exact local_confluence_unrounded. Qed.

End Unrounded.

End Closing.
