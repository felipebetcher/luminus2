(* Two steps meet again, and two runs that end without the fault end
   alike, for every rule.

   Local confluence of `does`, the steps of tasks and groups with the
   fault check left out, from its three cases: two tasks
   (DiamondTasks.v), a task and a group, and two groups
   (DiamondGroups.v), where a round kept as its rule answers is taken as
   DiamondRounds.v gives it. Then Tiling.v's lemma over `does`, with
   alike machines doing alike (Respect.v): two runs of `does` from a
   reached machine that end, end alike, and no run is asked to end.

   A run of the machine that never takes the fault is a run of `does`:
   where no frozen fact has moved, the steps enabled are those of `does`
   (`enabled_does`), and a machine with no step enabled has none of
   `does`. So two runs that end without the fault end alike (`ends_alike`).
   A run that takes the fault is not compared: the fault follows the order
   of steps. The diamonds meet by steps of `does`, which may pass a moved
   frozen fact, so the tiling is over `does` and not over the machine's
   steps.

   Where no question assumes anything of itself, no round is ever kept,
   and the same holds with nothing taken from DiamondRounds.v. *)
From Stdlib Require Import List Arith Relations.
From Proof Require Import Design Machine Invariants Independence Alike Respect Diamond DiamondTasks DiamondGroups DiamondRounds
  Unrounded Tiling.
Import ListNotations.

Section Closing.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable whole : nat -> option nat.
Variable cells_of : nat -> list nat.
Variable shape_of : nat -> shape.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
Hypothesis laws : join_laws improve.
Hypothesis kept : final_is_kept improve final.

Local Abbreviation enabled := (enabled improve final whole cells_of shape_of rule declare).
Local Abbreviation reached := (reached improve final whole cells_of shape_of rule declare).
Local Abbreviation does := (does improve final whole cells_of shape_of rule declare).
Local Abbreviation meet := (meet improve final whole cells_of shape_of rule declare).

(* A step of the machine other than the fault. *)
Definition goes (m m1 : machine) := moved_frozen improve whole m = None /\ In m1 (enabled m).

Lemma goes_does m m1 : goes m m1 -> does m m1.
Proof. intros [M E]. apply (enabled_does improve final whole cells_of shape_of rule declare m m1 M), E. Qed.

(* A machine with no step enabled has none of `does`. *)
Lemma ended_does m : enabled m = [] -> forall m1, ~ does m m1.
Proof.
  intros E m1 D. destruct (moved_frozen improve whole m) as [[[y f] x] |] eqn:M.
  - unfold Machine.enabled in E. rewrite M in E. discriminate.
  - apply (enabled_does improve final whole cells_of shape_of rule declare m m1 M) in D. rewrite E in D. exact D.
Qed.

(* Alike machines do alike. *)
Lemma alike_does m m' m1 :
  wf improve m -> wf improve m' -> alike m m' -> does m m1 -> exists m1', does m' m1' /\ alike m1 m1'.
Proof.
  intros (_ & Nm & _ & _ & _ & _ & Wo & _ & _ & _ & Xo & _ & Fr & Op & It & _ & _) (_ & Nm' & _) H D.
  assert (Hm : machines_alike m m') by (split; [| split]; assumption).
  assert (R : ready m) by (split; [| split]; assumption).
  destruct D as [i t m1 Hi St | h m1 Hin Hr Gs].
  - assert (Ht : In t (tasks m')) by (apply Permutation.Permutation_in with (tasks m); [apply up_to_eq, H | eapply nth_error_In; eassumption]).
    apply In_nth_error in Ht as [i' Hi'].
    pose proof (step_task_alike improve final whole cells_of shape_of rule declare m m' i i' t Hm R Hi Hi') as S. rewrite St in S.
    destruct (step_task improve final cells_of shape_of rule declare m' i' t) as [m1' |] eqn:St'; [| contradiction].
    exists m1'. split; [apply (does_task improve final whole cells_of shape_of rule declare m' i' t); assumption | assumption].
  - pose proof (group_step_alike improve final whole cells_of shape_of rule declare m m' (gid h) Hm R Op It) as S. rewrite Gs in S.
    destruct (group_step improve final whole cells_of shape_of rule declare m' (gid h)) as [m1' |] eqn:Gs'; [| contradiction].
    pose proof (find_group_alike m m' (gid h) Hm) as F.
    assert (Fh : find_group m (gid h) <> None).
    { unfold find_group. intro E0. pose proof (find_none _ _ E0 h Hin) as C. simpl in C. rewrite same_path_refl in C. discriminate. }
    destruct (find_group m (gid h)) as [x |], (find_group m' (gid h)) as [x' |] eqn:Ex'; simpl in F; try contradiction.
    apply find_group_some in Ex' as [Hin' Hg']. destruct F as (Hg & _).
    exists m1'. split; [| assumption]. apply (does_group improve final whole cells_of shape_of rule declare m' x'); [assumption | congruence | rewrite Hg'; assumption].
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

(* Two runs of `does` that end, end alike, from local confluence. *)
Lemma ends_from_confluence :
  (forall m m1 m2, reached m -> does m m1 -> does m m2 -> meet m1 m2) ->
  forall m m1 m2, reached m -> clos_refl_trans machine does m m1 -> clos_refl_trans machine does m m2 ->
  (forall x, ~ does m1 x) -> (forall x, ~ does m2 x) -> alike m1 m2.
Proof.
  intros LC m m1 m2 R R1 R2 E1 E2.
  destruct (alike_equiv whole cells_of shape_of rule declare) as (Rf & Sy & Tr).
  apply (ends_alike_tiled machine does alike reached Rf Sy Tr (reached_does improve final whole cells_of shape_of rule declare)) with (a := m);
    try assumption.
  intros a a' b Ha Ha' H Eb.
  apply (alike_does a a' b); try assumption; apply (reached_invariants improve final whole cells_of shape_of rule declare); assumption.
Qed.

(* A run that never takes the fault, and ends: a run of `does` that ends. *)
Lemma goes_runs m m1 : clos_refl_trans machine goes m m1 -> clos_refl_trans machine does m m1.
Proof.
  induction 1 as [x y H | x | x y z _ IH1 _ IH2]; [apply rt_step, goes_does, H | apply rt_refl | eapply rt_trans; eassumption].
Qed.

Theorem local_confluence m m1 m2 : reached m -> does m m1 -> does m m2 -> meet m1 m2.
Proof.
  intros R E1 E2.
  confluence E1 E2 ltac:(intros; first [ eapply meet_absorb_kept; eassumption | eapply meet_simple_kept; eassumption
                                       | eapply meet_drop_kept; eassumption | eapply meet_leave_kept; eassumption
                                       | eapply meet_kept_kept; eassumption | eapply meet_kept_plan; eassumption ]).
Qed.

(* Two runs from a reached machine that end without taking the fault end
   alike. *)
Theorem ends_alike m m1 m2 :
  reached m -> clos_refl_trans machine goes m m1 -> clos_refl_trans machine goes m m2 -> enabled m1 = [] -> enabled m2 = [] ->
  alike m1 m2.
Proof.
  intros R R1 R2 E1 E2.
  apply (ends_from_confluence local_confluence m m1 m2 R (goes_runs m m1 R1) (goes_runs m m2 R2) (ended_does m1 E1) (ended_does m2 E2)).
Qed.

(* ------------------------------------------------------------ rules with no round *)

Section Unrounded.
Hypothesis unassumed : forall q, assumed (declare q) = None.

(* Where no question assumes anything of itself, no round is kept. *)
Lemma no_kept m j u e g r p v :
  reached m -> nth_error (tasks m) j = Some u -> decide improve final cells_of shape_of rule declare m j u = Some e ->
  resolve improve declare m u e = Kept g r p v -> False.
Proof.
  intros R Hj D Rs. destruct (kept_facts improve final whole cells_of shape_of rule declare m j u e g r p v R Hj D Rs) as (h & q & key & x & s & _ & _ & _ & Hg & Kh & _).
  destruct (reached_unrounded improve final whole cells_of shape_of rule declare unassumed m R) as [U _].
  apply find_group_some in Hg as [Hin _]. pose proof (U h Hin) as N. rewrite Kh in N. exact N.
Qed.

Theorem local_confluence_unrounded m m1 m2 : reached m -> does m m1 -> does m m2 -> meet m1 m2.
Proof. intros R E1 E2. confluence E1 E2 ltac:(intros; exfalso; eapply no_kept; eassumption). Qed.

Theorem ends_alike_unrounded m m1 m2 :
  reached m -> clos_refl_trans machine goes m m1 -> clos_refl_trans machine goes m m2 -> enabled m1 = [] -> enabled m2 = [] ->
  alike m1 m2.
Proof.
  intros R R1 R2 E1 E2.
  apply (ends_from_confluence local_confluence_unrounded m m1 m2 R (goes_runs m m1 R1) (goes_runs m m2 R2) (ended_does m1 E1) (ended_does m2 E2)).
Qed.

End Unrounded.

End Closing.
