(* `takes_tell_stays` (Waits.v), proved from two facts of every step of a
   reached state, each checked by the search:
   - every state reached keeps its structure (`structured`): no two
     groups share a name, every parent is a group, every chain ends at
     Root, Root is a group and its own parent, and every task is in a
     group;
   - a step keeps the kind of every group it keeps, as far as a tell
     reads it (`kinds_stay`): whether it is seen through, and the block
     whose try it is.
   Where the tell is taken reads the kinds of the groups around the
   frame, the frame being on the chain of the group told in. A chain
   that stays, between two structured states, has the same parents on
   it, so the chain of the frame stays too, and its groups keep their
   kinds: neither which group is the frame nor which try is around it
   moves. A try opened in the step is a new group inside, never around.

   Cost: none; these are proofs. *)
From Stdlib Require Import List Bool PeanoNat Lia.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Foundations fixpoint.lemmas.Chains
  fixpoint.lemmas.Covering fixpoint.lemmas.Reads necessary.Barrier necessary.Waits.
Import ListNotations.

Section TakesTell.
Variable L : language.

(* ------------------------------------------------------------ the two facts *)

(* The parts of `well_formed` the chains of a state are read by. *)
Definition structured (s : state) : bool :=
  groups_apart s && parents_held s && chains_reach_root s && root_held s && tasks_in_groups s.

(* What a tell reads of a group's kind: whether it is seen through, and
   the block whose try it is. *)
Definition tell_role (k : kind) : bool * option block :=
  (match k with Trial _ | Round _ _ _ => true | _ => false end, match k with Try b => Some b | _ => None end).

Definition reached_structured : Prop := forall s, laws L -> reached L s -> structured s = true.

Definition kinds_stay : Prop :=
  forall s s2 y, laws L -> reached L s -> step L s s2 ->
    In y (map gid (groups s)) -> In y (map gid (groups s2)) -> tell_role (kind_at s2 y) = tell_role (kind_at s y).

(* ------------------------------------------------------------ chains of a structured state *)

Section Structured.
Variable s : state.
Hypothesis St : structured s = true.

Lemma st_apart : names_apart s.
Proof. unfold structured in St. repeat rewrite andb_true_iff in St. unfold names_apart. tauto. Qed.
Lemma st_parents : parents_held s = true.
Proof. unfold structured in St. repeat rewrite andb_true_iff in St. tauto. Qed.
Lemma st_reach : chains_reach_root s = true.
Proof. unfold structured in St. repeat rewrite andb_true_iff in St. tauto. Qed.
Lemma st_root : root_held s = true.
Proof. unfold structured in St. repeat rewrite andb_true_iff in St. tauto. Qed.

Lemma st_rooted : rooted s.
Proof.
  pose proof st_root as R. unfold root_held in R.
  apply existsb_exists in R as (r & Hr & E). apply andb_prop in E as [Er Ur].
  apply same_path_eq in Er, Ur. exists r. split; [|exact Ur].
  unfold find_group. destruct (find (fun h => same_path (gid h) []) (groups s)) as [h|] eqn:F.
  - apply find_some in F as [Hh Eh]. apply same_path_eq in Eh. f_equal.
    apply (names_apart_one s h r st_apart Hh Hr). congruence.
  - exfalso. apply (find_none _ _ F r) in Hr. rewrite Er in Hr. discriminate.
Qed.

Lemma st_ends g : last (chain s g) [0] = [].
Proof.
  pose proof st_rooted as (r & Fr & Ur).
  destruct (find_group s g) as [h|] eqn:F.
  - apply find_some in F as [Hh Hg]. apply same_path_eq in Hg. subst g.
    pose proof st_reach as C. unfold chains_reach_root in C. rewrite forallb_forall in C. apply same_path_eq, C, Hh.
  - unfold chain. assert (Hn : length (groups s) <> 0).
    { apply find_some in Fr as [Hr _]. destruct (groups s); [contradiction|discriminate]. }
    destruct (length (groups s)) as [|n]; [contradiction|].
    assert (U : up_of s g = []) by (unfold up_of; now rewrite F).
    rewrite climb_step. unfold stops. rewrite U. fold (stops s).
    destruct (same_path [] g) eqn:E.
    + apply same_path_eq in E. subst g. congruence.
    + rewrite last_cons_ne by apply climb_not_nil. rewrite (climb_root s n st_rooted). reflexivity.
Qed.

Lemma st_stops g : stops s (last (chain s g) [0]) = true.
Proof. rewrite st_ends. apply root_stops, st_rooted. Qed.

Lemma st_suffix g y : In y (chain s g) -> incl (chain s y) (chain s g).
Proof. intros Hy. apply (climb_suffix s _ g y (st_stops g) Hy). lia. Qed.

Lemma st_up_in z : In (up_of s z) (map gid (groups s)).
Proof.
  destruct st_rooted as (r & Fr & Ur). pose proof (find_group_some s _ r Fr) as [Hr Gr].
  unfold up_of. destruct (find_group s z) as [h|] eqn:F; [|rewrite <- Gr; now apply in_map].
  pose proof (find_group_some s _ h F) as [Hh _].
  pose proof st_parents as P. unfold parents_held in P. rewrite forallb_forall in P.
  pose proof (P h Hh) as Ph. apply orb_true_iff in Ph as [E|E].
  - apply same_path_eq in E. rewrite (names_apart_one s h r st_apart Hh Hr ltac:(congruence)), Ur, <- Gr.
    now apply in_map.
  - apply andb_prop in E as [_ E]. apply existsb_exists in E as (k & Hk & E). apply same_path_eq in E.
    rewrite <- E. now apply in_map.
Qed.

Lemma st_climb_in n g y : In y (climb n s g) -> y = g \/ In y (map gid (groups s)).
Proof.
  revert g. induction n as [|n IH]; intros g Hy.
  - destruct Hy as [<-|[]]; now left.
  - rewrite (climb_step s n g) in Hy. destruct (stops s g); [destruct Hy as [<-|[]]; now left|].
    destruct Hy as [<-|Hy]; [now left|]. right.
    destruct (IH _ Hy) as [->|H]; [apply st_up_in|exact H].
Qed.
End Structured.

(* On a climb, a group is followed by its parent. *)
Lemma climb_next n s g a y y' b : climb n s g = a ++ y :: y' :: b -> up_of s y = y'.
Proof.
  revert g a. induction n as [|n IH]; intros g a E.
  - destruct a as [|x [|x' a]]; discriminate E.
  - rewrite climb_step in E. destruct (stops s g); [destruct a as [|x [|x' a]]; discriminate E|].
    destruct a as [|x a].
    + injection E as -> E. destruct (climb_head n s (up_of s y)) as [rest R]. rewrite R in E. now injection E.
    + injection E as _ E. exact (IH _ _ E).
Qed.

(* Two structured states with one chain of [g] find the same parents on
   it. *)
Lemma ups_agree s s2 g y : structured s = true -> structured s2 = true -> chain s g = chain s2 g ->
  In y (chain s g) -> up_of s2 y = up_of s y.
Proof.
  intros S1 S2 C Hy. destruct (in_split _ _ Hy) as (a & rest & E).
  destruct rest as [|y' b].
  - (* the last: Root, its own parent in both *)
    assert (Ly : last (chain s g) [0] = y) by (rewrite E; apply last_last).
    pose proof (st_stops s S1 g) as T1. pose proof (st_stops s2 S2 g) as T2.
    rewrite <- C, Ly in T2. rewrite Ly in T1. unfold stops in T1, T2.
    apply same_path_eq in T1, T2. congruence.
  - unfold chain in E. rewrite (climb_next _ _ _ _ _ _ _ E).
    assert (E2 : climb (length (groups s2)) s2 g = a ++ y :: y' :: b) by (fold (chain s2 g); rewrite <- C; exact E).
    exact (climb_next _ _ _ _ _ _ _ E2).
Qed.

(* So the chain of a group on it is the same in both. *)
Lemma chain_of_member s s2 g y : structured s = true -> structured s2 = true -> chain s g = chain s2 g ->
  In y (chain s g) -> chain s2 y = chain s y.
Proof.
  intros S1 S2 C Hy. unfold chain.
  destruct (Nat.le_ge_cases (length (groups s)) (length (groups s2))) as [Le|Ge].
  - apply climb_agree; [|exact (st_stops s S1 y)|exact Le].
    intros z Hz. apply (ups_agree s s2 g z S1 S2 C). exact (st_suffix s S1 g y Hy z Hz).
  - symmetry. apply climb_agree; [|exact (st_stops s2 S2 y)|exact Ge].
    intros z Hz. symmetry. apply (ups_agree s s2 g z S1 S2 C).
    rewrite C. rewrite C in Hy. exact (st_suffix s2 S2 g y Hy z Hz).
Qed.

(* ------------------------------------------------------------ where a tell is taken *)

Lemma failed_on_chain s g y : structured s = true -> In y (chain s g) -> failed_at s g = false -> failed_at s y = false.
Proof.
  intros St Hy F. destruct (failed_at s y) eqn:E; [|reflexivity]. unfold failed_at in E.
  apply existsb_exists in E as (x & Hx & Ex). rewrite <- F. symmetry. unfold failed_at. apply existsb_exists.
  exists x. split; [exact (st_suffix s St g y Hy x Hx)|exact Ex].
Qed.

Lemma in_chain_groups s g y : structured s = true -> In g (map gid (groups s)) -> In y (chain s g) -> In y (map gid (groups s)).
Proof. intros St Hg Hy. destruct (st_climb_in s St _ g y Hy) as [->|H]; assumption. Qed.

Lemma frame_on_chain s g : In (frame_of s g) (chain s g).
Proof.
  unfold frame_of. destruct (filter _ (chain s g)) as [|x l] eqn:E; [apply chain_has|].
  cbn. assert (Hx : In x (filter (fun h => negb (through s h)) (chain s g))) by (rewrite E; now left).
  apply filter_In in Hx. apply Hx.
Qed.

(* Where a tell is taken: in the frame's try, else, for a fact read
   whole, where a try around the frame is the fact's block's. *)
Definition try_of (k : kind) : option block := snd (tell_role k).
Definition taken_around (s : state) g (f : fact) : bool :=
  match whole L f with
  | Some _ => existsb (fun h => match kind_of_group h with
                                | Try b => block_eqb b (owner L f) && within s (frame_of s g) (gid h) && negb (failed_at s (gid h))
                                | _ => false end) (groups s)
  | None => false
  end.
Lemma takes_tell_by_try s g f :
  takes_tell L s g f = match try_of (kind_at s (frame_of s g)) with Some b => block_eqb b (owner L f) | None => taken_around s g f end.
Proof. unfold takes_tell, taken_around, try_of. destruct (kind_at s (frame_of s g)); reflexivity. Qed.

Theorem takes_tell_stays_given : reached_structured -> kinds_stay ->
  forall s s2 g f, laws L -> reached L s -> step L s s2 ->
    In g (map gid (groups s)) -> In g (map gid (groups s2)) ->
    failed_at s g = false -> chain s g = chain s2 g ->
    takes_tell L s g f = false -> takes_tell L s2 g f = false.
Proof.
  intros Hst Hk s s2 g f Hl Hr Hs Gs Gs2 Fs C T.
  assert (Hr2 : reached L s2)
    by (destruct Hr as (m & bs & gv & R); exists m, bs, gv; eapply Relations.Relation_Operators.rt_trans; [exact R|apply Relations.Relation_Operators.rt_step, Hs]).
  pose proof (Hst s Hl Hr) as S1. pose proof (Hst s2 Hl Hr2) as S2.
  assert (Role : forall y, In y (chain s g) -> tell_role (kind_at s2 y) = tell_role (kind_at s y)).
  { intros y Hy. apply (Hk s s2 y Hl Hr Hs); [exact (in_chain_groups s g y S1 Gs Hy)|].
    rewrite C in Hy. exact (in_chain_groups s2 g y S2 Gs2 Hy). }
  assert (Fr : frame_of s2 g = frame_of s g).
  { unfold frame_of. rewrite <- C. f_equal. apply filter_ext_in. intros y Hy. unfold through.
    pose proof (Role y Hy) as R. unfold tell_role in R. injection R as R1 _. now rewrite R1. }
  rewrite takes_tell_by_try in T |- *. rewrite Fr.
  pose proof (frame_on_chain s g) as HF. set (F := frame_of s g) in *.
  assert (Tr : try_of (kind_at s2 F) = try_of (kind_at s F)) by (unfold try_of; now rewrite (Role F HF)).
  rewrite Tr. destruct (try_of (kind_at s F)) as [b|]; [exact T|].
  unfold taken_around in T |- *. rewrite Fr. destruct (whole L f); [|reflexivity].
  destruct (existsb _ (groups s2)) eqn:E2; [|reflexivity]. exfalso.
  apply existsb_exists in E2 as (h & Hh & Eh). destruct (kind_of_group h) as [| |b| | |] eqn:Kh; try discriminate Eh.
  apply andb_prop in Eh as [Eh NF]. apply andb_prop in Eh as [B W].
  (* the try is around the frame, so on the chain, in both *)
  assert (Hc2 : In (gid h) (chain s2 F)).
  { unfold within in W. apply existsb_exists in W as (x & Hx & Ex). apply same_path_eq in Ex. now subst x. }
  rewrite (chain_of_member s s2 g F S1 S2 C HF) in Hc2.
  pose proof (st_suffix s S1 g F HF _ Hc2) as Hcg.
  (* its kind is the same in both *)
  pose proof (Role _ Hcg) as R. assert (K2 : kind_at s2 (gid h) = Try b).
  { unfold kind_at. rewrite (find_group_named s2 h (st_apart s2 S2) Hh). exact Kh. }
  rewrite K2 in R. unfold tell_role in R. injection R as _ R.
  destruct (find_group s (gid h)) as [h'|] eqn:Fh; [|unfold kind_at in R; rewrite Fh in R; discriminate R].
  destruct (find_group_some s _ h' Fh) as [Hh' Gh'].
  unfold kind_at in R. rewrite Fh in R. destruct (kind_of_group h') as [| |b'| | |] eqn:Kh'; try discriminate R.
  injection R as ->.
  apply Bool.not_true_iff_false in T. apply T. apply existsb_exists. exists h'. split; [exact Hh'|].
  rewrite Kh', B, Gh'. cbn. rewrite (failed_on_chain s g _ S1 Hcg Fs). cbn.
  rewrite andb_true_r. unfold within. apply existsb_exists. exists (gid h). split; [exact Hc2|apply same_path_refl].
Qed.
(* A task of the group in both states puts the group in both. *)
Lemma task_group s t : structured s = true -> In t (tasks s) -> In (group_of t) (map gid (groups s)).
Proof.
  intros St Ht. unfold structured in St. repeat rewrite andb_true_iff in St. destruct St as (_ & Tg).
  unfold tasks_in_groups in Tg. rewrite forallb_forall in Tg. pose proof (Tg t Ht) as Tt. apply existsb_exists in Tt as (h & Hh & E).
  apply same_path_eq in E. rewrite <- E. now apply in_map.
Qed.

Theorem takes_tell_stays_holds : reached_structured -> kinds_stay -> takes_tell_stays L.
Proof.
  intros Hst Hk s s2 g f t Hl Hr Hs Ht Ht2 <- Fs _ C T.
  assert (Hr2 : reached L s2)
    by (destruct Hr as (m & bs & gv & R); exists m, bs, gv; eapply Relations.Relation_Operators.rt_trans; [exact R|apply Relations.Relation_Operators.rt_step, Hs]).
  apply (takes_tell_stays_given Hst Hk s s2 _ f Hl Hr Hs); try assumption.
  - exact (task_group s t (Hst s Hl Hr) Ht).
  - exact (task_group s2 t (Hst s2 Hl Hr2) Ht2).
Qed.

Theorem waits_on_is_enough_holds : reached_structured -> kinds_stay -> waits_on_is_enough L.
Proof. intros Hst Hk. apply waits_on_is_enough_from_takes_tell, takes_tell_stays_holds; assumption. Qed.
End TakesTell.
