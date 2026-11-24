(* The chain of a group in a state whose chains end at Root, Root being a
   group and its own parent: a chain is complete (it ends at a group that
   is its own parent), more fuel leaves it as it is, it contains the
   chain of every group on it, and after a group that is not its own
   parent comes that group's parent. *)
From Stdlib Require Import List Bool Arith Lia.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.lemmas.Covering.
Import ListNotations.

(* Root is a group, and its own parent. *)
Definition rooted (s : state) : Prop := exists r, find_group s [] = Some r /\ up r = [].

Section Chains.
Variables (L : language) (s : state).

Definition stops (y : list nat) : bool := same_path (up_of s y) y.

Lemma climb_step n y : climb (S n) s y = if stops y then [y] else y :: climb n s (up_of s y).
Proof. reflexivity. Qed.

Lemma last_cons_ne {A} (a d : A) l : l <> [] -> last (a :: l) d = last l d.
Proof. destruct l; [contradiction|reflexivity]. Qed.

Lemma climb_not_nil n y : climb n s y <> [].
Proof. destruct (climb_head n s y) as [rest ->]. discriminate. Qed.

(* A climb that ends where it stops is the same with more fuel. *)
Lemma climb_stable n y : stops (last (climb n s y) [0]) = true -> forall m, n <= m -> climb m s y = climb n s y.
Proof.
  revert y. induction n as [|n IH]; intros y St m Hm.
  - cbn in St. destruct m as [|m]; [reflexivity|]. rewrite climb_step, St. reflexivity.
  - destruct m as [|m]; [lia|]. rewrite !climb_step. rewrite climb_step in St.
    destruct (stops y) eqn:Sy; [reflexivity|].
    rewrite last_cons_ne in St by apply climb_not_nil. f_equal. apply IH; [exact St|lia].
Qed.

(* Of a climb that ends where it stops, the climb from any group on it is
   in it. *)
Lemma climb_suffix n g y : stops (last (climb n s g) [0]) = true -> In y (climb n s g) ->
  forall m, n <= m -> incl (climb m s y) (climb n s g).
Proof.
  revert g. induction n as [|n IH]; intros g St Hy m Hm.
  - destruct Hy as [->|[]]. rewrite (climb_stable 0 y St m Hm). apply incl_refl.
  - rewrite climb_step in St, Hy |- *. destruct (stops g) eqn:Sg.
    + destruct Hy as [->|[]]. destruct m as [|m]; [lia|]. rewrite climb_step, Sg. apply incl_refl.
    + rewrite last_cons_ne in St by apply climb_not_nil. destruct Hy as [->|Hy].
      * destruct m as [|m]; [lia|]. rewrite climb_step, Sg.
        rewrite (climb_stable n (up_of s y) St m) by lia. apply incl_refl.
      * apply incl_tl. apply (IH (up_of s g) St Hy m). lia.
Qed.

(* Of a climb that ends where it stops, after a group that does not stop
   comes its parent. *)
Lemma climb_parent n g y : stops (last (climb n s g) [0]) = true -> In y (climb n s g) -> stops y = false ->
  In (up_of s y) (climb n s g).
Proof.
  revert g. induction n as [|n IH]; intros g St Hy Ny.
  - destruct Hy as [->|[]]. cbn in St. congruence.
  - rewrite climb_step in St, Hy |- *. destruct (stops g) eqn:Sg.
    + destruct Hy as [->|[]]. congruence.
    + rewrite last_cons_ne in St by apply climb_not_nil. destruct Hy as [->|Hy].
      * right. destruct (climb_head n s (up_of s y)) as [rest ->]. now left.
      * right. now apply IH.
Qed.

Lemma root_stops : rooted s -> stops [] = true.
Proof. intros (r & F & U). unfold stops, up_of. rewrite F, U. reflexivity. Qed.

Lemma climb_root n : rooted s -> climb n s [] = [[]].
Proof. intros R. destruct n; [reflexivity|]. rewrite climb_step, (root_stops R). reflexivity. Qed.

(* In a well-formed rooted state, every chain ends at Root. *)
Lemma chain_ends_at_root g : wf L s -> rooted s -> last (chain s g) [0] = [].
Proof.
  intros W R. pose proof R as (r & Fr & Ur).
  destruct (find_group s g) as [h|] eqn:F.
  - apply find_some in F as [Hh Hg]. apply same_path_eq in Hg. subst g.
    pose proof (wf_chains_reach_root L s W) as C. unfold chains_reach_root in C.
    rewrite forallb_forall in C. apply same_path_eq, C, Hh.
  - unfold chain. assert (Hn : length (groups s) <> 0).
    { apply find_some in Fr as [Hr _]. destruct (groups s); [contradiction|discriminate]. }
    destruct (length (groups s)) as [|n]; [contradiction|].
    assert (U : up_of s g = []) by (unfold up_of; now rewrite F).
    rewrite climb_step. unfold stops. rewrite U. fold stops.
    destruct (same_path [] g) eqn:E.
    + apply same_path_eq in E. subst g. congruence.
    + rewrite last_cons_ne by apply climb_not_nil. rewrite (climb_root n R). reflexivity.
Qed.

Lemma chain_stops g : wf L s -> rooted s -> stops (last (chain s g) [0]) = true.
Proof. intros W R. rewrite (chain_ends_at_root g W R). apply root_stops, R. Qed.

Lemma chain_suffix g y : wf L s -> rooted s -> In y (chain s g) -> incl (chain s y) (chain s g).
Proof. intros W R Hy. apply (climb_suffix _ g y (chain_stops g W R) Hy). lia. Qed.

Lemma chain_parent g y : wf L s -> rooted s -> In y (chain s g) -> stops y = false -> In (up_of s y) (chain s g).
Proof. intros W R. apply climb_parent, chain_stops; assumption. Qed.

Lemma last_in {A} (a d : A) l : In (last (a :: l) d) (a :: l).
Proof. revert a; induction l as [|b l IH]; intros a; [now left|]. right. apply IH. Qed.

Lemma root_in_chain g : wf L s -> rooted s -> In [] (chain s g).
Proof.
  intros W R. rewrite <- (chain_ends_at_root g W R) at 1.
  destruct (chain_head s g) as [rest E]. rewrite E. apply last_in.
Qed.

(* What fails on a chain fails below it. *)
Lemma failed_below g y : wf L s -> rooted s -> In y (chain s g) -> failed_at s y = true -> failed_at s g = true.
Proof.
  intros W R Hy F. unfold failed_at in *. apply existsb_exists in F as (x & Hx & Fx).
  apply existsb_exists. exists x. split; [exact (chain_suffix g y W R Hy x Hx)|exact Fx].
Qed.

Lemma store_below g y : wf L s -> rooted s -> In y (chain s g) -> incl (store_at s y) (store_at s g).
Proof.
  intros W R Hy e He. unfold store_at in *. apply in_flat_map in He as (x & Hx & He).
  apply in_flat_map. exists x. split; [exact (chain_suffix g y W R Hy x Hx)|exact He].
Qed.
End Chains.
