(* Each boolean of Checks.v that the search reads for a Prop is that Prop:
   [b ... = true <-> P ...], so the build fails where the two drift apart
   and a statement the search checks is the statement as written.

   [same] decides equality at every type, as the search's comparison of
   bytes does. Where a boolean ranges over a finite list in place of
   every name, fact, value or hole, the lemma proves the rest read
   alike, or read nothing. [clash_free_b] and [quiet_b] need the laws
   of the language, which every statement assumes. *)
From Stdlib Require Import List Bool PeanoNat Permutation Setoid Lia.
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.Information fixpoint.lemmas.General
  fixpoint.lemmas.Foundations fixpoint.lemmas.Assembly fixpoint.lemmas.Covering fixpoint.lemmas.Classes search.Checks.
Import ListNotations.

(* ------------------------------------------------------------ equality of the engine's names *)

Ltac word_eqb := intros [] []; cbn; rewrite ?Nat.eqb_eq; split; congruence.
Lemma block_eqb_eq : forall a b, block_eqb a b = true <-> a = b. Proof. word_eqb. Qed.
Lemma fact_eqb_eq : forall a b, fact_eqb a b = true <-> a = b. Proof. word_eqb. Qed.
Lemma action_eqb_eq : forall a b, action_eqb a b = true <-> a = b. Proof. word_eqb. Qed.
Lemma head_eqb_eq : forall a b, head_eqb a b = true <-> a = b. Proof. word_eqb. Qed.
Lemma description_eqb_eq : forall a b, description_eqb a b = true <-> a = b.
Proof. intros [] []; cbn; rewrite ?Nat.eqb_eq; split; congruence. Qed.
Lemma hole_eqb_eq a b : hole_eqb a b = true <-> a = b.
Proof.
  revert b; induction a as [b d|x IH h i]; intros [b' d'|y h' j]; cbn; try (split; congruence).
  - rewrite andb_true_iff, block_eqb_eq, description_eqb_eq. split; [intros [-> ->]|intros E; injection E]; auto.
  - rewrite !andb_true_iff, IH, head_eqb_eq, Nat.eqb_eq. split; [intros [[-> ->] ->]|intros E; injection E]; auto.
Qed.
Lemma act_eqb_eq a b : act_eqb a b = true <-> a = b.
Proof.
  destruct a as [a|a a'], b as [b|b b']; cbn; rewrite ?andb_true_iff, ?action_eqb_eq, ?value_eqb_eq; split; congruence || intuition congruence.
Qed.

(* A key no entry has is not found. *)
Lemma assoc_absent {B} (l : list (fact * B)) f : ~ In f (map fst l) -> assoc fact_eqb l f = None.
Proof.
  induction l as [|[k v] l IH]; intros N; cbn; [reflexivity|].
  destruct (fact_eqb f k) eqn:E; [apply fact_eqb_eq in E; subst; exfalso; apply N; now left|].
  apply IH. intros H; apply N; now right.
Qed.

(* A list each of whose members is matched, by [r], to its own member of
   another is a reordering of it, member by member alike. *)
Lemma matched_iff {A} (r : A -> A -> bool) (R : A -> A -> Prop) a b :
  Forall (fun x => forall y, r x y = true <-> R x y) a -> matched r a b = true <-> alike_lists R a b.
Proof.
  intros F. revert b. induction F as [|x a Hx F IH]; intros b; cbn.
  - destruct b as [|y b]; split; intros H; try discriminate.
    + exists []. split; constructor.
    + reflexivity.
    + destruct H as (b' & P & F2). inversion F2; subst. exfalso. eapply Permutation_nil_cons, Permutation_sym, P.
  - rewrite existsb_exists. split.
    + intros ((i, y) & Hin & E). cbn in E. apply andb_true_iff in E as [E1 E2]. apply IH in E2 as (b'' & P & F2).
      exists (y :: b''). split; [|constructor; [now apply Hx|exact F2]].
      eapply Permutation_trans; [apply (permutation_at b i y), indexed_nth, Hin|]. now constructor.
    + intros (b' & P & F2). inversion F2 as [|? y ? b'' Rxy F2']; subst.
      assert (Hy : In y b) by (eapply Permutation_in; [apply Permutation_sym, P|now left]).
      apply In_nth_error in Hy as (i & Hi). exists (i, y). split; [now apply in_indexed|]. cbn.
      apply andb_true_iff; split; [now apply Hx|]. apply IH. exists b''. split; [|exact F2'].
      apply Permutation_cons_inv with y. eapply Permutation_trans; [apply Permutation_sym, permutation_at, Hi|exact P].
Qed.

Lemma alike_lists_eq {A} (a b : list A) : alike_lists eq a b <-> Permutation a b.
Proof.
  split.
  - intros (b' & P & F). enough (a = b') by (subst; now apply Permutation_sym). clear P.
    induction F; congruence.
  - intros P. exists a. split; [now apply Permutation_sym|]. clear P. induction a; constructor; auto.
Qed.

Lemma forall_all {A} (P : A -> Prop) l : (forall x, P x) -> Forall P l.
Proof. intros H. induction l; constructor; auto. Qed.

Section Reflection.
Variable L : language.
Variable same : forall {A : Type}, A -> A -> bool.
(* [same] is equality, as the same bytes are. *)
Hypothesis same_spec : forall (A : Type) (x y : A), same x y = true <-> x = y.
Lemma same_true {A} (x y : A) : same x y = true -> x = y. Proof. apply same_spec. Qed.
Lemma same_refl {A} (x : A) : same x x = true. Proof. now apply same_spec. Qed.

Lemma member_iff {A} (x : A) l : member (@same) x l = true <-> In x l.
Proof.
  unfold member. rewrite existsb_exists. split.
  - intros (y & H & E). apply same_true in E. now subst.
  - intros H. exists x. split; [exact H|apply same_refl].
Qed.

Lemma same_list_iff {A} (a b : list A) : same_list (@same) a b = true <-> same_set a b.
Proof.
  unfold same_list, same_set, incl. rewrite andb_true_iff, !forallb_forall.
  split; intros [H1 H2]; split; intros x Hx; apply member_iff; auto; now apply member_iff, H1 || apply member_iff, H2.
Qed.

Lemma matched_same_iff {A} (a b : list A) : matched (@same A) a b = true <-> Permutation a b.
Proof. rewrite <- alike_lists_eq. apply matched_iff, forall_all. intros x y. apply same_spec. Qed.

Lemma option_same_iff {A} (r : A -> A -> bool) (R : A -> A -> Prop) a b :
  (forall x y, r x y = true <-> R x y) -> option_same r a b = true <-> option_rel R a b.
Proof. intros H. destruct a, b; cbn; try apply H; split; easy. Qed.

(* ------------------------------------------------------------ holds_task *)

Lemma task_alike_b_iff t u : task_alike_b (@same) t u = true <-> task_alike t u.
Proof.
  unfold task_alike_b, task_alike. rewrite !andb_true_iff, !same_spec, !same_path_eq, block_eqb_eq, same_list_iff.
  tauto.
Qed.

Theorem holds_task_b_iff s t : holds_task_b (@same) s t = true <-> holds_task s t.
Proof.
  unfold holds_task_b, holds_task. cbv zeta. destruct (joined_by t) as [[a b]|].
  - rewrite orb_true_iff, existsb_exists. split.
    + intros [H|(t' & Hin & H)]; [now left|right].
      destruct (joined_by t') as [[a' b']|] eqn:J; [|discriminate].
      apply andb_true_iff in H as [G H]. apply same_path_eq in G. now exists t', a', b'.
    + intros [H|(t' & a' & b' & Hin & J & G & H)]; [now left|right].
      exists t'. split; [exact Hin|]. now rewrite J, G, same_path_refl.
  - rewrite orb_true_iff, existsb_exists.
    assert (M : match stack t with ActionOf a :: _ => posted_above s (group_of t) a | _ => false end = true <->
                match stack t with ActionOf a :: _ => posted_above s (group_of t) a = true | _ => False end)
      by (destruct (stack t) as [|[] ?]; easy).
    rewrite M. split; (intros [(u & Hu & H)|H]; [left; exists u; split; [exact Hu|now apply task_alike_b_iff]|now right]).
Qed.

End Reflection.
