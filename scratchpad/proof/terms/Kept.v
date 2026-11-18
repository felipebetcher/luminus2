(* A hole left open in a kept answer is a parameter of the answer.

   A rule that answers a question may make holes and leave some open in
   its answer. The question is answered in a scope of `k` variables (its
   canonical form, `Canonical.v`); a hole made there is mentioned with
   those variables as its context. A rule sees a hole it made only as the
   hole it made i-th: a name is compared by identity and never read as a
   number (the design's names by occurrence, `../conduct/`, #1041). So
   what a rule answers is a template, a term over the `k` variables of
   the scope and `n` more, one for each hole it made and left open, and
   the answer at a place is that template with the holes made there put
   in (`instantiate`).

   - `kept_is_the_template`: the answer found at one place, with the holes
     made there taken back out (`abstract`), is the template: what is kept
     is a function of the question alone, so it is kept under the
     question's key with no hole of the place in it.
   - `taken_again_is_answered_again`: the kept answer given the holes made
     at another place is what answering again there gives.
   - `askers_share_no_hole`: two places that make distinct holes get
     answers that share no hole but those of the template.
   - `taking_again_is_reading_through`: giving the template the scope and
     the fresh holes is reading through a contextual hole whose body is
     the template, mentioned with the scope and the fresh holes. It is the
     mechanism of `Terms.contextual_commutes`, not a second one.

   What the record of such an answer keeps: the template, the number `n`
   of holes it leaves open, and what each is told when it is made (its
   type, over the scope and the holes before it: a telescope, which is a
   list part, item i under i). The asker makes `n` holes of its own with
   those and instantiates. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Terms Shape Canonical.
Import ListNotations.
Set Warnings "-register-all".

Section Kept.
Variable outline : Type.
Variable slots : outline -> list nat.


(* The variables of a scope of `k`, as terms. *)
Definition vars (k : nat) : list (term outline) := map Var (seq 0 k).

(* The terms put in a template: the scope as it is, then each hole made,
   mentioned with the scope. *)
Definition given (k : nat) (holes : list nat) : list (term outline) := vars k ++ map (fun h => Hole h (vars k)) holes.

Definition instantiate (k : nat) (holes : list nat) (T : term outline) : term outline := subst slots 0 (given k holes) T.

Fixpoint position (h : nat) (l : list nat) : option nat :=
  match l with [] => None | x :: rest => if Nat.eqb h x then Some 0 else option_map S (position h rest) end.

(* Each hole of `holes` taken back out: a mention of the i-th, under `b`
   binders, becomes the variable `b + k + i`. *)
Fixpoint abstract (k : nat) (holes : list nat) (b : nat) (t : term outline) : term outline :=
  match t with
  | Var i => Var i
  | Hole h a =>
      match position h holes with
      | Some i => Var (b + k + i)
      | None => Hole h (map (abstract k holes b) a)
      end
  | Node o ps => Node o (along (fun b' p => abstract k holes (b + b') p) ps (slots o))
  end.

Lemma position_nth holes i : NoDup holes -> i < length holes -> position (nth i holes 0) holes = Some i.
Proof.
  revert i. induction holes as [|x l IH]; intros i N L; simpl in *; [lia |].
  inversion N; subst. destruct i as [|i].
  - rewrite Nat.eqb_refl. auto.
  - destruct (Nat.eqb (nth i l 0) x) eqn:E.
    + apply Nat.eqb_eq in E. subst. exfalso. apply H1. apply nth_In. lia.
    + rewrite IH by (auto; lia). auto.
Qed.

Lemma position_none h holes : ~ In h holes -> position h holes = None.
Proof.
  induction holes as [|x l IH]; simpl; auto. intros N.
  destruct (Nat.eqb h x) eqn:E; [apply Nat.eqb_eq in E; subst; exfalso; apply N; left; auto |]. rewrite IH; auto.
Qed.

(* A template mentions no hole of `holes`. *)
Definition avoids (holes : list nat) (T : term outline) : Prop := forall h, In h (atoms outline T) -> ~ In h holes.

Lemma length_given k holes : length (given k holes) = k + length holes.
Proof. unfold given, vars. rewrite length_app, !length_map, length_seq. auto. Qed.

(* Taking out the holes just put in gives the template back. *)
Lemma abstract_instantiate k holes T : NoDup holes -> avoids holes T ->
  forall b, scoped slots (b + k + length holes) T -> abstract k holes b (subst slots b (given k holes) T) = T.
Proof.
  intros N. induction T as [i|h a IH|o ps IH] using term_ind'; intros A b S; simpl in *.
  - destruct (i <? b) eqn:E; simpl; auto. apply Nat.ltb_ge in E.
    destruct (Nat.lt_ge_cases (i - b) k) as [L | L].
    + unfold given. rewrite app_nth1 by (unfold vars; rewrite length_map, length_seq; lia).
      unfold vars. rewrite nth_vars by lia. simpl. replace (i - b <? 0) with false by auto. simpl. f_equal. lia.
    + unfold given. rewrite app_nth2 by (unfold vars; rewrite length_map, length_seq; lia).
      unfold vars at 1. rewrite length_map, length_seq.
      rewrite (nth_indep _ _ (Hole 0 (vars k))) by (rewrite length_map; lia).
      rewrite (map_nth (fun h => Hole h (vars k)) holes 0). simpl.
      rewrite position_nth by (auto; lia). f_equal. lia.
  - rewrite position_none.
    + f_equal. rewrite map_map. apply map_id_forall. apply all_map in S. rewrite Forall_forall in *.
      intros x I. apply IH; auto. intros h' H'. apply A. right. apply in_flat_map. eauto.
    + apply A. left. auto.
  - f_equal. rewrite along_along. transitivity (along (fun _ p => p) ps (slots o)); [| apply along_id].
    eapply along_ext; [exact S |]. rewrite Forall_forall in *. intros p I b' Sp. apply IH; auto.
    + intros h' H'. apply A. apply in_flat_map. eauto.
    + replace (b + b' + k + length holes) with (b + k + length holes + b') by lia. auto.
Qed.

(* ------------------------------------------------------------ a rule's run *)

Variable k : nat.

(* What a rule answers, at a place where the holes it makes are named
   `holes`, in order: its template with them put in. *)
Definition answer_at (template : term outline) (holes : list nat) : term outline := instantiate k holes template.

(* The answer kept: the answer found at one place, its holes taken out. *)
Definition kept (holes : list nat) (found : term outline) : term outline := abstract k holes 0 found.

Theorem kept_is_the_template T holes : NoDup holes -> avoids holes T ->
  scoped slots (k + length holes) T -> kept holes (answer_at T holes) = T.
Proof. intros N A S. apply abstract_instantiate; auto. Qed.

(* Taken again where the holes made are `others`: what answering there
   gives. *)
Theorem taken_again_is_answered_again T holes others : NoDup holes -> avoids holes T ->
  scoped slots (k + length holes) T -> length others = length holes ->
  instantiate k others (kept holes (answer_at T holes)) = answer_at T others.
Proof. intros N A S L. rewrite kept_is_the_template; auto. Qed.

(* ------------------------------------------------------------ no hole shared *)

Lemma atoms_shift t : forall c n, atoms outline (shift slots c n t) = atoms outline t.
Proof.
  induction t as [i|h a IH|o ps IH] using term_ind'; intros c n; simpl.
  - destruct (i <? c); auto.
  - f_equal. induction IH; simpl; auto. rewrite H, IHIH. auto.
  - transitivity (flat_map (atoms outline) ps); [| auto].
    generalize (slots o). induction IH; intros bs; simpl; auto. rewrite H, IHIH. auto.
Qed.

Lemma atoms_subst X t : forall n h, scoped slots (n + length X) t -> In h (atoms outline (subst slots n X t)) ->
  In h (atoms outline t) \/ exists x, In x X /\ In h (atoms outline x).
Proof.
  induction t as [i|g a IH|o ps IH] using term_ind'; intros n h S I; simpl in *.
  - destruct (i <? n) eqn:E; simpl in I; [tauto |]. apply Nat.ltb_ge in E. rewrite atoms_shift in I.
    right. exists (nth (i - n) X (Hole 0 [])). split; auto. apply nth_In. lia.
  - destruct I as [<- | I]; [left; left; auto |]. apply in_flat_map in I. destruct I as [x [J K]].
    apply in_map_iff in J. destruct J as [y [<- J]]. apply all_map in S. rewrite Forall_forall in *.
    destruct (IH y J n h (S y J) K) as [L | R]; [| auto]. left. right. apply in_flat_map. eauto.
  - apply in_flat_map in I. destruct I as [x [J K]].
    assert (G : forall bs, In x (along (fun b p => subst slots (n + b) X p) ps bs) ->
      all (along (fun b p => scoped slots (n + length X + b) p) ps bs) ->
      In h (flat_map (atoms outline) ps) \/ exists y, In y X /\ In h (atoms outline y)).
    { clear S J. induction ps as [|p ps IHp]; intros bs J S; simpl in *; [tauto |].
      inversion IH; subst. destruct S as [Sp Sps]. destruct J as [<- | J].
      - destruct (H1 (n + hd 0 bs) h) as [L | R]; auto.
        + replace (n + hd 0 bs + length X) with (n + length X + hd 0 bs) by lia. auto.
        + left. apply in_or_app. auto.
      - destruct (IHp H2 (tl bs) J Sps) as [L | R]; auto. left. apply in_or_app. auto. }
    apply (G (slots o)); auto.
Qed.

Lemma atoms_vars h k' : ~ In h (flat_map (atoms outline) (vars k')).
Proof.
  unfold vars. generalize 0. induction k' as [|k' IH]; intros s; simpl; auto.
Qed.

(* Two places that make distinct holes: a hole in both answers is one of
   the template's. *)
Theorem askers_share_no_hole T holes others h :
  scoped slots (k + length holes) T -> length others = length holes ->
  (forall x, In x holes -> ~ In x others) ->
  In h (atoms outline (answer_at T holes)) -> In h (atoms outline (answer_at T others)) ->
  In h (atoms outline T).
Proof.
  intros S L D I1 I2. unfold answer_at, instantiate in *.
  assert (Hg : forall hs h', In h' (atoms outline T) \/ (exists x, In x (given k hs) /\ In h' (atoms outline x)) ->
    In h' (atoms outline T) \/ In h' hs).
  { intros hs h' [A | [x [J A]]]; [auto |]. right. unfold given in J. apply in_app_or in J. destruct J as [J | J].
    - exfalso. apply (atoms_vars h' k). apply in_flat_map. eauto.
    - apply in_map_iff in J. destruct J as [y [<- J]]. simpl in A. destruct A as [<- | A]; auto.
      exfalso. apply (atoms_vars h' k). auto. }
  destruct (Hg holes h (atoms_subst _ T 0 h ltac:(rewrite length_given; exact S) I1)) as [A | A1]; auto.
  destruct (Hg others h (atoms_subst _ T 0 h ltac:(rewrite length_given, L; exact S) I2)) as [A | A2]; auto.
  exfalso. apply (D h); auto.
Qed.

(* Taking the kept answer again is reading through a contextual hole
   whose body is the template, mentioned with the scope and the holes
   made: the same `subst`. *)
Theorem taking_again_is_reading_through content c T holes :
  content c = Some T -> (forall h, In h holes -> content h = None) ->
  rewrite slots content (Hole c (given k holes)) = instantiate k holes T.
Proof.
  intros E F. simpl. rewrite E. unfold instantiate. f_equal.
  assert (V : forall k', map (rewrite slots content) (vars k') = vars k').
  { intros k'. unfold vars. rewrite map_map. auto. }
  unfold given. rewrite map_app, V. f_equal. rewrite map_map. apply map_ext_in. intros h I. simpl.
  rewrite (F h I), V. auto.
Qed.

End Kept.
