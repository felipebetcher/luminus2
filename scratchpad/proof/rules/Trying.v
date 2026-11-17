(* Trying in the kernel: a comparison taken one way, and where that way
   does not stand, another.

   The kernel compares two mentions of one head as written before it
   opens them. As written, the comparison tells a fact of levels (the two
   mentions are at one level); where the facts told so far refuse it, the
   fact is taken back and both sides are opened and compared again, which
   tells other facts, or none. A store of facts is refused or not, and a
   store that holds more is refused wherever a part of it is (`antitone`):
   a "no" stays a no as facts are told. The kernel takes the first way
   that stands, in the order it meets the comparisons (`greedy`).

   - `greedy_depends_on_order`: the block is admitted in one order of two
     comparisons and refused in the other. The first way tells a fact the
     second does not need (as written: one level; opened: nothing), and
     another comparison needs a fact that refuses it.
   - `shortcut_order_free`: where the first way of each comparison tells
     nothing the other way would not also tell (a shortcut: it saves work
     and decides nothing), the kernel admits the block in one order
     exactly when it does in every order: exactly when the first ways
     together stand.
   - `followed_order_free`: where each comparison is given the way to
     take (a certificate, from whoever searched), the kernel tries
     nothing, and admits the block in one order exactly when it does in
     every order, whatever the ways tell.
   So a kernel that tries keeps the order of comparisons out of its
   verdict only where each try is a shortcut; otherwise the way each
   comparison takes must be given to it. *)
From Stdlib Require Import List Bool Arith Permutation.
Import ListNotations.

Section Trying.
Variable fact : Type.
(* Whether a store of facts stands. *)
Variable ok : list fact -> bool.
Hypothesis antitone : forall l m, incl l m -> ok m = true -> ok l = true.

Lemma ok_same l m : incl l m -> incl m l -> ok l = ok m.
Proof.
  intros A B. destruct (ok l) eqn:L, (ok m) eqn:M; auto.
  - rewrite (antitone _ _ B L) in M. discriminate.
  - rewrite (antitone _ _ A M) in L. discriminate.
Qed.

(* A comparison: the way tried first, and the other way where there is
   one. *)
Record comparison := Comparison { first : list fact; other : option (list fact) }.

Fixpoint greedy (store : list fact) (cs : list comparison) : option (list fact) :=
  match cs with
  | [] => Some store
  | c :: rest =>
      if ok (first c ++ store) then greedy (first c ++ store) rest
      else match other c with
           | Some f => if ok (f ++ store) then greedy (f ++ store) rest else None
           | None => None
           end
  end.

Definition firsts (cs : list comparison) := concat (map first cs).

Lemma incl_swap (a b c : list fact) : incl (a ++ b ++ c) (b ++ a ++ c).
Proof. intros x I. repeat (apply in_app_or in I; destruct I as [I|I]); apply in_or_app; [right; apply in_or_app; left | left | right; apply in_or_app; right]; auto. Qed.

Lemma concat_incl (ls ls' : list (list fact)) :
  (forall l, In l ls -> In l ls') -> incl (concat ls) (concat ls').
Proof.
  intros H x I. apply in_concat in I. destruct I as [l [Il Ix]]. apply in_concat. eauto.
Qed.

Lemma before_store (a b store : list fact) : incl a b -> incl (a ++ store) (b ++ store).
Proof. intros H. apply incl_app; [apply incl_appl; auto | apply incl_appr, incl_refl]. Qed.

(* Where each first way tells nothing the other way would not, the
   kernel admits exactly where the first ways together stand. *)
Lemma shortcut_greedy cs : forall store,
  ok store = true ->
  (forall c f, In c cs -> other c = Some f -> incl (first c) f) ->
  (greedy store cs <> None <-> ok (firsts cs ++ store) = true).
Proof.
  induction cs as [|c rest IH]; intros store O S; simpl.
  - unfold firsts. simpl. split; intros; [exact O | discriminate].
  - unfold firsts. simpl. fold (firsts rest). rewrite <- app_assoc.
    assert (Up : ok (first c ++ firsts rest ++ store) = true -> ok (first c ++ store) = true).
    { apply antitone. apply incl_app; [apply incl_appl, incl_refl | apply incl_appr, incl_appr, incl_refl]. }
    destruct (ok (first c ++ store)) eqn:E.
    + rewrite IH; [| exact E | intros; apply S; simpl; auto].
      rewrite (ok_same (firsts rest ++ first c ++ store) (first c ++ firsts rest ++ store)); [tauto | apply incl_swap | apply incl_swap].
    + assert (F : ok (first c ++ firsts rest ++ store) = false)
        by (destruct (ok (first c ++ firsts rest ++ store)); [discriminate (Up eq_refl) | reflexivity]).
      rewrite F. destruct (other c) as [f|] eqn:Oc.
      * assert (G : ok (f ++ store) = false).
        { destruct (ok (f ++ store)) eqn:G; auto. rewrite (antitone _ _ (before_store _ _ store (S c f (or_introl eq_refl) Oc)) G) in E. discriminate. }
        rewrite G. split; intros H; [destruct (H eq_refl) | discriminate].
      * split; intros H; [destruct (H eq_refl) | discriminate].
Qed.

Theorem shortcut_order_free cs cs' store :
  Permutation cs cs' -> ok store = true ->
  (forall c f, In c cs -> other c = Some f -> incl (first c) f) ->
  (greedy store cs <> None <-> greedy store cs' <> None).
Proof.
  intros P O S.
  rewrite (shortcut_greedy cs store O S), (shortcut_greedy cs' store O); [| intros c f I; apply S; eapply Permutation_in; [apply Permutation_sym |]; eauto].
  assert (I : forall a b, Permutation a b -> incl (firsts a) (firsts b)).
  { intros a b Q. apply concat_incl. intros l Il. apply in_map_iff in Il. destruct Il as [c [<- Ic]].
    apply in_map. eapply Permutation_in; eauto. }
  rewrite (ok_same (firsts cs ++ store) (firsts cs' ++ store)); [tauto | |];
    apply before_store, I; [| apply Permutation_sym]; auto.
Qed.

(* Given the way each comparison takes, the kernel tries nothing. *)
Fixpoint follow (store : list fact) (ways : list (list fact)) : option (list fact) :=
  match ways with
  | [] => Some store
  | f :: rest => if ok (f ++ store) then follow (f ++ store) rest else None
  end.

Lemma follow_stands ways : forall store,
  ok store = true -> (follow store ways <> None <-> ok (concat ways ++ store) = true).
Proof.
  induction ways as [|f rest IH]; intros store O; simpl.
  - split; intros; [exact O | discriminate].
  - rewrite <- app_assoc. destruct (ok (f ++ store)) eqn:E.
    + rewrite IH; auto.
      rewrite (ok_same (concat rest ++ f ++ store) (f ++ concat rest ++ store)); [tauto | apply incl_swap | apply incl_swap].
    + assert (F : ok (f ++ concat rest ++ store) = false).
      { destruct (ok (f ++ concat rest ++ store)) eqn:G; auto.
        rewrite (antitone (f ++ store) (f ++ concat rest ++ store)) in E; auto.
        apply incl_app; [apply incl_appl, incl_refl | apply incl_appr, incl_appr, incl_refl]. }
      rewrite F. split; intros H; [destruct (H eq_refl) | discriminate].
Qed.

Theorem followed_order_free ways ways' store :
  Permutation ways ways' -> ok store = true ->
  (follow store ways <> None <-> follow store ways' <> None).
Proof.
  intros P O. rewrite (follow_stands ways store O), (follow_stands ways' store O).
  rewrite (ok_same (concat ways ++ store) (concat ways' ++ store)); [tauto | |];
    apply before_store, concat_incl; intros l Il; eapply Permutation_in; [| eauto | apply Permutation_sym |]; eauto.
Qed.

End Trying.

(* ---------------------------------------------------- the counterexample *)

(* Facts 1 and 2 cannot stand together: as written, two mentions are at
   one level (1); another comparison needs them apart (2). *)
Definition apart (l : list nat) : bool := negb (existsb (Nat.eqb 1) l && existsb (Nat.eqb 2) l).

Lemma apart_antitone l m : incl l m -> apart m = true -> apart l = true.
Proof.
  unfold apart. intros I. rewrite !negb_true_iff, !andb_false_iff.
  intros [N|N]; [left | right]; destruct (existsb _ l) eqn:E; auto; apply existsb_exists in E;
    destruct E as [x [Ix Ex]]; rewrite <- N; symmetry; apply existsb_exists; eauto.
Qed.

(* As written, the first comparison tells 1; opened, nothing. The second
   has one way, which tells 2. *)
Definition as_written := Comparison nat [1] (Some []).
Definition needs_apart := Comparison nat [2] None.

Theorem greedy_depends_on_order :
  greedy nat apart [] [as_written; needs_apart] = None /\
  greedy nat apart [] [needs_apart; as_written] = Some [2].
Proof. split; reflexivity. Qed.
