(* Handing back a piece, part by part, and checking where each part
   stands.

   A rule that answers part by part hands back its piece with, at each
   part, what asking it gave. Its type is the kind's own struct over
   `Asked`, made by the kind's one `map`, so no part is left out: each is
   asked or said unasked (Parts.v, `every_part_is_handed`). What the type
   does not say is that the ask at a part was made for that part: two
   parts of one type can be handed back in each other's place. The
   engine checks it when the rule returns (`Pieced::stands`), by
   comparing the term each ask was about with the term of the part.

   Here an ask records the term it was about (`subject`) and the part it
   was made for (`slot`); the rider reads, at each part, the ask handed
   back there.

   - `by_term_suffices_for_distinct_parts`: where the parts of a piece
     are distinct terms, the check by term places every ask at the part
     it was made for.
   - `by_term_misplaces_repeated_parts`: where two parts are one term,
     some piece handed back passes the check by term with an ask at a
     part it was not made for. A rider then reads, at one part, what
     typing asked of another: in `Call { function: f, argument: f }`,
     the question asked of the argument (against the parameter) at the
     function.
   - `by_slot_is_exact`: checked by the part each ask was made for, every
     ask stands at its part, whatever the terms.
   So the check by term is the check by part exactly where the parts are
   distinct, and the part an ask was made for is the least the engine
   must record for "the rider reads each part as typing asked it" to
   hold of every piece. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

Section Handing.
Variable question : Type.

Record ask := Asked { subject : nat; asked : question; slot : nat }.

(* What `stands` checks today: each ask is about the term of its part. *)
Definition by_term (parts : list nat) (handed : list ask) := map subject handed = parts.

(* The asks are honest: each was made for a part of the piece, and is
   about that part's term. *)
Definition made_for (parts : list nat) (handed : list ask) :=
  forall a, In a handed -> nth_error parts (slot a) = Some (subject a).

(* What a rider needs: the ask it reads at a part was made for that
   part. *)
Definition placed (handed : list ask) := forall i a, nth_error handed i = Some a -> slot a = i.

Lemma nth_map_subject parts handed i a :
  by_term parts handed -> nth_error handed i = Some a -> nth_error parts i = Some (subject a).
Proof. intros B N. rewrite <- B, nth_error_map, N. reflexivity. Qed.

Theorem by_term_suffices_for_distinct_parts parts handed :
  NoDup parts -> by_term parts handed -> made_for parts handed -> placed handed.
Proof.
  intros D B M i a N.
  assert (Ii : nth_error parts i = Some (subject a)) by (eapply nth_map_subject; eauto).
  assert (Is : nth_error parts (slot a) = Some (subject a)) by (apply M; eapply nth_error_In; eauto).
  eapply (proj1 (NoDup_nth_error parts)); eauto.
  - apply nth_error_Some. congruence.
  - congruence.
Qed.

(* Each part's ask, made for the part `place k`. *)
Fixpoint asks_from (k : nat) (place : nat -> nat) (q : nat -> question) (parts : list nat) : list ask :=
  match parts with
  | [] => []
  | p :: rest => Asked p (q (place k)) (place k) :: asks_from (S k) place q rest
  end.

Lemma asks_from_subjects k place q parts : map subject (asks_from k place q parts) = parts.
Proof. revert k. induction parts; simpl; intros; f_equal; auto. Qed.

Lemma asks_from_nth k place q parts i :
  nth_error (asks_from k place q parts) i =
  option_map (fun p => Asked p (q (place (k + i))) (place (k + i))) (nth_error parts i).
Proof.
  revert k i. induction parts as [|p rest IH]; intros k [|i]; simpl; auto.
  - rewrite Nat.add_0_r. auto.
  - rewrite IH, <- plus_n_Sm. reflexivity.
Qed.

Lemma asks_from_in k place q parts a :
  In a (asks_from k place q parts) -> exists i, nth_error parts i = Some (subject a) /\ slot a = place (k + i).
Proof.
  intros I. apply In_nth_error in I. destruct I as [i N]. rewrite asks_from_nth in N.
  destruct (nth_error parts i) eqn:E; simpl in N; inversion N; subst. exists i. simpl. auto.
Qed.

Definition exchange (i j k : nat) := if Nat.eqb k i then j else if Nat.eqb k j then i else k.

Theorem by_term_misplaces_repeated_parts parts i j t (q : nat -> question) :
  i <> j -> nth_error parts i = Some t -> nth_error parts j = Some t ->
  exists handed, by_term parts handed /\ made_for parts handed /\
    exists a, nth_error handed i = Some a /\ slot a = j /\ asked a = q j.
Proof.
  intros D Ei Ej. exists (asks_from 0 (exchange i j) q parts). split; [| split].
  - apply asks_from_subjects.
  - intros a I. destruct (asks_from_in _ _ _ _ _ I) as [k [Ek Sk]]. rewrite Sk. simpl. unfold exchange.
    destruct (Nat.eqb k i) eqn:ki; [apply Nat.eqb_eq in ki; subst; congruence |].
    destruct (Nat.eqb k j) eqn:kj; [apply Nat.eqb_eq in kj; subst; congruence | auto].
  - rewrite asks_from_nth, Ei. simpl. eexists. split; [reflexivity |].
    unfold exchange. rewrite Nat.eqb_refl. simpl. auto.
Qed.

(* What the engine would check with the part recorded: each ask at its
   part, about its part's term. *)
Definition by_slot (parts : list nat) (handed : list ask) := by_term parts handed /\ placed handed.

Theorem by_slot_is_exact parts handed i a :
  by_slot parts handed -> nth_error handed i = Some a ->
  slot a = i /\ nth_error parts i = Some (subject a).
Proof. intros [B P] N. split; [eapply P; eauto | eapply nth_map_subject; eauto]. Qed.

End Handing.
