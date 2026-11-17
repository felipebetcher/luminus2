(* A miniature of the engine's store, to show the method: the store as an
   abstract data type whose only doors are [ask] and [tell]. Three things are
   proved: what was told stays told; nothing a rule can do tells apart two
   stores that [ask] cannot tell apart (so [ask] is every reading there is);
   and every store that can be described is reached by [tell] alone (so
   [tell] is every writing there is). *)
From Stdlib Require Import List Arith.
Import ListNotations.

Definition store := list (nat * nat).   (* a question and its answer *)

Fixpoint ask (s : store) (q : nat) : option nat :=
  match s with
  | [] => None
  | (q', a) :: rest => if Nat.eqb q q' then Some a else ask rest q
  end.

(* Telling an answer: kept where nothing was told, the same store where the
   same was told, refused where another was. *)
Definition tell (s : store) (q a : nat) : option store :=
  match ask s q with
  | None => Some ((q, a) :: s)
  | Some a' => if Nat.eqb a a' then Some s else None
  end.

(* 1. What was told stays told: no later telling changes an answer. *)
Lemma told_stays s q a s' q0 a0 :
  tell s q a = Some s' -> ask s q0 = Some a0 -> ask s' q0 = Some a0.
Proof.
  unfold tell. destruct (ask s q) eqn:asked.
  - destruct (Nat.eqb a n); intros H; inversion H; subst; auto.
  - intros H; inversion H; subst. simpl. intros known.
    destruct (Nat.eqb q0 q) eqn:same; auto.
    apply Nat.eqb_eq in same; subst. congruence.
Qed.

Lemma told_is_asked s q a s' : tell s q a = Some s' -> ask s' q = Some a.
Proof.
  unfold tell. destruct (ask s q) eqn:asked.
  - destruct (Nat.eqb a n) eqn:same; intros H; inversion H; subst.
    apply Nat.eqb_eq in same; subst; auto.
  - intros H; inversion H; subst. simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.

(* Two stores that give every question the same answer. *)
Definition alike (s t : store) := forall q, ask s q = ask t q.

(* 2. [ask] is every reading there is: stores it cannot tell apart are told
   the same way, refused the same way, and stay alike. So no sequence of
   asks and tells sees a difference [ask] does not show. *)
Lemma ask_sees_all s t q a :
  alike s t ->
  match tell s q a, tell t q a with
  | Some s', Some t' => alike s' t'
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros same. unfold tell. rewrite <- (same q).
  destruct (ask s q) eqn:asked.
  - destruct (Nat.eqb a n); auto.
  - intros q0. simpl. destruct (Nat.eqb q0 q); auto.
Qed.

(* A description of a store: each question once. *)
Fixpoint tell_all (described : store) : option store :=
  match described with
  | [] => Some []
  | (q, a) :: rest =>
      match tell_all rest with Some s => tell s q a | None => None end
  end.

Lemma never_told s q : ~ In q (map fst s) -> ask s q = None.
Proof.
  induction s as [| [q' a] rest IH]; simpl; auto.
  intros absent. destruct (Nat.eqb q q') eqn:same.
  - apply Nat.eqb_eq in same. subst. exfalso. apply absent. left. reflexivity.
  - apply IH. intros there. apply absent. right. exact there.
Qed.

(* 3. [tell] is every writing there is: any store with each question once is
   reached from the empty one by telling. *)
Lemma tell_reaches_all described :
  NoDup (map fst described) -> tell_all described = Some described.
Proof.
  induction described as [| [q a] rest IH]; simpl; auto.
  intros once. inversion once as [| ? ? absent rest_once]; subst.
  rewrite (IH rest_once). unfold tell. rewrite (never_told rest q absent).
  reflexivity.
Qed.

Print Assumptions tell_reaches_all.
Print Assumptions ask_sees_all.
