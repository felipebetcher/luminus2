(* Which checks are monotone by construction, and which only by
   assumption.

   A check, as the store sees it, is a tree of readings ending in what it
   tells; it may also wait. Three readings of a fact:
   - `Need f`: its answer, or wait until it is told. Absence is not seen:
     the check stops and is run again when the fact is told.
   - `See f`: its answer or that it is absent, and go on either way.
   - `AtLeast f v`: go on once the fact says at least v; wait until then.
   - `Now f`: the answer a fact that improves has now.

   - `need_is_monotone`: a check that reads facts told once only by
     `Need` is monotone: on a store with more facts, it tells what it
     told, or (where it waited) it now tells something. No assumption on
     the rule: monotone by construction.
   - `seeing_absence_breaks_it`: with `See`, a check tells something
     because a fact is absent, and does not once it is told.
   - `at_least_is_monotone`: on facts that improve, a check that reads
     only by `AtLeast` (and `Need` of facts told once) is monotone by
     construction too.
   - `now_breaks_it`: reading what a fact that improves holds now ("the
     fields are exactly these") is not monotone. That reading is a read
     of what is not finished. A check that needs a fact's final answer
     reads it by `Need` of the fact once it is sealed, which is a fact
     told once.
   So every check is monotone by construction where a wait is seen by no
   rule (postponing is the engine's: telling a computed question, kept
   until what it waits on is told, `waiting_is_in_place`) and a fact that
   improves is read only as "at least" or, sealed, as told once. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

Inductive check :=
  | Need (f : nat) (next : nat -> check)
  | See (f : nat) (next : option nat -> check)
  | AtLeast (f v : nat) (next : check)
  | Now (f : nat) (next : nat -> check)
  | Tells (ws : list (nat * nat)).

(* ---------------------------------------------- facts told once *)

Definition extends (s s' : nat -> option nat) := forall f v, s f = Some v -> s' f = Some v.

(* What a check tells on a store of facts told once; None where it waits. *)
Fixpoint tells_once (s : nat -> option nat) (c : check) : option (list (nat * nat)) :=
  match c with
  | Need f next => match s f with Some v => tells_once s (next v) | None => None end
  | See f next => tells_once s (next (s f))
  | AtLeast _ _ next => tells_once s next
  | Now f next => tells_once s (next (match s f with Some v => v | None => 0 end))
  | Tells ws => Some ws
  end.

Inductive needs_only : check -> Prop :=
  | needs_need f next : (forall v, needs_only (next v)) -> needs_only (Need f next)
  | needs_tells ws : needs_only (Tells ws).

Theorem need_is_monotone s s' c ws :
  needs_only c -> extends s s' -> tells_once s c = Some ws -> tells_once s' c = Some ws.
Proof.
  intros N E. induction N as [f next _ IH | ws']; simpl; auto.
  destruct (s f) as [v|] eqn:e; [| discriminate]. rewrite (E f v e). apply IH.
Qed.

Theorem seeing_absence_breaks_it :
  let c := See 0 (fun o => match o with None => Tells [(1, 1)] | Some _ => Tells [] end) in
  extends (fun _ => None) (fun f => if Nat.eqb f 0 then Some 5 else None) /\
  tells_once (fun _ => None) c = Some [(1, 1)] /\
  tells_once (fun f => if Nat.eqb f 0 then Some 5 else None) c = Some [].
Proof. repeat split. intros f v e. discriminate. Qed.

(* ---------------------------------------------- facts that improve *)

(* A fact that improves holds a number, more meaning more; 0 is nothing
   told yet. *)
Definition grows (s s' : nat -> nat) := forall f, s f <= s' f.

Fixpoint tells_growing (s : nat -> nat) (c : check) : option (list (nat * nat)) :=
  match c with
  | Need f next => if Nat.eqb (s f) 0 then None else tells_growing s (next (s f))
  | See f next => tells_growing s (next (if Nat.eqb (s f) 0 then None else Some (s f)))
  | AtLeast f v next => if Nat.leb v (s f) then tells_growing s next else None
  | Now f next => tells_growing s (next (s f))
  | Tells ws => Some ws
  end.

Inductive at_least_only : check -> Prop :=
  | at_least f v next : at_least_only next -> at_least_only (AtLeast f v next)
  | at_least_tells ws : at_least_only (Tells ws).

Theorem at_least_is_monotone s s' c ws :
  at_least_only c -> grows s s' -> tells_growing s c = Some ws -> tells_growing s' c = Some ws.
Proof.
  intros N G. induction N as [f v next _ IH | ws']; simpl; auto.
  destruct (Nat.leb v (s f)) eqn:e; [| discriminate].
  apply Nat.leb_le in e. specialize (G f).
  assert (L : Nat.leb v (s' f) = true) by (apply Nat.leb_le; lia). rewrite L. apply IH.
Qed.

(* "Tell X where the fields are exactly 1": true at 1, false once 2 is
   told. *)
Theorem now_breaks_it :
  let c := Now 0 (fun v => if Nat.eqb v 1 then Tells [(1, 1)] else Tells []) in
  grows (fun _ => 1) (fun _ => 2) /\
  tells_growing (fun _ => 1) c = Some [(1, 1)] /\ tells_growing (fun _ => 2) c = Some [].
Proof. repeat split. intros f. lia. Qed.
