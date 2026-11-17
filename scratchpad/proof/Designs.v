(* Over every design: what any system that meets the criteria must keep.

   A system is any type of state, any start, and any way of running a
   program of rules it cannot look inside. Nothing is assumed of how it
   keeps what it keeps. It meets the criteria where every program, under
   every rule, gives what the criteria say: the answers of `run` in
   Model.v, whose guarantees (Guarantees.v) are the criteria's.

   - `state_is_forced`: two histories that leave a system meeting the
     criteria in one state leave the model in states alike to every
     reading. So every such system keeps at least what the model keeps,
     and by `readings_separate` the model keeps nothing more. This is the
     minimal realization of a behaviour (Myhill and Nerode): the least
     state is the behaviour's classes of histories, and the model's state,
     up to `alike`, is those classes.
   - `record_is_forced`: for a rule seen only through what it looks at,
     an answer may be given again on a state exactly where the state
     gives the same at every look the answer made. So any memory that
     reuses soundly and every time it soundly can keeps, for each answer,
     what it looked at and what it found, and nothing else decides.

   What these do not quantify over is the set of capabilities a rule is
   written against: a design that offers other capabilities is another
   language for rules. Against a fixed list of what must be writable,
   Exact.v proves each capability needed and none missing. *)
From Stdlib Require Import List Arith.
From Proof Require Import Model Coverage.
Import ListNotations.

(* ------------------------------------------------------------ the state *)

Record system := System {
  inner : Type;
  start : inner;
  runs : (nat -> prog) -> inner -> prog -> result -> inner -> Prop;
}.

Section State.
Variable join : nat -> nat -> option nat.
Variable S : system.

(* A state of the system and a state of the model reached by the same
   programs, with the same answers. *)
Inductive reached : inner S -> state -> Prop :=
  | reached_start : reached (start S) (State [] 0 [] [] [])
  | reached_step rule p r a s a1 s1 :
      reached a s -> runs S rule a p r a1 -> run join rule s p r s1 -> reached a1 s1.

(* It meets the criteria: wherever it is, it gives what the model gives
   where the model is. *)
Definition meets : Prop :=
  forall a s, reached a s -> forall rule p r,
  (exists a1, runs S rule a p r a1) <-> (exists s1, run join rule s p r s1).

Theorem state_is_forced :
  meets -> forall a s1 s2, reached a s1 -> reached a s2 -> alike s1 s2.
Proof.
  intros M a s1 s2 R1 R2. apply (readings_separate join).
  intros rule p r t1 H.
  destruct (proj2 (M a s1 R1 rule p r) (ex_intro _ t1 H)) as [a1 Ha].
  exact (proj1 (M a s2 R2 rule p r) (ex_intro _ a1 Ha)).
Qed.

End State.

(* The model is such a system. *)
Definition model (join : nat -> nat -> option nat) : system :=
  System state (State [] 0 [] [] []) (fun rule => run join rule).

(* ------------------------------------------------------------ the record *)

Section Record.
(* What a rule may look at, and what it finds. *)
Variable item value : Type.
Hypothesis value_eq : forall a b : value, {a = b} + {a <> b}.

(* A rule as the engine sees it: it looks at an item and goes on from what
   it found, or answers. *)
Inductive rule := Look (i : item) (next : value -> rule) | Give (answer : nat).

Fixpoint answer (r : rule) (s : item -> value) : nat :=
  match r with Look i next => answer (next (s i)) s | Give a => a end.

(* What the rule looked at, and what it found, in order. *)
Fixpoint looks (r : rule) (s : item -> value) : list (item * value) :=
  match r with Look i next => (i, s i) :: looks (next (s i)) s | Give _ => [] end.

(* The state gives the same at every look. *)
Definition agrees (seen : list (item * value)) (t : item -> value) : Prop :=
  forall i v, In (i, v) seen -> t i = v.

(* Where an answer may be given again: every rule that looks at the same
   and finds the same on the state where it was found answers the same on
   this one. The engine sees no more of a rule than this. *)
Definition reusable (r : rule) (s t : item -> value) : Prop :=
  forall r', looks r' s = looks r s -> answer r' t = answer r' s.

Lemma agrees_answer r s t : agrees (looks r s) t -> answer r t = answer r s.
Proof.
  induction r as [i next IH | a]; simpl; intros A; auto.
  rewrite (A i (s i) (or_introl eq_refl)). apply IH. intros j v H. apply A. right. auto.
Qed.

(* A rule that looks at what was seen, in order, and answers `a` where all
   is as seen and another answer where it is not. *)
Fixpoint guard (seen : list (item * value)) (a : nat) : rule :=
  match seen with
  | [] => Give a
  | (i, v) :: rest => Look i (fun x => if value_eq x v then guard rest a else Give (S a))
  end.

Lemma guard_looks seen a s : agrees seen s -> looks (guard seen a) s = seen /\ answer (guard seen a) s = a.
Proof.
  induction seen as [|[i v] rest IH]; simpl; intros A; auto.
  rewrite (A i v (or_introl eq_refl)). destruct (value_eq v v) as [_|n]; [| contradiction].
  assert (A' : agrees rest s) by (intros j w H; apply A; right; auto).
  destruct (IH A') as [e1 e2]. rewrite e1, e2. auto.
Qed.

Lemma guard_refuses seen a t : ~ agrees seen t -> answer (guard seen a) t <> a.
Proof.
  induction seen as [|[i v] rest IH]; simpl; intros N.
  - exfalso. apply N. intros j w [].
  - destruct (value_eq (t i) v) as [e|n].
    + apply IH. intros A. apply N. intros j w [H|H]; [inversion H; subst; auto | apply A; auto].
    + simpl. intros e. apply (Nat.neq_succ_diag_l a). auto.
Qed.

Lemma looks_agree r s : agrees (looks r s) s.
Proof.
  induction r as [i next IH | a]; simpl; intros j v H; [| contradiction].
  destruct H as [H|H]; [inversion H; auto | apply (IH (s i)); auto].
Qed.

Lemma agrees_dec seen t : {agrees seen t} + {~ agrees seen t}.
Proof.
  induction seen as [|[i v] rest IH].
  - left. intros j w [].
  - destruct (value_eq (t i) v) as [e|n]; [destruct IH as [A|N] |].
    + left. intros j w [H|H]; [inversion H; subst; auto | apply A; auto].
    + right. intros A. apply N. intros j w H. apply A. right. auto.
    + right. intros A. apply n. apply A. left. auto.
Defined.

(* An answer may be given again exactly where the state gives the same at
   every look it made. *)
Theorem record_is_forced r s t : reusable r s t <-> agrees (looks r s) t.
Proof.
  split.
  - intros R. destruct (agrees_dec (looks r s) t) as [A|N]; auto. exfalso.
    destruct (guard_looks (looks r s) (answer r s) s (looks_agree r s)) as [e1 e2].
    apply (guard_refuses (looks r s) (answer r s) t N).
    rewrite <- e2 at 2. apply R. auto.
  - intros A r' e. apply agrees_answer. rewrite e. auto.
Qed.

End Record.
