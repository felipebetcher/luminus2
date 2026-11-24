(* What breaks where a part of the engine is taken out, each over a small
   model of its own. A small model states what any system must do, so it
   holds of Engine.v too; README.md's table names the part each serves.
   Stated, not proved. *)
From Stdlib Require Import List Arith Bool PeanoNat Permutation.
Import ListNotations.

(* ------------------------------------------------------------ the value told first *)

(* A read that answers with the value told first, of a class, of a hole's
   heads, or of the conflicts met, is no function of what was told: two
   orders of the same tells read two answers. This is what goes with
   `Leads`, with a second head in a class (`TwoHeads`), and with an error
   taken as the first conflict a run meets. *)
Definition order_free {A B} (r : list A -> B) : Prop := forall l l', Permutation l l' -> r l = r l'.
Definition told_first_follows_the_order : Prop :=
  forall (A : Type) (a b : A), a <> b -> ~ order_free (@hd_error A).

(* The least by an order the data fixes is a function of what was told.
   This is the order of choices (stage, place, structure), the value a
   class with no head settles at, and the error among the roots. *)
Definition least_of {A} (lt : A -> A -> bool) (l : list A) : option A :=
  fold_left (fun acc x => match acc with Some y => if lt x y then Some x else acc | None => Some x end) l None.
Definition strict_total {A} (lt : A -> A -> bool) : Prop :=
  (forall a, lt a a = false) /\
  (forall a b c, lt a b = true -> lt b c = true -> lt a c = true) /\
  (forall a b, a <> b -> lt a b = true \/ lt b a = true).
Definition least_is_order_free : Prop :=
  forall (A : Type) (lt : A -> A -> bool), strict_total lt -> order_free (least_of lt).

(* An order by number of creation is not: numbers follow the schedule. *)
Definition numbered {A} (schedule : list A) : list (nat * A) := combine (seq 0 (length schedule)) schedule.
Definition first_made {A} (schedule : list A) : option A :=
  option_map snd (least_of (fun x y => Nat.ltb (fst x) (fst y)) (numbered schedule)).
Definition creation_follows_the_schedule : Prop :=
  forall (A : Type) (a b : A), a <> b -> ~ order_free (@first_made A).

(* ------------------------------------------------------------ a reading that waits *)

(* The unifier's reading: peek a hole's head and go on, or answer. *)
Section Reading.
Definition store := nat -> option nat.
Definition grows (st st' : store) : Prop := forall h v, st h = Some v -> st' h = Some v.

(* The design's body: past a hole found open it may peek more, but can
   only give `Blocked` with the holes it found open. *)
Inductive body := Answers (r : nat) | Peeks (h : nat) (on_head : nat -> body) (on_open : still)
with still := Blocked | StillPeeks (h : nat) (on_head : nat -> still) (on_open : still).

(* As a program of threshold reads: a peek that finds a hole open waits
   there, in place. *)
Inductive reading := Answer (r : nat) | Peek (h : nat) (next : nat -> reading).

Fixpoint as_reading (b : body) : reading :=
  match b with Answers r => Answer r | Peeks h on_head _ => Peek h (fun v => as_reading (on_head v)) end.

Fixpoint blocked_on (st : store) (b : still) : list nat :=
  match b with
  | Blocked => []
  | StillPeeks h on_head on_open => match st h with Some v => blocked_on st (on_head v) | None => h :: blocked_on st on_open end
  end.
Fixpoint run_body (st : store) (b : body) : nat + list nat :=
  match b with
  | Answers r => inl r
  | Peeks h on_head on_open => match st h with Some v => run_body st (on_head v) | None => inr (h :: blocked_on st on_open) end
  end.
Fixpoint run_reading (st : store) (r : reading) : nat + nat :=
  match r with
  | Answer a => inl a
  | Peek h next => match st h with Some v => run_reading st (next v) | None => inr h end
  end.

(* No answer comes while the first hole found open stays open: waking on
   any other is waking for nothing. *)
Definition no_answer_while_the_first_is_open : Prop :=
  forall st st' b h hs, grows st st' -> run_body st b = inr (h :: hs) -> st' h = None ->
    exists hs', run_body st' b = inr (h :: hs').

(* So a read that waits in place on the first open hole answers what the
   body answers, at every store, and is blocked where it is, on the first
   hole it found open: `any_filled` and the re-run of `stable` add
   nothing a threshold read lacks. *)
Definition waiting_on_the_first_is_enough : Prop :=
  forall st b,
    match run_body st b with
    | inl a => run_reading st (as_reading b) = inl a
    | inr (h :: _) => run_reading st (as_reading b) = inr h
    | inr [] => False
    end.
End Reading.

(* ------------------------------------------------------------ choices at a barrier *)

(* Two defaults of one hole, each taken where the hole is open: the
   smallest pair of decisions that each read the other's absence. *)
Section Choices.
Inductive ending := Told (v : nat) | Conflicts.
Definition default (v : nat) (hole : option nat) : option nat := match hole with Some w => Some w | None => Some v end.
(* Both read the hole open at one barrier, and both tell it. *)
Definition at_once (v w : nat) : ending := if Nat.eqb v w then Told v else Conflicts.
(* One decision, propagation, then the next, which reads what the first
   caused. *)
Definition one_after_another (v w : nat) : ending :=
  match default w (default v None) with Some u => Told u | None => Conflicts end.

(* Take two at once, and a program with a good answer in every order of
   one at a time is refused. *)
Definition two_at_once_conflict : Prop :=
  forall v w, v <> w -> at_once v w = Conflicts /\ one_after_another v w = Told v /\ one_after_another w v = Told w.

(* Of two choices at one stage and place, which goes first changes the
   result: ties need an order, and `least_is_order_free` says which. *)
Definition ties_need_an_order : Prop :=
  forall v w, v <> w -> one_after_another v w <> one_after_another w v.

(* A set that a later choice adds to, frozen before the choice runs,
   moves after it: freezing comes after every choice. *)
Definition frozen_before (later : list nat) (told : list nat) : list nat * list nat := (told, later ++ told).
Definition freeze_before_a_choice_moves_it : Prop :=
  forall x told, ~ In x told -> fst (frozen_before [x] told) <> snd (frozen_before [x] told).

(* Candidates tried in order, each in a trial: where a candidate's own
   later choices find no answer, only a trial kept once they are taken
   lets the next candidate be tried. *)
Definition first_that_works (works : nat -> bool) (candidates : list nat) : bool := existsb works candidates.
Definition first_kept_at_once (works : nat -> bool) (candidates : list nat) : bool :=
  match candidates with c :: _ => works c | [] => false end.
Definition holds_to_end_is_needed : Prop :=
  exists works candidates, first_that_works works candidates = true /\ first_kept_at_once works candidates = false.
End Choices.

(* ------------------------------------------------------------ the imitation *)

(* Values as terms of heads over parts, and the equalities a set of
   equations gives where a head over parts is one with another exactly
   where their parts are. *)
Section Closure.
Variable term head : Type.
Variable node : head -> list term -> term.

Inductive same (E : list (term * term)) : term -> term -> Prop :=
  | same_told a b : In (a, b) E -> same E a b
  | same_itself a : same E a a
  | same_back a b : same E a b -> same E b a
  | same_through a b c : same E a b -> same E b c -> same E a c
  | same_parts h xs ys : length xs = length ys ->
      (forall i x y, nth_error xs i = Some x -> nth_error ys i = Some y -> same E x y) -> same E (node h xs) (node h ys)
  | same_apart h xs ys i x y : same E (node h xs) (node h ys) -> nth_error xs i = Some x -> nth_error ys i = Some y -> same E x y.

(* Each value of a class equated with the imitation alone gives every
   equality that equating every pair gives. *)
Definition through_the_imitation_closes_like_pairs : Prop :=
  forall i vs a b, same (map (fun v => (i, v)) vs) a b <-> same (list_prod (i :: vs) (i :: vs)) a b.

End Closure.

(* The fewest equations a class takes: n values joined into one class,
   with nothing taken apart, need n - 1. With the imitation, a class of n
   values told takes n; every pair takes n (n - 1) / 2. *)
Section Fewest.
Variable term : Type.
Inductive joined (E : list (term * term)) : term -> term -> Prop :=
  | joined_told a b : In (a, b) E -> joined E a b
  | joined_itself a : joined E a a
  | joined_back a b : joined E a b -> joined E b a
  | joined_through a b c : joined E a b -> joined E b c -> joined E a c.
Definition one_equation_per_value_is_least : Prop :=
  forall E vs, NoDup vs -> (forall a b, In a vs -> In b vs -> joined E a b) -> pred (length vs) <= length E.
End Fewest.
