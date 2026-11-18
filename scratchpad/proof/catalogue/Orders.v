(* The five programs whose verdict followed an order, run over the
   design. In each, the step that made the verdict follow the order is
   refused, or cannot be written; the verdict is one.

   - `greedy_is_unwritable` (rules/Trying.v, `greedy_depends_on_order`):
     a comparison that tries one way, telling a fact, and on refusal
     takes another. Written as a question that propagates, its attempt is
     a frame inside the block's try, where the block's fact cannot be
     told: the first way is refused in every order, and the block is
     admitted alike whichever comparison is checked first. A comparison
     that must try is a search, of a later stage, run in the order of the
     text (TakingBack.v, 4.5).
   - `store_does_not_decide_an_attempt` (`attempt_answer_depends_on_store`
     and `persistence_fails`, formerly rules/Searching.v): an attempt
     that tells a fact made outside it answers by its refusal of that
     tell, from every store.
   - `waking_order_alike` (`waking_order_changes_the_verdict`): two
     checks kept on one fact; one tries telling a fact in an attempt, the
     other tells it. Woken in either order, the block is admitted with
     the same facts.
   - `one_teller` (`shared_reading_changes_the_verdict`): a fact two
     blocks tell, read early by one of them. Another block's tell of a
     block's fact is refused: a fact has one teller, and another block
     sees it only once that teller's try is kept, final.
   - `undone_follows_the_order` (AttemptUndone.v), over the variant that
     took an attempt back; over the design, 6.4 (Waking.v,
     `attempt_settles_its_own`) blames one check in either order. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
From Catalogue Require Import Library.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs rule s p o t := block_runs laws plain no_cells rule p s o t.
Definition no_rule (_ : nat) := refuse.

(* ------------------------------------------------------------- greedy *)

(* The level fact L. Comparison 1 tries L := 1, and goes the other way,
   telling nothing, where that is refused; comparison 2 tells L := 2. *)
Definition level := 0.
Definition comparisons (q : nat) : prog :=
  match q with
  | 1 => Attempt (tell level 1 (give 0)) (fun _ => give 0)
  | 2 => tell level 2 (give 0)
  | _ => refuse
  end.

Theorem greedy_is_unwritable :
  Runs comparisons empty (Check 1 [] 0 (Check 2 [] 0 (give 0))) (Gives (Ok 0)) (with_facts [(named level, 2)]) /\
  Runs comparisons empty (Check 2 [] 0 (Check 1 [] 0 (give 0))) (Gives (Ok 0)) (with_facts [(named level, 2)]).
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------ a store *)

Definition try_one : prog :=
  Attempt (tell 0 1 (give 1)) (fun r => match r with Ok v => give v | Refused _ => give 2 end).

Theorem store_does_not_decide_an_attempt :
  Runs no_rule empty try_one (Gives (Ok 2)) empty /\
  Runs no_rule (with_facts [(named 0, 2)]) try_one (Gives (Ok 2)) (with_facts [(named 0, 2)]).
Proof. conj_split; runs. Qed.

(* ---------------------------------------------------- the order of waking *)

(* Both checks wait on fact 5; question 1 tries telling 1 to fact 1,
   question 2 tells it 2. Kept in either order, they are woken in the
   other. *)
Definition two_tellers (q : nat) : prog :=
  match q with
  | 1 => final_of 5 (fun _ => Attempt (tell 1 1 (give 0)) (fun _ => give 0))
  | 2 => final_of 5 (fun _ => tell 1 2 (give 0))
  | _ => refuse
  end.

Theorem waking_order_alike :
  Runs two_tellers empty (Check 1 [] 0 (Check 2 [] 0 (tell 5 0 (give 0)))) (Gives (Ok 0))
    (with_facts [(named 1, 2); (named 5, 0)]) /\
  Runs two_tellers empty (Check 2 [] 0 (Check 1 [] 0 (tell 5 0 (give 0)))) (Gives (Ok 0))
    (with_facts [(named 1, 2); (named 5, 0)]).
Proof. conj_split; runs. Qed.

(* ---------------------------------------------------------- one teller *)

(* The block of question 1 tells fact 0 of the block of question 0. *)
Definition other_block (q : nat) : prog :=
  if Nat.eqb q 1 then Attempt (tell 0 1 (give 0)) Ret else refuse.

Theorem one_teller :
  runs_in laws plain no_cells (in_block (tell 0 1 (give 0)) other_block) empty (Ask (Ruled 1 []) Ret)
    (Gives (Refused conflicted)) empty /\
  runs_in laws plain no_cells (in_block (tell 0 1 (give 0)) other_block) empty (Check block [] 0 (Ask (Ruled 1 []) Ret))
    (Gives (Refused conflicted)) (with_facts [(named 0, 1)]).
Proof. conj_split; runs. Qed.
