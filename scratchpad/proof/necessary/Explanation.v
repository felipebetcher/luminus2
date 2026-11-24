(* Layer 4, the explanation: the statements NECESSARY.md adds to those of
   EngineStatements.v. Each is a proposition, none proved. The search
   (search/holes.sh) runs each named program explaining beside running and
   checks all three.

   - `explains_every_refusal` and `explains_only_refusals`: a refused run
     explains with a root, and one that answers with none. The second
     holds where a block that opens its try answers what the try comes
     to (`blocks_give_their_try`): a block that catches its try's refusal
     answers in the run, while the explanation keeps the try's conflict
     as the block's error.
   - `sources_commute`: two steps of tasks, explaining, taken in either
     order, keep alike what each fact, equality and task comes from. *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements.
Import ListNotations.

Section Explanation.
Variable L : language.

Definition explains_every_refusal : Prop :=
  forall bs given s e, laws L ->
    runs L (start L Running bs given) s -> at_end L s -> faulted s = None ->
    runs L (start L Explaining bs given) e -> at_end L e -> faulted e = None ->
    (exists b, verdict_of s b = Some (Refused taken_back)) -> roots L e <> [].

(* A block whose question opens its try as its first step answers what
   the try comes to. *)
Definition blocks_give_their_try : Prop :=
  forall b body k, rule L (block_question L b) = Attempt body k -> forall r, k r = Ret r.

Definition explains_only_refusals : Prop :=
  forall bs given s e, laws L -> blocks_give_their_try ->
    runs L (start L Running bs given) s -> at_end L s -> faulted s = None ->
    runs L (start L Explaining bs given) e -> at_end L e -> faulted e = None ->
    (forall b, In b bs -> exists v, verdict_of s b = Some (Ok v)) -> roots L e = [].

Definition sources_commute : Prop :=
  forall s i j t u s1 s2 i' j' s12 s21, laws L -> reached L s -> mode_of s = Explaining -> fault_free L s -> i <> j ->
    nth_error (tasks s) i = Some t -> nth_error (tasks s) j = Some u ->
    step_task L s i t = Some s1 -> step_task L s j u = Some s2 ->
    nth_error (tasks (step_ends L s1)) j' = Some u -> step_task L (step_ends L s1) j' u = Some s12 ->
    nth_error (tasks (step_ends L s2)) i' = Some t -> step_task L (step_ends L s2) i' t = Some s21 ->
    alike L (step_ends L s12) (step_ends L s21).

End Explanation.
