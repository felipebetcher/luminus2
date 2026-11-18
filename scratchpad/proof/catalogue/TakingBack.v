(* Group 4 of the catalogue: taking back.

   An attempt whose body is refused gives back the state before it, but
   for the cells it made, the checks kept included (`undo_restores`,
   DCore.v). What leaves is the refusal and what it carries.

   - 4.1 `attempt_over_everything`: inside an attempt a fact is told, an
     unknown solved, a comparison kept on it woken and passed, a use
     logged and a cell made; the attempt is refused. Afterwards the store
     is as before but for the count of cells, and the comparison is kept
     again.
   - 4.2 `what_a_failure_leaves`: an attempt that waits on ?k does not
     fail: the wait passes through it, and the question around it waits
     on ?k; a diagnostic reported inside an attempt leaves it in its
     answer. A bound passes through every attempt (DBounds.v).
   - `told_in_the_try_only`: a block's fact told in its work stands;
     told from an attempt inside the work, it is refused, and the
     attempt sees the conflict.
   - `refusal_settles_over_its_holes`: a rule that makes a hole, keeps a
     check on it and refuses gives its refusal, as a question and as a
     frame: the block's settled verdict is that refusal.
   - Searches are questions of stage 1, run when the block's propagation
     is done; their attempts are trials, which tell the block's holes
     and facts, and are taken back when refused.
   - 4.3 `probe`: each constructor is tried for the hole ?u and taken
     back, the head it gives carried out on the refusal; ?u is solved to
     the one that gives head h, and nothing of the trials remains.
   - 4.4 `trial`: a trial that filled the cell of a definition's opening
     is refused; the cell is taken back, and asked again the same answer
     is found.
   - 4.5 `backtracking`: two holes, two hypotheses each, and a
     comparison that holds only where both take the second. One search,
     trial inside trial, gives up its first choice for the first hole and
     takes the next, whether the comparison is kept before it or after.
     Split into two searches, the first one's choice stands once its own
     trial does, and the second finds none: the block is refused, in
     either order of the searches.
   - 4.6 `tentative_fact`: what is known of b - a is one fact, an
     interval, joined by intersection: a+1<=b is kept; b+1<=a empties it,
     the tell conflicts, the trial is taken back, and the search goes
     the other way. The way it takes rests on what is told so far, not
     on what is final: this is a search, whose way is its answer, which a
     kernel follows and checks.
   - `hole_tried_in_either_order`: a hole tried by a search, a comparison
     telling it a value: whether the comparison is written before the
     search or after, it has run when the search chooses, the
     alternative it conflicts with is taken back, and the block is
     admitted with the same value.
   - 14.2 `oracle_try`: a mutant walked in a trial and given back, its
     verdict carried out on the refusal. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
From Catalogue Require Import Library Improving.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs rule s p o t := block_runs laws plain no_cells rule p s o t.
Definition no_rule (_ : nat) := refuse.

(* ------------------------------------------------------------- 4.1 *)

Definition fact_a := 0.
Definition unknown_u := 1.
Definition used_x := 2.
Definition comparison := 1.
Definition nat_type := 7.

(* The comparison Equal(?u, Nat) on the block's ?u; and, for a hole h the
   attempt makes, the same comparison on h (question 10 + h). *)
Definition comparing (q : nat) : prog :=
  if Nat.leb 10 q then final_cell (q - 10) (fun v => if Nat.eqb v nat_type then give 0 else refuse)
  else if Nat.eqb q comparison then final_of unknown_u (fun v => if Nat.eqb v nat_type then give 0 else refuse)
  else refuse.

(* A comparison on ?u is kept; an attempt makes a hole, keeps a comparison
   on it, fills it (which wakes the comparison, and it passes), makes a
   cell, and fails; then the block tells ?u. *)
Definition everything_then_fail : prog :=
  Check comparison [] 0 (
    Attempt (ask (NewCell Hole) (fun h => Check (10 + h) [] 0 (tell_cell h nat_type (ask (NewCell Hole) (fun _ => refuse)))))
      (fun _ => tell unknown_u nat_type (give 0))).

Theorem attempt_over_everything :
  Runs comparing empty everything_then_fail (Gives (Ok 0)) (State [(named unknown_u, nat_type)] [0] [] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 4.2 *)

Definition unknown_k := 10.
Definition diagnostic := 11.
Definition reads_in_attempt := 2.

Definition leaving (q : nat) : prog :=
  if Nat.eqb q reads_in_attempt then
    Attempt (final_of unknown_k (fun _ => give 1)) (fun r => match r with Ok v => give v | Refused _ => give 0 end)
  else refuse.

(* A diagnostic reported inside an attempt leaves it in the attempt's
   answer, and the block tells it. *)
Definition reported : prog :=
  Attempt (give 9) (on_ok (fun v => tell diagnostic 1 (give v))).

Theorem what_a_failure_leaves :
  Runs leaving empty (Ask (Ruled reads_in_attempt []) Ret) (Stops (Waits (named unknown_k))) empty /\
  Runs leaving (State [(named unknown_k, 0)] [0] [] [] [] [] []) (Ask (Ruled reads_in_attempt []) Ret) (Gives (Ok 1))
    (State [(named unknown_k, 0)] [0] [] [] [] [] []) /\
  Runs leaving empty reported (Gives (Ok 9)) (State [(named diagnostic, 1)] [0] [] [] [] [] []).
Proof. conj_split; runs. Qed.

(* A block's facts are told in its try and in no frame inside it: the
   same tell stands in the work and is refused from an attempt in it. *)
Theorem told_in_the_try_only :
  Runs no_rule empty (tell 1 5 (give 0)) (Gives (Ok 0)) (State [(named 1, 5)] [0] [] [] [] [] []) /\
  Runs no_rule empty (Attempt (tell 1 5 (give 0)) Ret) (Gives (Refused conflicted)) empty.
Proof. conj_split; runs. Qed.

(* A rule makes a hole, keeps a check on it, and refuses. The check is
   thrown away with the hole: nothing that goes on holds the hole, so
   nothing could fill it. As a question asked by the block's work, and
   as the block's work itself, the block's settled verdict is the
   refusal. Under the rule where it waited on the hole, the block is
   undecided (Forever.v). *)
Definition on_hole (q : nat) : prog :=
  if Nat.leb 10 q then final_cell (q - 10) (fun _ => give 0)
  else if Nat.eqb q 1 then ask (NewCell Hole) (fun h => Check (10 + h) [] 0 refuse)
  else refuse.
Definition hole_in_a_question : prog := ask (Ruled 1 []) give.
Definition hole_in_the_frame : prog := ask (NewCell Hole) (fun h => Check (10 + h) [] 0 refuse).

Definition Settled rule work v :=
  settled_verdict (improve_by laws) (final_by laws) no_cells (in_block work rule) plain empty block v.
Ltac settles := split; [reflexivity | do 2 eexists; split; [run_now | vm_compute; reflexivity]].

Theorem refusal_settles_over_its_holes :
  Settled on_hole hole_in_a_question (Answered (Refused 0)) /\
  Settled on_hole hole_in_the_frame (Answered (Refused 0)).
Proof. split; settles. Qed.

(* ------------------------------------------------------------ searches *)

(* A search is a question of stage 1: the block keeps it as a check, and
   runs it when its propagation is done; its attempts are trials, which
   tell the block's holes and facts and are taken back when refused.
   Each search names the holes it is about in its question, as its
   subject would: `u` for one hole, `pair a b` for two. *)
Definition h1 := 3.
Definition h2 := 4.

Definition head_after (u : nat) := 50 + u.
Definition probe_of (u : nat) := 100 + u.
Definition choose (u : nat) := 200 + u.
Definition equal_to_h2 (u : nat) := 300 + u.
Definition both_h2 (a b : nat) := 1000 + pair a b.
Definition answer_all (a b : nat) := 2000 + pair a b.

(* The head ?u has once solved: constructor 1 gives h, 2 and 3 others. *)
Definition head_h := 1.
Definition trial_of (u c : nat) : prog :=
  tell_cell u c (ask (Ruled (head_after u) []) (fun h => Ret (Refused (S h)))).

Fixpoint probing (u : nat) (cs found : list nat) : prog :=
  match cs with
  | [] => match found with [c] => tell_cell u c (give 0) | _ => refuse end
  | c :: rest =>
      Attempt (trial_of u c) (fun r => match r with
        | Refused (S h) => probing u rest (if Nat.eqb h head_h then c :: found else found)
        | _ => probing u rest found
        end)
  end.

Definition each_hypothesis (u : nat) (k : prog) : prog := first_of [h1; h2] (fun c => tell_cell u c k).

Definition searching (q : nat) : prog :=
  if Nat.leb 2000 q then
    let p := q - 2000 in each_hypothesis (first_of_pair p) (each_hypothesis (second_of_pair p) (give 0))
  else if Nat.leb 1000 q then
    let p := q - 1000 in
    final_cell (first_of_pair p) (fun x => final_cell (second_of_pair p) (fun y =>
      if andb (Nat.eqb x h2) (Nat.eqb y h2) then give 0 else refuse))
  else if Nat.leb 300 q then tell_cell (q - 300) h2 (give 0)
  else if Nat.leb 200 q then each_hypothesis (q - 200) (give 0)
  else if Nat.leb 100 q then probing (q - 100) [1; 2; 3] []
  else if Nat.leb 50 q then final_cell (q - 50) give
  else refuse.

Definition search_stage (q : nat) : nat :=
  if Nat.leb 2000 q then 1 else if Nat.leb 1000 q then 0 else if Nat.leb 300 q then 0
  else if Nat.leb 100 q then 1 else 0.

Definition Searches s p o t := block_runs laws (staged_by search_stage) no_cells searching p s o t.

(* The block's holes: the first it makes, and the second. *)
Definition first_hole := cell_name Hole [the_block] [1; 0].
Definition second_hole := cell_name Hole [the_block] [2; 0].
Definition with_holes (k : nat -> nat -> prog) : prog :=
  ask (NewCell Hole) (fun a => ask (NewCell Hole) (fun b => k a b)).
Definition keep_check q (k : prog) : prog := Check q [] 0 k.

(* ------------------------------------------------------------- 4.3 *)

Theorem probe :
  Searches empty (ask (NewCell Hole) (fun u => keep_check (probe_of u) (give 0)))
    (Gives (Ok 0)) (State [(made first_hole, 1)] [0] [] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 4.4 *)

Theorem trial :
  Improving.Runs Improving.comparing empty
    (Attempt (ask (Ruled (compare name_d (number 3)) []) (fun _ => refuse))
       (fun _ => Ask (Ruled (compare name_d (number 3)) []) Ret))
    (Gives (Ok 1)) (State [(named opened_d, rising 2); (named opened_d, rising 1)] [0] [] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 4.5 *)

(* Two holes ?a and ?b, two hypotheses each, and a comparison that holds
   only where both are h2. Searched as one item, trial inside trial, the
   first choice for ?a is given up when no choice for ?b stands under it,
   whether the comparison is kept before the search or after it. Split
   into two items, each one's choice stands once its own trial does, and
   the second item finds no choice: the block is refused, in either order
   of the items. *)
Definition one_item_after : prog :=
  with_holes (fun a b => keep_check (both_h2 a b) (keep_check (answer_all a b) (give 0))).
Definition one_item_before : prog :=
  with_holes (fun a b => keep_check (answer_all a b) (keep_check (both_h2 a b) (give 0))).
Definition two_items (a_first : bool) : prog :=
  with_holes (fun a b => keep_check (both_h2 a b)
    (if a_first then keep_check (choose a) (keep_check (choose b) (give 0))
     else keep_check (choose b) (keep_check (choose a) (give 0)))).

Theorem backtracking :
  let solved := State [(made second_hole, h2); (made first_hole, h2)] [0] [] [] [] [] [] in
  Searches empty one_item_after (Gives (Ok 0)) solved /\
  Searches empty one_item_before (Gives (Ok 0)) solved /\
  Searches empty (two_items true) (Gives (Refused conflicted)) empty /\
  Searches empty (two_items false) (Gives (Refused conflicted)) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 4.6 *)

(* b - a lies in [lo - 50, hi - 50], held as 100 * lo + hi; telling
   intersects, and an empty interval refuses. *)
Definition b_minus_a := 30.
Definition way := 32.
Definition interval (lo hi : nat) := 100 * lo + hi.
Definition join_interval (x y : nat) :=
  let lo := Nat.max (x / 100) (y / 100) in let hi := Nat.min (x mod 100) (y mod 100) in
  if Nat.leb lo hi then Some (interval lo hi) else None.
Definition improve_46 (f : nat) := if Nat.eqb f (named b_minus_a) then join_interval else join_once.

(* The search, question 1 of stage 1, tries a + 1 <= b, way 1; refused,
   it goes the other way, 2. *)
Definition tentative_item := 1.
Definition tentative (q : nat) : prog :=
  if Nat.eqb q tentative_item then
    Attempt (tell b_minus_a (interval 0 49) (tell way 1 (give 0)))
      (fun r => match r with Ok v => give v | Refused _ => tell way 2 (give 0) end)
  else refuse.
Definition tentative_stage (q : nat) := if Nat.eqb q tentative_item then 1 else 0.

Definition Tentative s known o t :=
  exists s1, run improve_46 (fun _ _ => true) no_cells (in_block (tell b_minus_a known (keep_check tentative_item (give 0))) tentative)
               (staged_by tentative_stage) s conducted o s1 /\ facts s1 = facts t /\ waiting s1 = waiting t.

Theorem tentative_fact :
  Tentative empty (interval 51 99) (Gives (Ok 0)) (State [(named way, 2); (named b_minus_a, interval 51 99)] [0] [] [] [] [] []) /\
  Tentative empty (interval 0 99) (Gives (Ok 0))
    (State [(named way, 1); (named b_minus_a, interval 0 49); (named b_minus_a, interval 0 99)] [0] [] [] [] [] []).
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------ 14.2 *)

(* The oracle: a mutant is walked, in a trial of a search, from the state
   where the original was first reached; the state is given back whole,
   and the mutant's verdict is carried out on the refusal. *)
Definition verdict_fact := 62.
Definition mutant : prog := tell 61 2 (final_of 60 (fun v => Ret (Refused (S v)))).
Definition oracle_item := 1.
Definition oracle (q : nat) : prog :=
  if Nat.eqb q oracle_item then
    Attempt mutant (fun r => match r with Refused (S verdict) => tell verdict_fact verdict (give 0) | _ => refuse end)
  else refuse.

Theorem oracle_try :
  block_runs laws (staged_by tentative_stage) no_cells oracle (tell 60 1 (keep_check oracle_item (give 0))) empty
    (Gives (Ok 0)) (State [(named verdict_fact, 1); (named 60, 1)] [0] [] [] [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------- a hole tried by turns *)

(* A block's hole ?m; a comparison, of stage 0, tells ?m := h2; a search
   tries h1, then h2. Whether the comparison is written before the search
   or after, it has run when the search chooses: h1 conflicts with it, is
   taken back, and h2 stands. *)
Theorem hole_tried_in_either_order :
  let solved := State [(made first_hole, h2)] [0] [] [] [] [] [] in
  Searches empty (ask (NewCell Hole) (fun m => keep_check (equal_to_h2 m) (keep_check (choose m) (give 0)))) (Gives (Ok 0)) solved /\
  Searches empty (ask (NewCell Hole) (fun m => keep_check (choose m) (keep_check (equal_to_h2 m) (give 0)))) (Gives (Ok 0)) solved.
Proof. conj_split; runs. Qed.
