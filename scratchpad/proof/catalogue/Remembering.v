(* Group 2 of the catalogue: remembering.

   An answer depends on what it read, and on nothing else; a record that
   holds exactly that is forced (`record_is_forced`, Records.v) and sound
   (`reuse_is_sound`, DReuse.v). So memory on and memory off give the
   same answers (2.2). Each theorem here runs an entry's smallest case:
   the answer where it was found, where something it did not read changed
   (the same: it may be given again), and where something it read changed
   (another: it may not).

   - 2.1 `kept_while_read_same`: an answer that read one fact.
   - 2.3 `stuck_until_told`: a neutral stuck on an opaque variable waits
     on it while nothing it waits on is told, and reduces once it is.
   - 2.4 `refinement_read`: f(x) names x; asked in the branch and after
     it, it is two questions, since x's binding is part of its key, and
     the answers differ. g names nothing: one question, one answer, in
     both.
   - 2.5 `cycles`: a question that meets itself gets what it assumes
     (`assumed`, here "never"), and its rule is run again from what it
     found, joined, until that holds: a type built only from itself is
     never built; A = { .Wrap(B) | .Base } and B = { .Node(A) } are both
     built. B asked while A is open, assuming "never", gives "never": an
     answer that leaned on an assumption further out differs from the
     answer where nothing is assumed, so it is not given there.
   - 2.6 `position_moves`: whether f(0) unfolds reads the phase and the
     cycle in work, both contexts: in the phase of types, or while f's
     cycle is being checked, it stays neutral; after, it unfolds. Nothing
     waits on the cycle closing, which would never come for f(0) in f's
     own body.
   - 2.7 `made_once`: a thing made for a key is one cell however often it
     is asked: a cell is named by the path of questions open where it was
     made and its place among that rule's cells, so asking again makes the cell of the same
     name, and the tell of it changes nothing. A cell made in a failed
     attempt and made again is the cell of the same name: a name says
     what made it, not when, so nothing that refers to it can mean
     another.
   - 2.8 `reads_by_part`: a check that read a member's type and found a
     name absent from a finished module (its names, sealed) is the same
     where the member's body changed, and another where the type changed
     or the name was added. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
From Catalogue Require Import Library.
Import ListNotations.

Definition names_of_module := 42.
Definition laws (f : nat) := if Nat.eqb f names_of_module then Collection else Once.
Definition Runs rule s p o t := block_runs laws plain no_cells rule p s o t.
Definition no_rule (_ : nat) := refuse.

(* ------------------------------------------------------------- 2.1 *)

Definition reads_a := 1.
Definition fact_a := 0.
Definition fact_b := 1.

Definition memo_rule (q : nat) : prog :=
  if Nat.eqb q reads_a then final_of fact_a (fun v => give (S v)) else refuse.

Theorem kept_while_read_same :
  let s := State [(named fact_b, 1); (named fact_a, 1)] [0] [] [] [] [] [] in
  let t := State [(named fact_b, 2); (named fact_a, 1)] [0] [] [] [] [] [] in
  let u := State [(named fact_b, 1); (named fact_a, 2)] [0] [] [] [] [] [] in
  Runs memo_rule s (Ask (Ruled reads_a []) Ret) (Gives (Ok 2)) s /\
  Runs memo_rule t (Ask (Ruled reads_a []) Ret) (Gives (Ok 2)) t /\
  Runs memo_rule u (Ask (Ruled reads_a []) Ret) (Gives (Ok 3)) u.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 2.3 *)

Definition opaque_x := 10.
Definition unrelated := 11.

(* f applied n times to x is question n + 1; question 0 is the block's. *)
Definition stuck_rule (q : nat) : prog :=
  match q with 0 => refuse | 1 => final_of opaque_x give | S n => ask (Ruled n []) (fun v => give (S v)) end.

Theorem stuck_until_told :
  Runs stuck_rule empty (Ask (Ruled 4 []) Ret) (Stops (Waits (named opaque_x))) empty /\
  Runs stuck_rule (State [(named unrelated, 0)] [0] [] [] [] [] []) (Ask (Ruled 4 []) Ret) (Stops (Waits (named opaque_x)))
    (State [(named unrelated, 0)] [0] [] [] [] [] []) /\
  Runs stuck_rule (State [(named opaque_x, 5)] [0] [] [] [] [] []) (Ask (Ruled 4 []) Ret) (Gives (Ok 8))
    (State [(named opaque_x, 5)] [0] [] [] [] [] []).
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 2.4 *)

Definition f_of_x := 1.
Definition g_alone := 2.
Definition succ_ := 1.

Definition refined_rule (q : nat) : prog :=
  if Nat.eqb q f_of_x then ask (KnownAt 0) (fun k => give (if Nat.eqb k (S succ_) then 1 else 0))
  else if Nat.eqb q g_alone then give 5
  else refuse.

(* f(x) names x, the variable it uses; g names none. *)
Definition uses_of (q : nat) : list nat := if Nat.eqb q f_of_x then [0] else [].
Definition in_branch (q : nat) : prog := Put (Bind 0) (Put (Refine 0 succ_) (Ask (Ruled q (uses_of q)) Ret) Ret) Ret.
Definition after_match (q : nat) : prog := Put (Bind 0) (Ask (Ruled q (uses_of q)) Ret) Ret.

Theorem refinement_read :
  Runs refined_rule empty (in_branch f_of_x) (Gives (Ok 1)) empty /\
  Runs refined_rule empty (after_match f_of_x) (Gives (Ok 0)) empty /\
  Runs refined_rule empty (in_branch g_alone) (Gives (Ok 5)) empty /\
  Runs refined_rule empty (after_match g_alone) (Gives (Ok 5)) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 2.5 *)

Definition type_l := 0.
Definition type_a := 1.
Definition type_b := 2.
Definition can_be_built (t : nat) := 20 + t.

(* "Can be built" assumes "never" (0) of itself, and its answers join by
   the larger: the least answer. *)
Definition building_declared (q : nat) : declared :=
  if Nat.leb 20 q then Declared One (fun a b => Some (Nat.max a b)) (fun _ => true) (Some 0) 0 else plain q.

Definition building (q : nat) : prog :=
  match q - 20 with
  | 0 => ask (Ruled (can_be_built type_l) []) give                               (* L = { .Cons(L) } *)
  | 1 => ask (Ruled (can_be_built type_b) []) (fun b => give (Nat.max b 1))     (* A = { .Wrap(B) | .Base } *)
  | _ => ask (Ruled (can_be_built type_a) []) give                               (* B = { .Node(A) } *)
  end.

Definition Cycles rule s p o t := block_runs laws building_declared no_cells rule p s o t.

Theorem cycles :
  Cycles building empty (Ask (Ruled (can_be_built type_l) []) Ret) (Gives (Ok 0)) empty /\
  Cycles building empty (Ask (Ruled (can_be_built type_a) []) Ret) (Gives (Ok 1)) empty /\
  Cycles building empty (Ask (Ruled (can_be_built type_b) []) Ret) (Gives (Ok 1)) empty /\
  Cycles building (State [] [0] [] [] [(key_of (can_be_built type_a) [], Some 0)] [] [])
    (Ask (Ruled (can_be_built type_b) []) Ret) (Gives (Ok 0)) (State [] [0] [] [] [(key_of (can_be_built type_a) [], Some 0)] [] []).
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 2.6 *)

Definition phase := 5.
Definition of_types := 1.
Definition cycle_in_work := 6.
Definition cycle_of_f := 3.
Definition f_at_0 := 1.

Definition unfolding (q : nat) : prog :=
  if Nat.eqb q f_at_0 then
    in_force phase (fun p => if Nat.eqb p (S of_types) then give 0
      else in_force cycle_in_work (fun c => give (if Nat.eqb c (S cycle_of_f) then 0 else 1)))
  else refuse.

Theorem position_moves :
  Runs unfolding empty (Put (Context cycle_in_work (Some cycle_of_f)) (Ask (Ruled f_at_0 []) Ret) Ret) (Gives (Ok 0)) empty /\
  Runs unfolding empty (Ask (Ruled f_at_0 []) Ret) (Gives (Ok 1)) empty /\
  Runs unfolding empty (Put (Context phase (Some of_types)) (Ask (Ruled f_at_0 []) Ret) Ret) (Gives (Ok 0)) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 2.7 *)

Definition made_for (key : nat) := 30 + key.

Definition making (q : nat) : prog :=
  ask (NewCell Name) (fun c => tell (made_for q) c (give c)).

Theorem made_once :
  Runs making empty
    (ask (Ruled 1 []) (fun c1 => ask (Ruled 1 []) (fun c2 => give (if Nat.eqb c1 c2 then 1 else 0))))
    (Gives (Ok 1)) (State [(named (made_for 1), cell_name Name [key_of 1 []] [0])] [0] [] [] [] [] []) /\
  Runs making empty (Attempt (ask (Ruled 2 []) (fun _ => refuse)) (fun _ => ask (Ruled 2 []) give))
    (Gives (Ok (cell_name Name [key_of 2 []] [0]))) (State [(named (made_for 2), cell_name Name [key_of 2 []] [0])] [0] [] [] [] [] []).
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------- 2.8 *)

Definition type_of_m := 40.
Definition body_of_m := 41.
Definition name_n := 3.
Definition block_check := 1.

Definition checking (q : nat) : prog :=
  if Nat.eqb q block_check then
    final_of type_of_m (fun t => final_of names_of_module (fun ns =>
      give (if existsb (Nat.eqb name_n) (members ns) then 0 else S t)))
  else refuse.

Theorem reads_by_part :
  let names_without := sealed (set_of [1]) in
  let names_with := sealed (set_of [1; name_n]) in
  let before := State [(named names_of_module, names_without); (named body_of_m, 1); (named type_of_m, 1)] [0] [] [] [] [] [] in
  let body_changed := State [(named names_of_module, names_without); (named body_of_m, 2); (named type_of_m, 1)] [0] [] [] [] [] [] in
  let type_changed := State [(named names_of_module, names_without); (named body_of_m, 1); (named type_of_m, 2)] [0] [] [] [] [] [] in
  let name_added := State [(named names_of_module, names_with); (named body_of_m, 1); (named type_of_m, 1)] [0] [] [] [] [] [] in
  Runs checking before (Ask (Ruled block_check []) Ret) (Gives (Ok 2)) before /\
  Runs checking body_changed (Ask (Ruled block_check []) Ret) (Gives (Ok 2)) body_changed /\
  Runs checking type_changed (Ask (Ruled block_check []) Ret) (Gives (Ok 3)) type_changed /\
  Runs checking name_added (Ask (Ruled block_check []) Ret) (Gives (Ok 0)) name_added.
Proof. conj_split; runs. Qed.
