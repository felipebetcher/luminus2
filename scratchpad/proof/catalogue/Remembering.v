(* Group 2 of the catalogue: remembering.

   The model keeps no memory in its state: `reuse_is_sound` (Reuse.v)
   proves that an answer given again from memory is the answer its rule
   gives where what it read gives the same, and `record_is_forced`
   (Designs.v) that a sound engine that reuses every answer it can
   decides by exactly what the answer read. So memory on and memory off
   give the same answers (2.2), and what an answer read is what it
   depends on (2.1, 2.3, 2.4, 2.8, 2.9). Each theorem here runs an
   entry's smallest case: the answer at the state it was found, at one
   where something it did not read changed (the same: it is reused), and
   at one where something it read changed (another: it is not).

   - 2.1 `kept_while_read_same`: an answer recorded with the one fact it
     read; the record agrees with a state where another fact changed, so
     `reuse_is_sound` gives it there; a change of the fact read changes
     the answer.
   - 2.3 `stuck_until_told`: a neutral stuck on an opaque variable is
     stuck while nothing it waits on is told, and reduces once it is.
   - 2.4 `refinement_read`: an answer that read a refined variable
     differs outside the branch; one that read nothing of it is the same.
   - 2.5 `cycles`: a question that meets itself answers by an assumption
     in force, found again until it holds; a type that can only be built
     from itself is never built; an answer found while leaning on an
     outer assumption differs from the answer asked where nothing is
     assumed, and it read the assumption, so it is not reused there.
   - 2.6 `position_moves`: whether a definition unfolds reads whether its
     cycle is whole (a fact) and the phase (a context). Read as not whole
     it is neutral; once whole is told it unfolds; in the phase of types
     it does not.
   - 2.7 `made_once`: a thing made once for a key is one cell however
     often it is asked; a cell made in a failed attempt is never given
     again.
   - 2.8 `reads_by_part`: a check that read a member's type and found a
     name absent is the same where the member's body changed, and
     another where the type changed or the name was added. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model Coverage Guarantees Reuse.
From Catalogue Require Import Library.
Import ListNotations.

(* ------------------------------------------------------------- 2.1 *)

Definition reads_a := 1.
Definition fact_a := 700.
Definition fact_b := 701.

Definition memo_rule (q : nat) : prog :=
  if Nat.eqb q reads_a then Ask (Fact fact_a) (fun r => match r with Ok v => Ret (Ok (S v)) | _ => Ret Wrong end)
  else Ret Wrong.

Definition its_record (x : item) := x = IFact fact_a \/ x = IOpen reads_a.

Theorem kept_while_read_same :
  let s := State [(fact_b, 1); (fact_a, 1)] 0 [] [] [] in
  let t := State [(fact_b, 2); (fact_a, 1)] 0 [] [] [] in
  let u := State [(fact_b, 1); (fact_a, 2)] 0 [] [] [] in
  within Nat.max memo_rule its_record 0 true true s (Ask (Ruled reads_a) Ret) (Ok 2) s /\
  agrees its_record 0 s t /\
  (exists t1, run (join Nat.max) memo_rule t (Ask (Ruled reads_a) Ret) (Ok 2) t1) /\
  run (join Nat.max) memo_rule u (Ask (Ruled reads_a) Ret) (Ok 3) u.
Proof.
  intros s t u.
  assert (W : within Nat.max memo_rule its_record 0 true true s (Ask (Ruled reads_a) Ret) (Ok 2) s).
  { change s with (settle s (closed s (opened reads_a s)) (Ok 2)) at 2.
    eapply within_ask; [| constructor].
    apply asked_within_ruled; [right; reflexivity | simpl; tauto |].
    eapply within_ask; [apply asked_within_here; [left; reflexivity | reflexivity] | constructor]. }
  assert (A : agrees its_record 0 s t).
  { unfold agrees, its_record, level_read; simpl.
    split; [intros f [e|e]; inversion e; reflexivity |].
    split; [intros [e|e]; discriminate |].
    split; [lia |]. split; [reflexivity |].
    split; [intros l [H|[e|e]]; [destruct l; reflexivity | discriminate | discriminate] |].
    split; [intros c [e|e]; discriminate |].
    intros q [e|e]; [discriminate | inversion e; tauto]. }
  split; [exact W | split; [exact A | split]].
  - pose proof (reuse_is_sound Nat.max memo_rule its_record 0 true true eq_refl eq_refl) as R.
    destruct (R _ _ _ _ W t A) as [t1 [H _]]. exists t1. exact H.
  - runs.
Qed.

(* ------------------------------------------------------------- 2.3 *)

Definition opaque_x := 710.
Definition unrelated := 711.

(* f(f(f(x))): the value of n applications of f to x, stuck while x is not
   defined. *)
Definition stuck_rule (q : nat) : prog :=
  match q with
  | 0 => Ask (Fact opaque_x) Ret
  | S n => ask (Ruled n) (fun v => give (S v))
  end.

Theorem stuck_until_told :
  run by_law stuck_rule empty (Ask (Ruled 3) Ret) (Waits opaque_x) empty /\
  run by_law stuck_rule (State [(unrelated, 0)] 0 [] [] []) (Ask (Ruled 3) Ret) (Waits opaque_x)
    (State [(unrelated, 0)] 0 [] [] []) /\
  run by_law stuck_rule (State [(opaque_x, 5)] 0 [] [] []) (Ask (Ruled 3) Ret) (Ok 8)
    (State [(opaque_x, 5)] 0 [] [] []).
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 2.4 *)

Definition f_of_x := 1.
Definition g_alone := 2.
Definition zero_ := 0.
Definition succ_ := 1.

(* f(x) opens where x is known to be a successor; g reads nothing of x. *)
Definition refined_rule (q : nat) : prog :=
  if Nat.eqb q f_of_x then ask (KnownAt 0) (fun k => give (if Nat.eqb k (S succ_) then 1 else 0))
  else if Nat.eqb q g_alone then give 5
  else refuse.

Definition in_branch (q : nat) : prog := Put (Bind 0) (Put (Refine 0 succ_) (Ask (Ruled q) Ret) Ret) Ret.
Definition after_match (q : nat) : prog := Put (Bind 0) (Ask (Ruled q) Ret) Ret.

Theorem refinement_read :
  run by_law refined_rule empty (in_branch f_of_x) (Ok 1) empty /\
  run by_law refined_rule empty (after_match f_of_x) (Ok 0) empty /\
  run by_law refined_rule empty (in_branch g_alone) (Ok 5) empty /\
  run by_law refined_rule empty (after_match g_alone) (Ok 5) empty.
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 2.5 *)

(* Types: L = { .Cons(L) }, A = { .Wrap(B) | .Base }, B = { .Node(A) }.
   "Can be built" is 1, "never" 0; the least answer is assumed first. *)
Definition type_l := 0.
Definition type_a := 1.
Definition type_b := 2.
Definition assumed (t : nat) := 10 + t.
Definition can_be_built (t : nat) := 20 + t.

(* Asked where an assumption about the type is in force, the assumption;
   otherwise the question. *)
Definition built (t : nat) (k : nat -> prog) : prog :=
  in_force (assumed t) (fun a => if Nat.eqb a 0 then ask (Ruled (can_be_built t)) k else k (pred a)).

Definition fields (t : nat) (k : nat -> prog) : prog :=
  match t with
  | 0 => built type_l k
  | 1 => built type_b (fun b => k (Nat.max b 1))
  | _ => built type_a k
  end.

(* Found again under the assumption, joined, until it holds. The answers
   have height one, so two rounds reach it (`cycle_answer_is_least` in
   Joins.v bounds the rounds by the height). *)
Fixpoint rounds (n t a : nat) : prog :=
  match n with
  | 0 => refuse
  | S n => put (Context (assumed t) (Some a)) (fields t give)
             (fun r => if Nat.eqb r a then give r else rounds n t (Nat.max a r))
  end.

Definition building (q : nat) : prog := if Nat.leb 20 q then rounds 3 (q - 20) 0 else refuse.

Theorem cycles :
  run by_law building empty (built type_l give) (Ok 0) empty /\
  run by_law building empty (built type_a give) (Ok 1) empty /\
  run by_law building empty (Put (Context (assumed type_a) (Some 0)) (built type_b give) Ret) (Ok 0) empty /\
  run by_law building empty (built type_b give) (Ok 1) empty.
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 2.6 *)

Definition whole_f := 720.
Definition phase := 5.
Definition of_types := 1.
Definition f_at_0 := 1.

(* f(0) unfolds where f's cycle is whole and the walk is past the types. *)
Definition unfolding (q : nat) : prog :=
  if Nat.eqb q f_at_0 then
    in_force phase (fun p => if Nat.eqb p (S of_types) then give 0
                             else fact whole_f (fun _ => give 1) (give 0))
  else refuse.

Theorem position_moves :
  run by_law unfolding empty (Ask (Ruled f_at_0) Ret) (Ok 0) empty /\
  run by_law unfolding empty (Tell whole_f 0 (fun _ => Ask (Ruled f_at_0) Ret)) (Ok 1) (State [(whole_f, 0)] 0 [] [] []) /\
  run by_law unfolding (State [(whole_f, 0)] 0 [] [] [])
    (Put (Context phase (Some of_types)) (Ask (Ruled f_at_0) Ret) Ret) (Ok 0) (State [(whole_f, 0)] 0 [] [] []).
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 2.7 *)

Definition made_for (key : nat) := 730 + key.
Definition suspension (key : nat) := key.

(* The suspension of a key: the cell made for it, or a new one. *)
Definition making (q : nat) : prog :=
  fact (made_for q) (fun c => give (c / 3))
    (ask NewCell (fun c => tell (made_for q) (told_once c) (give c))).

Theorem made_once :
  run by_law making empty
    (ask (Ruled (suspension 1)) (fun c1 => ask (Ruled (suspension 1)) (fun c2 => give (if Nat.eqb c1 c2 then 1 else 0))))
    (Ok 1) (State [(made_for 1, told_once 0)] 1 [] [] []) /\
  run by_law making empty
    (Attempt (ask (Ruled (suspension 2)) (fun _ => refuse)) (fun _ => ask (Ruled (suspension 2)) give))
    (Ok 1) (State [(made_for 2, told_once 1)] 2 [] [] []).
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 2.8 *)

Definition type_of_m := 740.
Definition body_of_m := 741.
Definition name_n := 742.
Definition block_check := 1.

(* A block reads the type of a member of another block, and looks up a
   name it finds absent. *)
Definition checking (q : nat) : prog :=
  if Nat.eqb q block_check then
    fact type_of_m (fun t => fact name_n (fun _ => give 0) (give (S t))) refuse
  else refuse.

Theorem reads_by_part :
  let before := State [(body_of_m, 1); (type_of_m, 1)] 0 [] [] [] in
  let body_changed := State [(body_of_m, 2); (type_of_m, 1)] 0 [] [] [] in
  let type_changed := State [(body_of_m, 1); (type_of_m, 2)] 0 [] [] [] in
  let name_added := State [(name_n, 0); (body_of_m, 1); (type_of_m, 1)] 0 [] [] [] in
  run by_law checking before (Ask (Ruled block_check) Ret) (Ok 2) before /\
  run by_law checking body_changed (Ask (Ruled block_check) Ret) (Ok 2) body_changed /\
  run by_law checking type_changed (Ask (Ruled block_check) Ret) (Ok 3) type_changed /\
  run by_law checking name_added (Ask (Ruled block_check) Ret) (Ok 0) name_added.
Proof. repeat split; runs. Qed.
