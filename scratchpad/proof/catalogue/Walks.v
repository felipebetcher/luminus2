(* Group 8 of the catalogue: walks, logs, whole blocks.

   A log is facts told during the walk, keyed by what they are about (a
   variable, a place, a path), improved by union; an analysis is a rule
   at the end that reads them. A place is part of what is told, so the
   order of the walk does not decide the order of the log.

   - 8.1 `replay_once`: a linear variable used at two places is refused,
     naming both, whichever part was walked first; used once, it passes.
   - 8.2 `branches_disagree`: two branches of a match, one uses x: the
     analysis at their meeting refuses, naming both ends.
   - 8.3 `spent_on_the_path`: what is spent is told for the path it is
     spent on; read on the same path after the use, it is spent, with
     its place; on a sibling path, it is not.
   - 8.4 `quiet_walk`: a walk under a quiet context logs no use, and the
     cell it found stays.
   - 8.5 `in_front`: a call that gives a new value makes a cell, tells it
     as a binding in front of the statement, and is the cell in its
     place; the statement reads what is in front of it.
   - 8.6 `passes_in_order`: no body sees a member declared after it;
     positivity, which reads every constructor, runs once all are told.
   - 8.7 `copies`: a copy is a question keyed by member and value: asked
     twice it is walked once (its fact told once); a copy that demands a
     larger one of itself is refused, by a context of the copies in
     work, and does not run on.
   - 8.8 `actions`: f and g call each other and g acts: both act, g with
     rank 1 and f with rank 2. A fixpoint over a block is the end rule's
     own loop over what was told (`cycle_answer_is_least` in Joins.v
     bounds its rounds).
   - 8.9 `mentions_checked`: f(n) = f(n.pred) with the list [0] passes;
     f(n) = f(n) is refused. The check reads each mention once.
   - 8.10 `tail_puts_are_one_extent`: a sequence of statements, each
     putting a binding for the rest, is one extent: entering every put,
     running the body and giving back the scope once is the same run.
     So the extents of a sequence close together, and an implementation
     may hold one mark for all of them; a refusal in the last statement
     leaves the region as before (`undo_restores`).
   - 8.11 `stopped_not_answered`: a recursion as deep as the term, run
     with too small a bound, stops, and gives no answer; with enough, it
     gives the answer (Bounds.v: `budget_only_refuses`,
     `more_budget_same_answer`).

   8.12 (an evaluation machine with its stack in the heap) and 8.13 (a
   collection of what one run made) are about how an implementation
   stores what is open and what is made. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model Coverage Bounds.
From Catalogue Require Import Library.
Import ListNotations.

Definition no_rule (_ : nat) := refuse.

(* ------------------------------------------------------------- 8.1 *)

Definition used_x := 310.
Definition fault_x := 311.

Definition replay : prog :=
  fact used_x
    (fun u => match members (u / 3) with [_] => give 0 | _ => tell fault_x (told_once (u / 3)) refuse end)
    (give 0).

Theorem replay_once :
  run by_law no_rule empty (tell used_x (union (2 ^ 5)) (tell used_x (union (2 ^ 3)) replay)) Wrong
    (State [(fault_x, told_once 40); (used_x, union 40); (used_x, union 32)] 0 [] [] []) /\
  run by_law no_rule empty (tell used_x (union (2 ^ 3)) (tell used_x (union (2 ^ 5)) replay)) Wrong
    (State [(fault_x, told_once 40); (used_x, union 40); (used_x, union 8)] 0 [] [] []) /\
  run by_law no_rule empty (tell used_x (union (2 ^ 3)) (tell used_x (union (2 ^ 3)) replay)) (Ok 0)
    (State [(used_x, union 8)] 0 [] [] []).
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 8.2 *)

Definition used_in (branch : nat) := 320 + branch.
Definition disagree := 325.

(* At the meeting, the variables each branch used must be the same. *)
Definition meeting : prog :=
  fact (used_in 1) (fun a => fact (used_in 2) (fun b => if Nat.eqb a b then give 0 else tell disagree (told_once 12) refuse)
                                (tell disagree (told_once 12) refuse))
    (fact (used_in 2) (fun _ => tell disagree (told_once 12) refuse) (give 0)).

Theorem branches_disagree :
  run by_law no_rule empty (tell (used_in 1) (union 1) meeting) Wrong
    (State [(disagree, told_once 12); (used_in 1, union 1)] 0 [] [] []) /\
  run by_law no_rule empty (tell (used_in 1) (union 1) (tell (used_in 2) (union 1) meeting)) (Ok 0)
    (State [(used_in 2, union 1); (used_in 1, union 1)] 0 [] [] []).
Proof. split; runs. Qed.

(* ------------------------------------------------------------- 8.3 *)

Definition path := 4.
Definition spent (p : nat) := 330 + p.

(* x spent at a place on the path in force; asked on a path, the place it
   was spent at, or 0 where it is not. *)
Definition use_x (place : nat) (k : prog) := in_force path (fun p => tell (spent p) (told_once place) k).
Definition is_spent : prog := in_force path (fun p => fact (spent p) (fun v => give (v / 3)) (give 0)).

Theorem spent_on_the_path :
  run by_law no_rule empty
    (put (Context path (Some 1)) (use_x 7 is_spent) (fun in_arm_1 =>
     put (Context path (Some 2)) is_spent (fun in_arm_2 => give (10 * in_arm_1 + in_arm_2))))
    (Ok 70) (State [(spent 2, told_once 7)] 0 [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 8.4 *)

Definition quiet := 5.
Definition used_y := 340.

Definition log_use (k : prog) := in_force quiet (fun q => if Nat.eqb q 0 then tell used_y (union 1) k else k).
Definition proof_walk : prog := ask NewCell (fun c => tell c (told_once 3) (log_use (give c))).

Theorem quiet_walk :
  run by_law no_rule empty (Put (Context quiet (Some 1)) proof_walk Ret) (Ok 0) (State [(0, told_once 3)] 1 [] [] []) /\
  run by_law no_rule empty proof_walk (Ok 0) (State [(used_y, union 1); (0, told_once 3)] 1 [] [] []).
Proof. split; runs. Qed.

(* ------------------------------------------------------------- 8.5 *)

Definition front := 350.
Definition g_of_x := 1.

(* g(x) gives a new value: a cell bound in front of the statement, and
   the cell stands where the call stood. *)
Definition hoisting (q : nat) : prog :=
  if Nat.eqb q g_of_x then ask NewCell (fun t => tell t (told_once 9) (tell front (union (2 ^ t)) (give t))) else refuse.

Definition statement : prog :=
  ask (Ruled g_of_x) (fun argument => fact front (fun f => give (100 * (f / 3) + argument)) refuse).

Theorem in_front :
  run by_law hoisting empty statement (Ok 100) (State [(front, union 1); (0, told_once 9)] 1 [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 8.6 *)

Definition visible := 6.
Definition type_of (m : nat) := 360 + m.
Definition constructors_told := 365.

(* A body sees the members declared before it. *)
Definition reads_member (j : nat) (k : prog) : prog :=
  in_force visible (fun v => if Nat.leb v j then refuse else fact (type_of j) (fun _ => k) refuse).

Definition positivity : prog := fact constructors_told (fun _ => give 1) refuse.

Theorem passes_in_order :
  let declared := State [(constructors_told, 0); (type_of 2, 0); (type_of 1, 0)] 0 [] [] [] in
  run by_law no_rule declared (Put (Context visible (Some 1)) (reads_member 2 (give 0)) Ret) Wrong declared /\
  run by_law no_rule declared (Put (Context visible (Some 2)) (reads_member 1 (give 0)) Ret) (Ok 0) declared /\
  run by_law no_rule declared positivity (Ok 1) declared /\
  run by_law no_rule (State [(type_of 1, 0)] 0 [] [] []) positivity Wrong (State [(type_of 1, 0)] 0 [] [] []).
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------- 8.7 *)

Definition copies_in_work := 7.
Definition walked (n : nat) := 370 + n.
Definition copy (n : nat) := 10 + n.

(* f<n> walks once; the growing f<n> demands f<n+1>, and a copy larger
   than one in work is refused. *)
Definition copying (q : nat) : prog := let n := q - 10 in tell (walked n) (told_once 1) (give 0).

Definition growing (q : nat) : prog :=
  let n := q - 10 in
  in_force copies_in_work (fun w =>
    if andb (negb (Nat.eqb w 0)) (Nat.ltb (pred w) n) then refuse
    else Put (Context copies_in_work (Some n)) (Ask (Ruled (copy (S n))) Ret) Ret).

Theorem copies :
  run by_law copying empty (ask (Ruled (copy 0)) (fun _ => ask (Ruled (copy 1)) (fun _ => ask (Ruled (copy 0)) give)))
    (Ok 0) (State [(walked 1, told_once 1); (walked 0, told_once 1)] 0 [] [] []) /\
  run by_law growing empty (Ask (Ruled (copy 0)) Ret) Wrong empty.
Proof. split; runs. Qed.

(* ------------------------------------------------------------- 8.8 *)

Definition acts_directly (m : nat) := 380 + m.
Definition calls (m : nat) := 385 + m.
Definition rank (m : nat) := 390 + m.
Definition f_ := 0.
Definition g_ := 1.

(* The least rank: 1 where it acts itself, one more than the least rank
   of what it calls, found again until nothing changes. *)
Definition step_ranks (direct : nat -> bool) (callee : nat -> nat) (r : nat -> nat) (m : nat) : nat :=
  if direct m then 1 else match r (callee m) with 0 => 0 | k => S k end.

Fixpoint ranks (n : nat) (direct : nat -> bool) (callee : nat -> nat) : nat -> nat :=
  match n with 0 => fun _ => 0 | S n => step_ranks direct callee (ranks n direct callee) end.

Definition settle_actions : prog :=
  fact (calls f_) (fun cf => fact (calls g_) (fun cg =>
    let direct m := Nat.eqb m g_ in
    let callee m := if Nat.eqb m f_ then cf / 3 else cg / 3 in
    let r := ranks 3 direct callee in
    tell (rank f_) (told_once (r f_)) (tell (rank g_) (told_once (r g_)) (give 0))) refuse) refuse.

Theorem actions :
  run by_law no_rule (State [(calls g_, told_once f_); (calls f_, told_once g_)] 0 [] [] []) settle_actions (Ok 0)
    (State [(rank g_, told_once 1); (rank f_, told_once 2); (calls g_, told_once f_); (calls f_, told_once g_)] 0 [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 8.9 *)

Definition mention := 395.        (* the first argument of a call of f: 1 smaller, 0 the same *)
Definition stated_decreasing := 396.

Definition check_mentions : prog :=
  fact stated_decreasing (fun _ => fact mention (fun m => if Nat.eqb m (told_once 1) then give 0 else refuse) (give 0)) refuse.

Theorem mentions_checked :
  run by_law no_rule (State [(mention, told_once 1); (stated_decreasing, 0)] 0 [] [] []) check_mentions (Ok 0)
    (State [(mention, told_once 1); (stated_decreasing, 0)] 0 [] [] []) /\
  run by_law no_rule (State [(mention, told_once 0); (stated_decreasing, 0)] 0 [] [] []) check_mentions Wrong
    (State [(mention, told_once 0); (stated_decreasing, 0)] 0 [] [] []).
Proof. split; runs. Qed.

(* ------------------------------------------------------------ 8.10 *)

Definition nest (ps : list Model.put) (body : prog) : prog := fold_right (fun p b => Put p b Ret) body ps.

Lemma restore_restore s s' s1 : restore s (restore s' s1) = restore s s1.
Proof. reflexivity. Qed.

Theorem tail_puts_are_one_extent join rule ps : forall s s0 body r s2,
  enter_all ps s = Some s0 ->
  (run join rule s (nest ps body) r s2 <-> exists s1, run join rule s0 body r s1 /\ s2 = restore s s1).
Proof.
  induction ps as [|p ps IH]; simpl; intros s s0 body r s2 E.
  - inversion E; subst. split.
    + intros H. exists s2. split; auto. destruct (extent _ _ _ _ _ _ H) as [e1 [e2 _]].
      destruct s0, s2; unfold restore; simpl in *; subst; reflexivity.
    + intros [s1 [H e]]. subst. destruct (extent _ _ _ _ _ _ H) as [e1 [e2 _]].
      replace (restore s0 s1) with s1; auto. destruct s0, s1; unfold restore; simpl in *; subst; reflexivity.
  - destruct (enter p s) as [s'|] eqn:e; [| discriminate]. split.
    + intros H. inversion H; subst; [| congruence].
      match goal with He : enter p s = Some ?x, Hb : run _ _ ?x (nest ps body) _ _,
                      Hk : run _ _ (restore _ _) (Ret _) _ _ |- _ =>
        rewrite e in He; inversion He; subst; inversion Hk; subst;
        destruct (proj1 (IH _ s0 body _ _ E) Hb) as [s1 [H1 e1]] end.
      exists s1. split; auto. subst. reflexivity.
    + intros [s1 [H1 e1]]. subst.
      eapply run_put; [exact e | apply (proj2 (IH s' s0 body r (restore s' s1) E)); eauto |].
      rewrite restore_restore. constructor.
Qed.

(* ------------------------------------------------------------ 8.11 *)

(* A term nested n deep: each level asks the one beneath. *)
Definition nested (q : nat) : prog := match q with 0 => give 0 | S n => ask (Ruled n) (fun v => give (S v)) end.

Theorem stopped_not_answered :
  eval by_law nested false 10 empty (Ask (Ruled 50) Ret) = None /\
  eval by_law nested false 1000 empty (Ask (Ruled 50) Ret) = Some (Ok 50, empty).
Proof. split; vm_compute; reflexivity. Qed.
