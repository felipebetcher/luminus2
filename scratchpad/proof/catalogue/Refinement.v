(* Group 5 of the catalogue: a refinement in a branch.

   A branch refines a variable for its extent (`Put (Refine level v)`),
   and every question beneath reads it (`KnownAt`). An answer that read
   it recorded the entry (`IEntry`), so it is not given outside the
   branch (`refinement_read` in Remembering.v, `unknown_unrecorded_is_unsound`
   in Reuse.v).

   - 5.1 `branch_reentered`: a check made in branch 1 waits; branch 2
     solves what it waits on; the check is taken up where the match
     stands, after branch 2, in branch 1's refinement put again, and
     sees it; branch 2 saw its own, and after the match neither holds.
     `branch_sees_its_own` says why it is taken up there and not inside
     branch 2: while a branch's refinement is in force, every state any
     program passes through beneath it, whatever the rules, knows the
     variable as the branch does. A put only adds what is known
     (`puts_exact` in Exact.v); seeing branch 1's refinement from inside
     branch 2 would take one back. So a check is taken up at the nearest
     scope both branches extend, which is one order of waking (6.3).
   - 5.2 `outside_unknown`: an unknown made before a branch, compared
     inside it with the refined variable, is solved to the variable, a
     term that holds outside; made inside the branch, to what the branch
     knows.

   5.3 (one write logged for undo and for the collector) is about how an
   implementation keeps its log: undo is `undo_restores`, and what a
   collector needs is outside a model of the state (8.13). *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model Exact Reuse.
From Catalogue Require Import Library.
Import ListNotations.

(* ------------------------------------------------------------- 5.1 *)

Lemma only_all p : only (fun _ => True) p.
Proof. induction p; constructor; auto. Qed.

Lemma enter_keeps_known p s s0 l b :
  known b <> None -> enter p s = Some s0 -> nth_error (scope s) l = Some b -> nth_error (scope s0) l = Some b.
Proof.
  intros K E N. assert (L : l < length (scope s)) by (apply nth_error_Some; congruence).
  destruct p as [t | t v | l' v | c v]; simpl in E.
  - inversion E; subst. simpl. rewrite nth_error_app1; auto.
  - inversion E; subst. simpl. rewrite nth_error_app1; auto.
  - destruct (nth_error (scope s) l') as [[t d [k|]]|] eqn:e; inversion E; subst. simpl.
    rewrite nth_set. destruct (Nat.eqb l l') eqn:x; auto.
    apply Nat.eqb_eq in x. subst. rewrite N in e. inversion e; subst. simpl in K. congruence.
  - inversion E; subst. auto.
Qed.

Theorem branch_sees_its_own join rule s p s' l b :
  known b <> None -> nth_error (scope s) l = Some b ->
  visits join rule s p s' -> nth_error (scope s') l = Some b.
Proof.
  intros K N V.
  refine (visits_keep join rule (fun _ => True) (fun f => nth_error (fst (fst f)) l = Some b)
            _ _ (fun q => only_all (rule q)) s p s' V (only_all p) N).
  - intros p0 s0 s1 _ E P. simpl in *. eapply enter_keeps_known; eauto.
  - intros q s0 _ P. exact P.
Qed.

Definition variable_n := 0.
Definition zero_ := 0.
Definition succ_ := 1.
Definition unknown_k := 900.
Definition passed := 901.
Definition made_in_branch_1 := 1.

(* The check of branch 1: n is Zero there; it waits on ?k. Asked where n
   is known, as is; where it is not, branch 1's refinement put again. *)
Definition branch_check (q : nat) : prog :=
  if Nat.eqb q made_in_branch_1 then
    check made_in_branch_1
      (ask (KnownAt variable_n) (fun known_now =>
        let body := fact unknown_k
          (fun _ => ask (KnownAt variable_n) (fun kn =>
             if Nat.eqb kn (S zero_) then tell passed (told_once 1) (give 0) else refuse))
          (Ret (Waits unknown_k)) in
        if Nat.eqb known_now 0 then Put (Refine variable_n zero_) body Ret else body))
  else refuse.

Definition match_n : prog :=
  Put (Bind 0)
    (put (Refine variable_n zero_) (Ask (Ruled made_in_branch_1) Ret) (fun _ =>
     put (Refine variable_n succ_) (tell unknown_k (told_once 1) (ask (KnownAt variable_n) give)) (fun in_branch_2 =>
     wake unknown_k (ask (KnownAt variable_n) (fun after => give (10 * in_branch_2 + after))))))
    Ret.

Theorem branch_reentered :
  run by_law branch_check empty match_n (Ok 20)
    (State [(passed, told_once 1); (unknown_k, told_once 1); (waiters unknown_k, union (2 ^ made_in_branch_1))] 0 [] [] []).
Proof. runs. Qed.

(* ------------------------------------------------------------- 5.2 *)

Definition unknown_x := 910.
Definition born_x := 911.
Definition x_is_n := 2.
Definition term_zero := 1.
Definition term_n := 2.

(* ?x == n: solved to what is known of n only where as much was known
   where ?x was made; otherwise to n itself. *)
Definition solving (q : nat) : prog :=
  if Nat.eqb q x_is_n then
    ask (KnownAt variable_n) (fun now =>
      fact born_x (fun then_ =>
        let solution := if Nat.eqb now (S zero_) then term_zero else term_n in
        tell unknown_x (told_once (if Nat.eqb (told_once now) then_ then solution else term_n)) (give 0))
      refuse)
  else refuse.

Definition make_x (k : prog) : prog := ask (KnownAt variable_n) (fun now => tell born_x (told_once now) k).

Theorem outside_unknown :
  run by_law solving empty
    (Put (Bind 0) (make_x (Put (Refine variable_n zero_) (Ask (Ruled x_is_n) Ret) Ret)) Ret)
    (Ok 0) (State [(unknown_x, told_once term_n); (born_x, told_once 0)] 0 [] [] []) /\
  run by_law solving empty
    (Put (Bind 0) (Put (Refine variable_n zero_) (make_x (Ask (Ruled x_is_n) Ret)) Ret) Ret)
    (Ok 0) (State [(unknown_x, told_once term_zero); (born_x, told_once (S zero_))] 0 [] [] []).
Proof. split; runs. Qed.
