(* Bounds: a limit only refuses.

   The engine runs with a budget: as many steps, as much stack. Here the
   budget is fuel, one unit spent at each step, and running out is its
   own outcome, never an answer and never a failure a rule may catch.

   - `budget_only_refuses`: every answer given within a budget is the
     answer of the run with none (Model.v), whatever the budget.
   - `more_budget_same_answer`: with more budget, an answer given stays
     the one given.
   - `every_answer_has_a_budget`: every answer of a run is given within
     some budget.
   - `caught_bound_changes_an_answer`: where running out is a failure an
     attempt takes back and goes on from, a budget changes an answer. So
     running out must pass through every attempt, as it passes through
     every question. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model.
Import ListNotations.

Section Budget.
Variable join : nat -> nat -> option nat.
Variable rule : nat -> prog.
(* Whether an attempt takes back running out as a failure and goes on. *)
Variable catches : bool.

Fixpoint eval (n : nat) (s : state) (p : prog) {struct n} : option (result * state) :=
  match n with
  | 0 => None
  | S n =>
      match p with
      | Ret r => Some (r, s)
      | Ask (Ruled q) k =>
          if in_dec Nat.eq_dec q (open s) then eval n s (k Wrong)
          else match eval n (opened q s) (rule q) with
               | Some (r, s1) => eval n (settle s (closed s s1) r) (k r)
               | None => None
               end
      | Ask q k => match reading s q with Some (r, s1) => eval n s1 (k r) | None => None end
      | Tell f v k =>
          match tell_fact join s f v with
          | Some s1 => eval n s1 (k (Ok 0))
          | None => eval n s (k Wrong)
          end
      | Put p body k =>
          match enter p s with
          | Some s0 =>
              match eval n s0 body with
              | Some (r, s1) => eval n (restore s s1) (k r)
              | None => None
              end
          | None => eval n s (k Wrong)
          end
      | Attempt body k =>
          match eval n s body with
          | Some (r, s1) => eval n (settle s s1 r) (k r)
          | None => if catches then eval n s (k Wrong) else None
          end
      end
  end.

Theorem budget_only_refuses :
  catches = false -> forall n s p r s1, eval n s p = Some (r, s1) -> run join rule s p r s1.
Proof.
  intros C. induction n as [|n IH]; intros s p r s1 E; simpl in E; [discriminate |].
  destruct p as [r0 | q k | f v k | p body k | body k].
  - inversion E; subst. constructor.
  - destruct q as [f | q | | l | l | l | c |];
      try (destruct (reading s _) as [[r0 s0]|] eqn:e; [eapply run_ask; [constructor; eauto | eauto] | discriminate]).
    destruct (in_dec Nat.eq_dec q (open s)) as [i|i].
    + eapply run_ask; [apply asked_cycle; auto | eauto].
    + destruct (eval n (opened q s) (rule q)) as [[r0 s0]|] eqn:e; [| discriminate].
      eapply run_ask; [apply asked_ruled; eauto | eauto].
  - destruct (tell_fact join s f v) as [s0|] eqn:e.
    + eapply run_tell; eauto.
    + eapply run_tell_refused; eauto.
  - destruct (enter p s) as [s0|] eqn:e.
    + destruct (eval n s0 body) as [[r0 s2]|] eqn:e2; [| discriminate].
      eapply run_put; eauto.
    + eapply run_put_refused; eauto.
  - destruct (eval n s body) as [[r0 s2]|] eqn:e2.
    + eapply run_attempt; eauto.
    + rewrite C in E. discriminate.
Qed.

Theorem more_budget_same_answer :
  catches = false -> forall n m s p o, n <= m -> eval n s p = Some o -> eval m s p = Some o.
Proof.
  intros C. induction n as [|n IH]; intros m s p o L E; simpl in E; [discriminate |].
  destruct m as [|m]; [lia |]. simpl. assert (L' : n <= m) by lia.
  destruct p as [r0 | q k | f v k | p body k | body k]; auto.
  - destruct q as [f | q | | l | l | l | c |];
      try (destruct (reading s _) as [[r0 s0]|]; [apply IH; auto | discriminate]).
    destruct (in_dec Nat.eq_dec q (open s)); [apply IH; auto |].
    destruct (eval n (opened q s) (rule q)) as [[r0 s0]|] eqn:e; [| discriminate].
    rewrite (IH m _ _ _ L' e). apply IH; auto.
  - destruct (tell_fact join s f v); apply IH; auto.
  - destruct (enter p s) as [s0|]; [| apply IH; auto].
    destruct (eval n s0 body) as [[r0 s2]|] eqn:e; [| discriminate].
    rewrite (IH m _ _ _ L' e). apply IH; auto.
  - destruct (eval n s body) as [[r0 s2]|] eqn:e.
    + rewrite (IH m _ _ _ L' e). apply IH; auto.
    + rewrite C in E. discriminate.
Qed.

Theorem every_answer_has_a_budget :
  catches = false -> forall s p r s1, run join rule s p r s1 -> exists n, eval n s p = Some (r, s1).
Proof.
  intros C.
  apply (run_mut join rule
    (fun s p r s1 _ => exists n, eval n s p = Some (r, s1))
    (fun s q r s1 _ => forall k r2 s2 m, eval m s1 (k r) = Some (r2, s2) -> exists n, eval n s (Ask q k) = Some (r2, s2)));
    intros.
  - exists 1. auto.
  - destruct H0 as [m E]. eapply H; eauto.
  - destruct H as [m E]. exists (S m). simpl. rewrite e. auto.
  - destruct H as [m E]. exists (S m). simpl. rewrite e. auto.
  - destruct H as [m1 E1], H0 as [m2 E2]. exists (S (m1 + m2)). simpl. rewrite e.
    rewrite (more_budget_same_answer C m1 (m1 + m2) _ _ _ ltac:(lia) E1).
    apply (more_budget_same_answer C m2); [lia | auto].
  - destruct H as [m E]. exists (S m). simpl. rewrite e. auto.
  - destruct H as [m1 E1], H0 as [m2 E2]. exists (S (m1 + m2)). simpl.
    rewrite (more_budget_same_answer C m1 (m1 + m2) _ _ _ ltac:(lia) E1).
    apply (more_budget_same_answer C m2); [lia | auto].
  - exists (S m). destruct q; simpl in *; try discriminate; inversion e; subst; auto.
  - destruct H as [m1 E1]. exists (S (m1 + m)). simpl.
    destruct (in_dec Nat.eq_dec q (open s)) as [i|i]; [contradiction |].
    rewrite (more_budget_same_answer C m1 (m1 + m) _ _ _ ltac:(lia) E1).
    apply (more_budget_same_answer C m); [lia | auto].
  - exists (S m). simpl. destruct (in_dec Nat.eq_dec q (open s)) as [_|n]; [auto | contradiction].
Qed.

End Budget.

(* A question asked inside an attempt, with too little budget to answer:
   where running out is caught, the program goes on to another answer. *)
Definition tries_question : prog :=
  Attempt (Ask (Ruled 0) Ret) (fun r => match r with Ok _ => Ret r | _ => Ret (Ok 7) end).

Theorem caught_bound_changes_an_answer :
  eval (fun _ _ => None) (fun _ => Ret (Ok 0)) true 2 (State [] 0 [] [] []) tries_question = Some (Ok 7, State [] 0 [] [] []) /\
  run (fun _ _ => None) (fun _ => Ret (Ok 0)) (State [] 0 [] [] []) tries_question (Ok 0) (State [] 0 [] [] []).
Proof.
  split; [reflexivity |].
  eapply run_attempt.
  - eapply run_ask; [| constructor].
    replace (State [] 0 [] [] []) with (settle (State [] 0 [] [] []) (closed (State [] 0 [] [] []) (opened 0 (State [] 0 [] [] []))) (Ok 0))
      by reflexivity.
    apply asked_ruled; [simpl; tauto | constructor].
  - constructor.
Qed.
