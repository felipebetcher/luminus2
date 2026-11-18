(* A limit only refuses, over the design, waking included.

   The engine runs with a budget: one unit spent at each step of a
   program, a question, a round, a check and a wake. Running out is the
   stop `Bounded`, which no rule sees and which passes through every
   continuation, attempt and extent.

   `budget_only_refuses`: whatever the evaluator with a budget gives that
   is not running out is what the design's run gives. So an answer given
   within a budget is the answer of the run with none, and running out is
   never an answer. Checks woken are run in the order they were kept: one
   of the orders the design allows. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
Import ListNotations.


Inductive task := TRun (p : prog) | TAsk (q : question) | TRounds (q : nat) (a : option nat)
                | TCheck (q : nat) (us : list nat) (a : nat) | TWake (cs : list pending).

Section Budget.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable rule : (nat -> option nat) -> nat -> prog.
Variable declare : nat -> declared.
(* Whether an attempt takes back running out as a refusal and goes on:
   the design says no; the switch is here to show why. *)
Variable catches : bool.

Definition bounded (s : state) := Some (Stops Bounded, s).

Fixpoint go (n : nat) (t : task) (s : state) {struct n} : option (outcome * state) :=
  match n with
  | 0 => bounded s
  | S n =>
      match t with
      | TRun (Ret r) => Some (Gives r, s)
      | TRun (Ask q k) =>
          match go n (TAsk q) s with
          | Some (Gives r, s1) => go n (TRun (k r)) s1
          | Some (Stops x, s1) => Some (Stops x, s1)
          | None => None
          end
      | TRun (Tell f v k) =>
          if may_tell s f then
          match tell_fact improve s (fact_code f) v with
          | None => Some (Stops (Conflict tell_refused), s)
          | Some s1 =>
              match go n (TWake (woken s1 (fact_code f))) s1 with
              | Some (Gives (Ok 0), s2) => go n (TRun k) s2
              | Some (Gives (Ok _), _) => None
              | Some (Gives (Refused d), s2) => Some (Stops (Conflict d), s2)
              | Some (Stops _, s2) => bounded s2
              | None => None
              end
          end
          else Some (Stops (Conflict not_its_block), s)
      | TRun (Check q us a k) =>
          match go n (TCheck q us a) s with
          | Some (Gives (Ok 0), s1) => go n (TRun k) s1
          | Some (Gives (Ok _), _) => None
          | Some (Gives (Refused d), s1) => Some (Stops (Conflict d), s1)
          | Some (Stops x, s1) => Some (Stops x, s1)
          | None => None
          end
      | TRun (Put p body k) =>
          match enter p s with
          | None => go n (TRun (k (Refused put_refused))) s
          | Some s0 =>
              match go n (TRun body) s0 with
              | Some (Gives r, s1) => go n (TRun (k r)) (restore s s1)
              | Some (Stops x, s1) => Some (Stops x, restore s s1)
              | None => None
              end
          end
      | TRun (Attempt body k) =>
          match go n (TRun body) (set_aside s) with
          | Some (Gives r, s1) =>
              match waiting s1, r with
              | c :: _, _ => Some (Stops (Waits (on c)), undo s (rejoined s s1))
              | [], Ok v =>
                  match go n (TWake (waiting s)) (rejoined s s1) with
                  | Some (Gives (Ok 0), s2) => go n (TRun (k (Ok v))) s2
                  | Some (Gives (Ok _), _) => None
                  | Some (Gives (Refused d), s2) => Some (Stops (Conflict d), s2)
                  | Some (Stops _, s2) => bounded s2
                  | None => None
                  end
              | [], Refused d => go n (TRun (k (Refused d))) (undo s (rejoined s s1))
              end
          | Some (Stops (Conflict d), s1) => go n (TRun (k (Refused d))) (undo s (rejoined s s1))
          | Some (Stops Bounded, s1) =>
              if catches then go n (TRun (k (Refused 0))) (undo s (rejoined s s1)) else Some (Stops Bounded, undo s (rejoined s s1))
          | Some (Stops x, s1) => Some (Stops x, undo s (rejoined s s1))
          | None => None
          end
      | TAsk (Ruled q us) =>
          match view_of (scope s) us with
          | None => Some (Gives (Refused no_entry), with_place s (advance (place s)))
          | Some v =>
              match find (open s) (key_of q v) with
              | Some (Some a) => Some (Gives (Ok a), with_place s (advance (place s)))
              | Some None => Some (Gives (Refused asks_itself), with_place s (advance (place s)))
              | None =>
                  match go n (TRounds q (assumed (declare q))) (viewed s v) with
                  | Some (Gives r, s1) =>
                      match (if refused r then kept_inside (key_of q v) (open s) (waiting s1) else None) with
                      | Some c => Some (Stops (Waits (on c)), undo s (closed s s1))
                      | None =>
                          Some (Gives (match r with Ok w => if passes (declare q) w then Ok w else Refused not_passed | _ => r end),
                                if refused r then undo s (closed s s1) else closed s s1)
                      end
                  | Some (Stops x, s1) => Some (Stops x, undo s (closed s s1))
                  | None => None
                  end
              end
          end
      | TAsk q => reading improve final s q
      | TRounds q a =>
          match go n (TRun (rule (sealed_facts final s) q)) (opened (key_of q (scope s)) a s) with
          | Some (Gives (Ok v), s1) =>
              match a with
              | Some x =>
                  match join_of (declare q) x v with
                  | Some y =>
                      if Nat.eqb y x then Some (Gives (Ok v), s1)
                      else match kept_inside (key_of q (scope s)) (open s) (waiting s1) with
                           | Some c => Some (Stops (Waits (on c)), s1)
                           | None => go n (TRounds q (Some y)) s
                           end
                  | None => None
                  end
              | None => Some (Gives (Ok v), s1)
              end
          | Some (Gives r, s1) => Some (Gives r, s1)
          | Some (Stops x, s1) => Some (Stops x, s1)
          | None => None
          end
      | TCheck q us a =>
          match go n (TAsk (Ruled q us)) s with
          | Some (Gives (Ok b), s1) =>
              Some (Gives (if (match join_of (declare q) b a with Some c => Nat.eqb c b | None => false end)
                           then Ok 0 else Refused check_failed), s1)
          | Some (Gives (Refused d), s1) => Some (Gives (Refused d), s1)
          | Some (Stops (Waits f), _) => Some (Gives (Ok 0), keep (with_place s (advance (place s))) (Pending q a f (scope s) (forces s) (open s) us (place s)))
          | Some (Stops (Conflict d), s1) => Some (Gives (Refused d), s1)
          | Some (Stops Bounded, s1) => Some (Stops Bounded, s1)
          | None => None
          end
      | TWake [] => Some (Gives (Ok 0), s)
      | TWake (c :: cs) =>
          match go n (TCheck (of_question c) (of_uses c) (told_answer c)) (rescope s c) with
          | Some (Gives (Ok 0), s1) => go n (TWake cs) (back s s1)
          | Some (Gives (Ok _), _) => None
          | Some (Gives (Refused d), s1) =>
              match go n (TWake cs) (back s s1) with
              | Some (o, s2) => Some (worse d o, s2)
              | None => None
              end
          | Some (Stops _, s1) => bounded s1
          | None => None
          end
      end
  end.

Definition holds (t : task) (s : state) (o : outcome) (s1 : state) : Prop :=
  match t with
  | TRun p => run improve final rule declare s p o s1
  | TAsk q => asked improve final rule declare s q o s1
  | TRounds q a => rounds improve final rule declare s q a o s1
  | TCheck q us a => checked improve final rule declare s q us a o s1
  | TWake cs => wake improve final rule declare s cs o s1
  end.

(* What the budget gives that is not running out is what the design gives. *)
Theorem budget_only_refuses :
  catches = false -> forall n t s o s1, go n t s = Some (o, s1) -> o <> Stops Bounded -> holds t s o s1.
Proof.
  intros C. induction n as [|n IH]; intros t s o s1 E B; simpl in E.
  - inversion E; subst. contradiction.
  - destruct t as [p | q | q a | q us a | cs]; simpl.
    + destruct p as [r | q k | f v k | q us a k | p body k | body k].
      * inversion E; subst. constructor.
      * destruct (go n (TAsk q) s) as [[[r|x] s2]|] eqn:e; try discriminate.
        -- eapply run_ask; [apply (IH _ _ _ _ e); discriminate | apply (IH _ _ _ _ E B)].
        -- inversion E; subst. apply run_ask_stops. apply (IH _ _ _ _ e). auto.
      * destruct (may_tell s f) eqn:M; [| inversion E; subst; apply run_tell_not_its_block; auto].
        destruct (tell_fact improve s (fact_code f) v) as [s2|] eqn:t.
        -- destruct (go n (TWake (woken s2 (fact_code f))) s2) as [[[[[|w]|d]|x] s3]|] eqn:e; try discriminate.
           ++ eapply run_tell; eauto; [apply (IH _ _ _ _ e); discriminate | apply (IH _ _ _ _ E B)].
           ++ inversion E; subst. eapply run_tell_wakes_refused; [eauto | eauto | apply (IH _ _ _ _ e); discriminate].
           ++ inversion E; subst. contradiction.
        -- inversion E; subst. eapply run_tell_refused; eauto.
      * destruct (go n (TCheck q us a) s) as [[[[[|w]|d]|x] s2]|] eqn:e; try discriminate.
        -- eapply run_check; [apply (IH _ _ _ _ e); discriminate | apply (IH _ _ _ _ E B)].
        -- inversion E; subst. eapply run_check_refused. apply (IH _ _ _ _ e); discriminate.
        -- inversion E; subst. apply run_check_stops. apply (IH _ _ _ _ e). auto.
      * destruct (enter p s) as [s0|] eqn:t.
        -- destruct (go n (TRun body) s0) as [[[r|x] s2]|] eqn:e; try discriminate.
           ++ eapply run_put; eauto; [apply (IH _ _ _ _ e); discriminate | apply (IH _ _ _ _ E B)].
           ++ inversion E; subst. eapply run_put_stops; eauto. apply (IH _ _ _ _ e). auto.
        -- eapply run_put_refused; eauto. apply (IH _ _ _ _ E B).
      * destruct (go n (TRun body) (set_aside s)) as [[[w|x] s2]|] eqn:e2; try discriminate.
        -- destruct (waiting s2) as [|c cs] eqn:W2.
           ++ destruct w as [w|d].
              ** destruct (go n (TWake (waiting s)) (rejoined s s2)) as [[[[[|u]|d]|x] s3]|] eqn:e3; try discriminate.
                 --- eapply run_attempt_ok; [apply (IH _ _ _ _ e2); discriminate | exact W2 | apply (IH _ _ _ _ e3); discriminate | apply (IH _ _ _ _ E B)].
                 --- inversion E; subst. eapply run_attempt_wakes_conflict; [apply (IH _ _ _ _ e2); discriminate | exact W2 | apply (IH _ _ _ _ e3); discriminate].
                 --- inversion E; subst. contradiction.
              ** eapply run_attempt_refused; [apply (IH _ _ _ _ e2); discriminate | exact W2 | apply (IH _ _ _ _ E B)].
           ++ inversion E; subst. eapply run_attempt_unsettled; [apply (IH _ _ _ _ e2); discriminate | exact W2].
        -- destruct x as [f| |d].
           ++ inversion E; subst. apply run_attempt_stops; [apply (IH _ _ _ _ e2); discriminate | intros d e; discriminate].
           ++ rewrite C in E. inversion E; subst. contradiction.
           ++ eapply run_attempt_conflict; [apply (IH _ _ _ _ e2); discriminate | apply (IH _ _ _ _ E B)].
    + destruct q as [f v | f | q us | | l | l | l | c |]; try (apply asked_here; exact E).
      destruct (view_of (scope s) us) as [v|] eqn:V; [| inversion E; subst; apply asked_no_view; auto].
      destruct (find (open s) (key_of q v)) as [[x|]|] eqn:o0.
      * inversion E; subst. eapply asked_cycle; eauto.
      * inversion E; subst. eapply asked_cycle_refused; eauto.
      * destruct (go n (TRounds q (assumed (declare q))) (viewed s v)) as [[[r|x] s2]|] eqn:e; try discriminate.
        -- destruct (refused r) eqn:Rf.
           ++ destruct (kept_inside (key_of q v) (open s) (waiting s2)) as [c|] eqn:Kc.
              ** inversion E; subst. destruct r as [|d]; [discriminate |].
                 eapply asked_ruled_unsettled; eauto. apply (IH _ _ _ _ e). discriminate.
              ** inversion E; subst.
                 replace (undo s (closed s s2)) with (if refused r then undo s (closed s s2) else closed s s2) by (rewrite Rf; reflexivity).
                 eapply asked_ruled; [eauto | auto | apply (IH _ _ _ _ e); discriminate | intros _; exact Kc].
           ++ inversion E; subst.
              replace (closed s s2) with (if refused r then undo s (closed s s2) else closed s s2) by (rewrite Rf; reflexivity).
              eapply asked_ruled; [eauto | auto | apply (IH _ _ _ _ e); discriminate | intros e'; congruence].
        -- inversion E; subst. eapply asked_ruled_stops; eauto. apply (IH _ _ _ _ e). auto.
    + destruct (go n (TRun (rule (sealed_facts final s) q)) (opened (key_of q (scope s)) a s)) as [[[[v|d]|x] s2]|] eqn:e; try discriminate.
      * destruct a as [x|].
        -- destruct (join_of (declare q) x v) as [y|] eqn:j; [| discriminate].
           destruct (Nat.eqb y x) eqn:yx.
           ++ inversion E; subst. apply Nat.eqb_eq in yx. subst. apply rounds_found; [apply (IH _ _ _ _ e); discriminate | auto].
           ++ apply Nat.eqb_neq in yx. destruct (kept_inside (key_of q (scope s)) (open s) (waiting s2)) as [c|] eqn:Kc.
              ** inversion E; subst. eapply rounds_unsettled; [apply (IH _ _ _ _ e); discriminate | eauto | auto | exact Kc].
              ** eapply rounds_again; [apply (IH _ _ _ _ e); discriminate | eauto | auto | exact Kc | apply (IH _ _ _ _ E B)].
        -- inversion E; subst. apply rounds_found; [apply (IH _ _ _ _ e); discriminate | auto].
      * inversion E; subst. apply rounds_found; [apply (IH _ _ _ _ e); discriminate | destruct a; auto].
      * inversion E; subst. apply rounds_stops. apply (IH _ _ _ _ e). auto.
    + destruct (go n (TAsk (Ruled q us)) s) as [[[[b|d]|[f| |d]] s2]|] eqn:e; try discriminate.
      * inversion E; subst. apply checked_now. apply (IH _ _ _ _ e). discriminate.
      * inversion E; subst. apply checked_refused. apply (IH _ _ _ _ e). discriminate.
      * inversion E; subst. eapply checked_kept. apply (IH _ _ _ _ e). discriminate.
      * inversion E; subst. contradiction.
      * inversion E; subst. apply checked_conflict. apply (IH _ _ _ _ e). discriminate.
    + destruct cs as [|c cs].
      * inversion E; subst. apply wake_none.
      * destruct (go n (TCheck (of_question c) (of_uses c) (told_answer c)) (rescope s c)) as [[[[[|v]|d]|x] s2]|] eqn:e; try discriminate.
        -- eapply wake_some; [apply (IH _ _ _ _ e); discriminate | apply (IH _ _ _ _ E B)].
        -- destruct (go n (TWake cs) (back s s2)) as [[o' s3]|] eqn:e2; [| discriminate].
           inversion E; subst. eapply wake_refused; [apply (IH _ _ _ _ e); discriminate |].
           apply (IH _ _ _ _ e2). intros x. subst. simpl in B. contradiction.
        -- inversion E; subst. contradiction.
Qed.

End Budget.

(* An attempt that takes back running out and goes on to a fallback: with
   too little budget the program answers 7, where the design, with no
   budget, answers 0. *)
Definition tries_question : prog :=
  Attempt (Ask (Ruled 0 []) Ret) (fun r => match r with Ok _ => Ret r | _ => Ret (Ok 7) end).

Definition answers_zero : (nat -> option nat) -> nat -> prog := fun _ _ => Ret (Ok 0).
Definition plain : nat -> declared := fun _ => Declared One (fun a b => if Nat.eqb a b then Some a else None) (fun _ => true) None.

Theorem caught_bound_changes_an_answer :
  (exists s', go (fun _ _ _ => None) (fun _ _ => true) answers_zero plain true 3 (TRun tries_question) (State [] [0] [] [] [] [])
                = Some (Gives (Ok 7), s')) /\
  exists s', run (fun _ _ _ => None) (fun _ _ => true) answers_zero plain (State [] [0] [] [] [] []) tries_question (Gives (Ok 0)) s'.
Proof.
  split; [eexists; reflexivity |].
  set (s0 := set_aside (State [] [0] [] [] [] [])).
  assert (Rd : rounds (fun _ _ _ => None) (fun _ _ => true) answers_zero plain (viewed s0 []) 0
                  (assumed (plain 0)) (Gives (Ok 0)) (opened (key_of 0 []) None (viewed s0 [])))
    by (apply rounds_found; [constructor | simpl; auto]).
  pose proof (asked_ruled _ _ _ _ s0 0 [] [] (Ok 0) _ eq_refl eq_refl Rd ltac:(simpl; intros e; discriminate)) as Q. simpl in Q.
  eexists. eapply run_attempt_ok; [eapply run_ask; [exact Q | constructor] | reflexivity | apply wake_none | constructor].
Qed.
