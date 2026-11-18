(* A limit only refuses, over the design, waking and choosing included.

   The engine runs with a budget: one unit spent at each step of a
   program, an attempt's body, a frame's choosing, a question, a round, a
   check and a wake. Running out is the stop `Bounded`, which no rule sees
   and which passes through every continuation, attempt and extent.

   `budget_only_refuses`: whatever the evaluator with a budget gives that
   is not running out is what the design's run gives. So an answer given
   within a budget is the answer of the run with none, and running out is
   never an answer. Checks woken are run in the order they were kept, and
   a frame chooses by `next_item`: what the design runs.
   `caught_bound_changes_an_answer`: an attempt that took running out as a
   refusal would change an answer. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
Import ListNotations.

(* Waking asks whether a check is still kept, so checks are compared. *)
Definition binding_eq_dec (a b : binding) : {a = b} + {a <> b}.
Proof. repeat decide equality. Defined.
Definition pending_eq_dec (a b : pending) : {a = b} + {a <> b}.
Proof. pose proof binding_eq_dec. repeat decide equality. Defined.

Inductive task := TRun (p : prog) | TTried (body : prog) | TLabels | TAsk (q : question)
                | TRounds (q : nat) (a : option nat) | TCheck (q : nat) (us : list nat) (a : nat)
                | TWake (cs : list pending).

Section Budget.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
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
          if asked_now declare q then
            match go n (TAsk q) s with
            | Some (Gives r, s1) => go n (TRun (k r)) s1
            | Some (Stops x, s1) => Some (Stops x, s1)
            | None => None
            end
          else go n (TRun (k (Refused not_yet))) (with_place s (advance (place s)))
      | TRun (Tell f v k) =>
          match told improve cells_of s f v with
          | None => Some (Stops (Conflict (fact_code f) v (place s)), s)
          | Some s1 =>
              match go n (TWake (woken s1 (fact_code f))) s1 with
              | Some (Gives (Ok 0), s2) => go n (TRun k) s2
              | Some (Gives _, _) => None
              | Some (Stops x, s2) => Some (Stops x, s2)
              | None => None
              end
          end
      | TRun (Check q us a k) =>
          if Nat.eqb (stage (declare q)) 0 then
            match go n (TCheck q us a) s with
            | Some (Gives (Ok 0), s1) => go n (TRun k) s1
            | Some (Gives _, _) => None
            | Some (Stops x, s1) => Some (Stops x, s1)
            | None => None
            end
          else go n (TRun k) (keep (with_place s (advance (place s))) (Pending q a None (scope s) (forces s) (open s) us (place s)))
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
          match go n (TTried body) s with
          | Some (Gives (Ok v), s1) =>
              match go n (TWake (committed declare s s1)) s1 with
              | Some (Gives (Ok 0), s2) => go n (TRun (k (Ok v))) s2
              | Some (Gives _, _) => None
              | Some (Stops x, s2) => Some (Stops x, s2)
              | None => None
              end
          | Some (Gives (Refused d), s1) => go n (TRun (k (Refused d))) (undo s s1)
          | Some (Stops (Conflict _ _ _), s1) => go n (TRun (k (Refused conflicted))) (undo s s1)
          | Some (Stops Bounded, s1) =>
              if catches then go n (TRun (k (Refused 0))) (undo s s1) else Some (Stops Bounded, undo s s1)
          | Some (Stops x, s1) => Some (Stops x, undo s s1)
          | None => None
          end
      | TTried body =>
          if staged declare s then
            match go n (TRun body) s with
            | Some (Gives (Refused d), s1) =>
                match waits_outside s1 (waiting s1) with
                | None => Some (Gives (Refused d), s1)
                | Some f => Some (Stops (Waits f), s1)
                end
            | r => r
            end
          else
            match go n (TRun body) (framed s) with
            | Some (Gives (Ok v), s1) =>
                match go n TLabels s1 with
                | Some (Gives _, s2) => Some (Gives (Ok v), rejoined s s2)
                | Some (Stops x, s2) => Some (Stops x, rejoined s s2)
                | None => None
                end
            | Some (Gives (Refused d), s1) =>
                match waits_outside s1 (waiting s1) with
                | None => Some (Gives (Refused d), rejoined s s1)
                | Some f => Some (Stops (Waits f), rejoined s s1)
                end
            | Some (Stops x, s1) => Some (Stops x, rejoined s s1)
            | None => None
            end
      | TLabels =>
          match waiting s with
          | [] => Some (Gives (Ok 0), s)
          | _ =>
              match blocked declare s with
              | Some f => Some (Stops (Waits f), s)
              | None =>
                  match waits_outside s (waiting s), next_item declare (waiting s) with
                  | None, Some c =>
                      match go n (TCheck (of_question c) (of_uses c) (told_answer c)) (rescope s c) with
                      | Some (Gives (Ok 0), s1) => go n TLabels (back s s1)
                      | Some (Gives _, _) => None
                      | Some (Stops x, s1) => Some (Stops x, back s s1)
                      | None => None
                      end
                  | _, _ => None
                  end
              end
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
                      match (if refused r then kept_inside (0 :: place s) (key_of q v) (open s) (waiting s1) else None) with
                      | Some c => Some (Stops (Waits c), undo s (closed s s1))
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
          match go n (TRun (rule q)) (opened (key_of q (scope s)) a s) with
          | Some (Gives (Ok v), s1) =>
              match a with
              | Some x =>
                  match join_of (declare q) x v with
                  | Some y =>
                      if Nat.eqb y x then Some (Gives (Ok v), s1)
                      else match kept_inside (0 :: place s) (key_of q (scope s)) (open s) (waiting s1) with
                           | Some c => Some (Stops (Waits c), s1)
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
          | Some (Gives r, s1) =>
              if agrees declare q a r then Some (Gives (Ok 0), s1) else Some (Stops (Conflict q a (place s)), s1)
          | Some (Stops (Waits f), _) =>
              Some (Gives (Ok 0), keep (with_place s (advance (place s))) (Pending q a (Some f) (scope s) (forces s) (open s) us (place s)))
          | Some (Stops x, s1) => Some (Stops x, s1)
          | None => None
          end
      | TWake [] => Some (Gives (Ok 0), s)
      | TWake (c :: cs) =>
          if in_dec pending_eq_dec c (waiting s) then
            if Nat.eqb (item_stage declare c) 0 then
              match go n (TCheck (of_question c) (of_uses c) (told_answer c)) (rescope s c) with
              | Some (Gives (Ok 0), s1) => go n (TWake cs) (back s s1)
              | Some (Gives _, _) => None
              | Some (Stops x, s1) => Some (Stops x, back s s1)
              | None => None
              end
            else go n (TWake cs) (readied s c)
          else go n (TWake cs) s
      end
  end.

Definition holds (t : task) (s : state) (o : outcome) (s1 : state) : Prop :=
  match t with
  | TRun p => run improve final cells_of rule declare s p o s1
  | TTried body => tried improve final cells_of rule declare s body o s1
  | TLabels => labels improve final cells_of rule declare s o s1
  | TAsk q => asked improve final cells_of rule declare s q o s1
  | TRounds q a => rounds improve final cells_of rule declare s q a o s1
  | TCheck q us a => checked improve final cells_of rule declare s q us a o s1
  | TWake cs => wake improve final cells_of rule declare s cs o s1
  end.

(* What the budget gives that is not running out is what the design gives. *)
Theorem budget_only_refuses :
  catches = false -> forall n t s o s1, go n t s = Some (o, s1) -> o <> Stops Bounded -> holds t s o s1.
Proof.
  intros C. induction n as [|n IH]; intros t s o s1 E B; simpl in E.
  - inversion E; subst. contradiction.
  - destruct t as [p | body | | q | q a | q us a | cs]; simpl.
    + destruct p as [r | q k | f v k | q us a k | p body k | body k].
      * inversion E; subst. constructor.
      * destruct (asked_now declare q) eqn:Nw.
        -- destruct (go n (TAsk q) s) as [[[r|x] s2]|] eqn:e; try discriminate.
           ++ eapply run_ask; [exact Nw | apply (IH _ _ _ _ e); discriminate | apply (IH _ _ _ _ E B)].
           ++ inversion E; subst. apply run_ask_stops; [exact Nw |]. apply (IH _ _ _ _ e). auto.
        -- apply run_ask_not_yet; [exact Nw | apply (IH _ _ _ _ E B)].
      * destruct (told improve cells_of s f v) as [s2|] eqn:t.
        -- destruct (go n (TWake (woken s2 (fact_code f))) s2) as [[[[[|w]|d]|x] s3]|] eqn:e; try discriminate.
           ++ eapply run_tell; [exact t | apply (IH _ _ _ _ e); discriminate | apply (IH _ _ _ _ E B)].
           ++ inversion E; subst. eapply run_tell_wake_stops; [exact t | apply (IH _ _ _ _ e); auto].
        -- inversion E; subst. apply run_tell_refused; exact t.
      * destruct (Nat.eqb (stage (declare q)) 0) eqn:St.
        -- apply Nat.eqb_eq in St.
           destruct (go n (TCheck q us a) s) as [[[[[|w]|d]|x] s2]|] eqn:e; try discriminate.
           ++ eapply run_check; [exact St | apply (IH _ _ _ _ e); discriminate | apply (IH _ _ _ _ E B)].
           ++ inversion E; subst. apply run_check_stops; [exact St |]. apply (IH _ _ _ _ e). auto.
        -- apply Nat.eqb_neq in St. apply run_check_later; [lia | apply (IH _ _ _ _ E B)].
      * destruct (enter p s) as [s0|] eqn:t.
        -- destruct (go n (TRun body) s0) as [[[r|x] s2]|] eqn:e; try discriminate.
           ++ eapply run_put; eauto; [apply (IH _ _ _ _ e); discriminate | apply (IH _ _ _ _ E B)].
           ++ inversion E; subst. eapply run_put_stops; eauto. apply (IH _ _ _ _ e). auto.
        -- eapply run_put_refused; eauto. apply (IH _ _ _ _ E B).
      * destruct (go n (TTried body) s) as [[[[w|d]|x] s2]|] eqn:e2; try discriminate.
        -- destruct (go n (TWake (committed declare s s2)) s2) as [[[[[|u]|d]|x] s3]|] eqn:e3; try discriminate.
           ++ eapply run_attempt_ok; [apply (IH _ _ _ _ e2); discriminate | apply (IH _ _ _ _ e3); discriminate | apply (IH _ _ _ _ E B)].
           ++ inversion E; subst. eapply run_attempt_wake_stops; [apply (IH _ _ _ _ e2); discriminate | apply (IH _ _ _ _ e3); auto].
        -- eapply run_attempt_refused; [apply (IH _ _ _ _ e2); discriminate | apply (IH _ _ _ _ E B)].
        -- destruct x as [f| |a b p].
           ++ inversion E; subst. apply run_attempt_stops; [apply (IH _ _ _ _ e2); discriminate | intros a b p e; discriminate].
           ++ rewrite C in E. inversion E; subst. contradiction.
           ++ eapply run_attempt_conflict; [apply (IH _ _ _ _ e2); discriminate | apply (IH _ _ _ _ E B)].
    + destruct (staged declare s) eqn:Sg.
      * destruct (go n (TRun body) s) as [[[[v|d]|x] s2]|] eqn:e; try discriminate.
        -- inversion E; subst. apply tried_trial; [exact Sg | apply (IH _ _ _ _ e); discriminate | intros d' x; discriminate].
        -- destruct (waits_outside s2 (waiting s2)) as [f|] eqn:Wo; inversion E; subst.
           ++ eapply tried_trial_unsettled; [exact Sg | apply (IH _ _ _ _ e); discriminate | exact Wo].
           ++ eapply tried_trial_refused; [exact Sg | apply (IH _ _ _ _ e); discriminate | exact Wo].
        -- inversion E; subst. apply tried_trial; [exact Sg | apply (IH _ _ _ _ e); auto | intros d' x'; discriminate].
      * destruct (go n (TRun body) (framed s)) as [[[[v|d]|x] s2]|] eqn:e; try discriminate.
        -- destruct (go n TLabels s2) as [[[r|x] s3]|] eqn:e3; try discriminate.
           ++ inversion E; subst.
              change (Gives (Ok v)) with (match Gives r with Gives _ => Gives (Ok v) | Stops t => Stops t end).
              eapply tried_frame; [exact Sg | apply (IH _ _ _ _ e); discriminate | apply (IH _ _ _ _ e3); discriminate].
           ++ inversion E; subst.
              change (Stops x) with (match Stops x with Gives _ => Gives (Ok v) | Stops t => Stops t end).
              eapply tried_frame; [exact Sg | apply (IH _ _ _ _ e); discriminate | apply (IH _ _ _ _ e3); auto].
        -- destruct (waits_outside s2 (waiting s2)) as [f|] eqn:Wo; inversion E; subst.
           ++ eapply tried_frame_unsettled; [exact Sg | apply (IH _ _ _ _ e); discriminate | exact Wo].
           ++ eapply tried_frame_refused; [exact Sg | apply (IH _ _ _ _ e); discriminate | exact Wo].
        -- inversion E; subst. apply tried_frame_stops; [exact Sg | apply (IH _ _ _ _ e); auto].
    + destruct (waiting s) as [|c0 cs0] eqn:W.
      * inversion E; subst. apply labels_done; exact W.
      * rewrite <- W in E. destruct (blocked declare s) as [f|] eqn:Bl.
        -- inversion E; subst. apply labels_waits; exact Bl.
        -- destruct (waits_outside s (waiting s)) as [f|] eqn:Wo; [discriminate |].
           destruct (next_item declare (waiting s)) as [c|] eqn:Nx; [| discriminate].
           destruct (go n (TCheck (of_question c) (of_uses c) (told_answer c)) (rescope s c)) as [[[[[|w]|d]|x] s2]|] eqn:e;
             try discriminate.
           ++ eapply labels_next; [exact Wo | exact Nx | apply (IH _ _ _ _ e); discriminate | apply (IH _ _ _ _ E B)].
           ++ inversion E; subst. eapply labels_stops; [exact Wo | exact Nx | apply (IH _ _ _ _ e); auto].
    + destruct q as [f v | f | q us | | l | l | l | c |]; try (apply asked_here; exact E).
      destruct (view_of (scope s) us) as [v|] eqn:V; [| inversion E; subst; apply asked_no_view; auto].
      destruct (find (open s) (key_of q v)) as [[x|]|] eqn:o0.
      * inversion E; subst. eapply asked_cycle; eauto.
      * inversion E; subst. eapply asked_cycle_refused; eauto.
      * destruct (go n (TRounds q (assumed (declare q))) (viewed s v)) as [[[r|x] s2]|] eqn:e; try discriminate.
        -- destruct (refused r) eqn:Rf.
           ++ destruct (kept_inside (0 :: place s) (key_of q v) (open s) (waiting s2)) as [c|] eqn:Kc.
              ** inversion E; subst. destruct r as [|d]; [discriminate |].
                 eapply asked_ruled_unsettled; eauto. apply (IH _ _ _ _ e). discriminate.
              ** inversion E; subst.
                 replace (undo s (closed s s2)) with (if refused r then undo s (closed s s2) else closed s s2) by (rewrite Rf; reflexivity).
                 eapply asked_ruled; [eauto | auto | apply (IH _ _ _ _ e); discriminate | intros _; exact Kc].
           ++ inversion E; subst.
              replace (closed s s2) with (if refused r then undo s (closed s s2) else closed s s2) by (rewrite Rf; reflexivity).
              eapply asked_ruled; [eauto | auto | apply (IH _ _ _ _ e); discriminate | intros e'; congruence].
        -- inversion E; subst. eapply asked_ruled_stops; eauto. apply (IH _ _ _ _ e). auto.
    + destruct (go n (TRun (rule q)) (opened (key_of q (scope s)) a s)) as [[[[v|d]|x] s2]|] eqn:e; try discriminate.
      * destruct a as [x|].
        -- destruct (join_of (declare q) x v) as [y|] eqn:j; [| discriminate].
           destruct (Nat.eqb y x) eqn:yx.
           ++ inversion E; subst. apply Nat.eqb_eq in yx. subst. apply rounds_found; [apply (IH _ _ _ _ e); discriminate | auto].
           ++ apply Nat.eqb_neq in yx. destruct (kept_inside (0 :: place s) (key_of q (scope s)) (open s) (waiting s2)) as [c|] eqn:Kc.
              ** inversion E; subst. eapply rounds_unsettled; [apply (IH _ _ _ _ e); discriminate | eauto | auto | exact Kc].
              ** eapply rounds_again; [apply (IH _ _ _ _ e); discriminate | eauto | auto | exact Kc | apply (IH _ _ _ _ E B)].
        -- inversion E; subst. apply rounds_found; [apply (IH _ _ _ _ e); discriminate | auto].
      * inversion E; subst. apply rounds_found; [apply (IH _ _ _ _ e); discriminate | destruct a; auto].
      * inversion E; subst. apply rounds_stops. apply (IH _ _ _ _ e). auto.
    + destruct (go n (TAsk (Ruled q us)) s) as [[[r|[f| |a' b p]] s2]|] eqn:e; try discriminate.
      * destruct (agrees declare q a r) eqn:Ag; inversion E; subst.
        -- eapply checked_now; [apply (IH _ _ _ _ e); discriminate | exact Ag].
        -- eapply checked_fails; [apply (IH _ _ _ _ e); discriminate | exact Ag].
      * inversion E; subst. eapply checked_kept. apply (IH _ _ _ _ e). discriminate.
      * inversion E; subst. contradiction.
      * inversion E; subst. apply checked_stops; [apply (IH _ _ _ _ e); auto | intros f' x; discriminate].
    + destruct cs as [|c cs].
      * inversion E; subst. apply wake_none.
      * destruct (in_dec pending_eq_dec c (waiting s)) as [I|I].
        -- destruct (Nat.eqb (item_stage declare c) 0) eqn:St.
           ++ apply Nat.eqb_eq in St.
              destruct (go n (TCheck (of_question c) (of_uses c) (told_answer c)) (rescope s c)) as [[[[[|v]|d]|x] s2]|] eqn:e;
                try discriminate.
              ** eapply wake_some; [exact I | exact St | apply (IH _ _ _ _ e); discriminate | apply (IH _ _ _ _ E B)].
              ** inversion E; subst. eapply wake_stops; [exact I | exact St | apply (IH _ _ _ _ e); auto].
           ++ apply Nat.eqb_neq in St. apply wake_ready; [exact I | lia | apply (IH _ _ _ _ E B)].
        -- apply wake_gone; [exact I | apply (IH _ _ _ _ E B)].
Qed.

End Budget.

(* An attempt that takes back running out and goes on to a fallback: with
   too little budget the program answers 7, where the design, with no
   budget, answers 0. *)
Definition tries_question : prog :=
  Attempt (Ask (Ruled 0 []) Ret) (fun r => match r with Ok _ => Ret r | _ => Ret (Ok 7) end).

Definition answers_zero : nat -> prog := fun _ => Ret (Ok 0).
Definition plain : nat -> declared :=
  fun _ => Declared One (fun a b => if Nat.eqb a b then Some a else None) (fun _ => true) None 0.

Theorem caught_bound_changes_an_answer :
  (exists s', go (fun _ _ _ => None) (fun _ _ => true) (fun _ => []) answers_zero plain true 3 (TRun tries_question) at_start
                = Some (Gives (Ok 7), s')) /\
  exists s', run (fun _ _ _ => None) (fun _ _ => true) (fun _ => []) answers_zero plain at_start tries_question (Gives (Ok 0)) s'.
Proof.
  split; [eexists; reflexivity |].
  set (s0 := framed at_start).
  assert (Rd : rounds (fun _ _ _ => None) (fun _ _ => true) (fun _ => []) answers_zero plain (viewed s0 []) 0
                  (assumed (plain 0)) (Gives (Ok 0)) (opened (key_of 0 []) None (viewed s0 [])))
    by (apply rounds_found; [constructor | simpl; auto]).
  pose proof (asked_ruled _ _ _ _ _ s0 0 [] [] (Ok 0) _ eq_refl eq_refl Rd ltac:(simpl; intros e; discriminate)) as Q. simpl in Q.
  assert (Tr : tried (fun _ _ _ => None) (fun _ _ => true) (fun _ => []) answers_zero plain at_start
                  (Ask (Ruled 0 []) Ret) (Gives (Ok 0)) (rejoined at_start (closed s0 (opened (key_of 0 []) None (viewed s0 []))))).
  { change (Gives (Ok 0)) with (match Gives (Ok 0) with Gives _ => Gives (Ok 0) | Stops t => Stops t end).
    eapply tried_frame; [reflexivity | eapply run_ask; [reflexivity | exact Q | constructor] | apply labels_done; reflexivity]. }
  eexists. eapply run_attempt_ok; [exact Tr | apply wake_none | constructor].
Qed.
