(* What the design keeps only for cost, written from the rest: how many
   variables are open is a chain of questions, each looking at the type at one level and asking
   the next where there is one. It costs a look and a question for each
   level, where `Depth` is one reading, and reads every level, which
   takes away reuse. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
Import ListNotations.

Definition depth_rule (_ : nat -> option nat) (n : nat) : prog :=
  Ask (TypeAt n) (fun r => match r with Refused _ => Ret (Ok n) | Ok _ => Ask (Ruled (S n)) Ret end).

Definition plain : nat -> declared := fun _ => Declared One (fun a b => if Nat.eqb a b then Some a else None) (fun _ => true) None.

Section Depth.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.

Lemma asked_ruled_at s q r s1 out :
  find (open s) q = None -> rounds improve final depth_rule plain s q (assumed (plain q)) (Gives r) s1 ->
  refused r = false -> out = (if refused r then undo s (closed s s1) else closed s s1) ->
  asked improve final depth_rule plain s (Ruled q) (Gives (match r with Ok v => if passes (plain q) v then Ok v else Refused not_passed | _ => r end)) out.
Proof. intros N R F E. subst. apply asked_ruled; auto. intros e. congruence. Qed.

Lemma depth_search m : forall n s,
  length (scope s) = n + m -> (forall x, find (open s) x <> None -> x < n) ->
  asked improve final depth_rule plain s (Ruled n) (Gives (Ok (n + m))) s.
Proof.
  induction m as [|m IH]; intros n s L O.
  - assert (N : find (open s) n = None) by (destruct (find (open s) n) eqn:e; auto; exfalso; specialize (O n); rewrite e in O; specialize (O ltac:(discriminate)); lia).
    change (Gives (Ok (n + 0))) with (Gives (match Ok (n + 0) with Ok v => if passes (plain n) v then Ok v else Refused not_passed | r => r end)).
    apply (asked_ruled_at s n (Ok (n + 0)) (opened n None s)); auto; [| destruct s; reflexivity].
    apply rounds_found; [| simpl; auto].
    eapply run_ask; [apply asked_here; simpl; unfold entry; simpl |].
    + rewrite (proj2 (nth_error_None (scope s) n)) by lia. reflexivity.
    + rewrite Nat.add_0_r. constructor.
  - assert (N : find (open s) n = None) by (destruct (find (open s) n) eqn:e; auto; exfalso; specialize (O n); rewrite e in O; specialize (O ltac:(discriminate)); lia).
    change (Gives (Ok (n + S m))) with (Gives (match Ok (n + S m) with Ok v => if passes (plain n) v then Ok v else Refused not_passed | r => r end)).
    apply (asked_ruled_at s n (Ok (n + S m)) (opened n None s)); auto; [| destruct s; reflexivity].
    apply rounds_found; [| simpl; auto].
    destruct (nth_error (scope s) n) as [b|] eqn:e; [| apply nth_error_None in e; lia].
    eapply run_ask; [apply asked_here; simpl; unfold entry; simpl; rewrite e; reflexivity |].
    eapply run_ask; [| constructor].
    replace (n + S m) with (S n + m) by lia.
    apply IH; simpl; [lia |]. intros x F. destruct (Nat.eqb x n) eqn:y; [apply Nat.eqb_eq in y; lia |].
    specialize (O x F). lia.
Qed.

Theorem depth_by_types s :
  open s = [] -> asked improve final depth_rule plain s (Ruled 0) (Gives (Ok (length (scope s)))) s.
Proof. intros O. apply (depth_search (length (scope s)) 0 s); auto. rewrite O. simpl. tauto. Qed.

End Depth.
