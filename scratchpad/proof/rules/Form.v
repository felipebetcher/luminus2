(* The form of a rule: a function of a question, the node its pattern
   names, and the context.

   Each of the three is forced:
   - the context, as the only way to the world: the record of an answer
     is exactly what it read (Designs.v, `record_is_forced`); whatever
     else a rule read (its parent, its place in the program, the order of
     the listing) would be outside the record, and an answer given again
     where only that differs would be wrong;
   - the question's fields: `fields_are_forced`. What flows down to a
     part is a field of the question asked of it. Carried in the context
     instead, two questions about one node that differ only in it are one
     question, so asking one inside the other is taken for a cycle;
   - the kinds the pattern names: `pattern_reaches_the_kind`. A feature
     whose kind stands at one position of a subject is confined for that
     subject only by a pattern that names that position (Features.v).
     So a pattern names the kinds at every position where a feature may
     bring its own: the subject, the part it uses, the right of two.

   Nothing more is needed: a check of a whole block is a rule of a
   question about the block (`Valid`, under `Every`), a step of
   computing a rule of a question about a value (`Unfold`), a search a
   rule of a question about a type (`Find`). Every operation of the
   engine is a program over the four verbs (Coverage.v,
   `every_operation_is_a_program`), so a second form of rule would offer
   nothing a rule of a question cannot write. *)
From Stdlib Require Import List Arith.
From Proof Require Import Model Laws Features.
Import ListNotations.

(* ------------------------------------------------- the question's fields *)

Section Fields.
Variable join : nat -> nat -> option nat.

Definition empty := State [] 0 [] [] [].

(* With fields: question 1 checks a node against one type and, to do it,
   checks the node against another (question 2), which answers 7. *)
Definition with_fields (q : nat) : prog :=
  match q with
  | 1 => Ask (Ruled 2) (fun r => Ret r)
  | 2 => Ret (Ok 7)
  | _ => Ret Wrong
  end.

(* In the context: one question about the node (0), the type expected
   in force in slot 0. Against the first type (code 2) it puts the second
   (code 3) and asks again; against the second it answers 7. *)
Definition in_context (q : nat) : prog :=
  match q with
  | 0 => Ask (InForce 0) (fun x =>
           match x with
           | Ok 2 => Put (Context 0 (Some 2)) (Ask (Ruled 0) (fun r => Ret r)) (fun r => Ret r)
           | Ok 3 => Ret (Ok 7)
           | _ => Ret Wrong
           end)
  | _ => Ret Wrong
  end.

Theorem fields_are_forced :
  (exists s1, run join with_fields empty (Ask (Ruled 1) (fun r => Ret r)) (Ok 7) s1) /\
  (exists s1, run join in_context empty
                (Put (Context 0 (Some 1)) (Ask (Ruled 0) (fun r => Ret r)) (fun r => Ret r)) Wrong s1).
Proof.
  split; eexists.
  - eapply run_ask; [apply asked_ruled; [simpl; auto |] | constructor].
    simpl. eapply run_ask; [apply asked_ruled; [simpl; intros [H|[]]; discriminate |] | constructor].
    simpl. constructor.
  - eapply run_put; [reflexivity | | constructor].
    eapply run_ask; [apply asked_ruled; [simpl; auto |] | constructor].
    simpl. eapply run_ask; [apply asked_here; reflexivity |]. simpl.
    eapply run_put; [reflexivity | | constructor].
    eapply run_ask; [apply asked_cycle; simpl; auto | constructor].
Qed.

End Fields.

(* ------------------------------------------- the kinds a pattern names *)

(* A subject whose kind at the left is not the feature's and at the right
   is: a pattern that names it is confined by its kinds exactly where it
   names the right. *)
Theorem pattern_reaches_the_kind (F : feature) p c k :
  own_kind F c = false -> own_kind F k = true -> names p (c, k) = true ->
  (pattern_owns F p = true <-> p = Both c k \/ p = Right k).
Proof.
  intros Oc Ok N. destruct p as [a b|a|b|]; simpl in *.
  - apply Bool.andb_true_iff in N. destruct N as [Na Nb]. apply Nat.eqb_eq in Na, Nb. subst.
    rewrite Oc, Ok. simpl. split; auto.
  - apply Nat.eqb_eq in N. subst. rewrite Oc. split; [discriminate | intros [E|E]; discriminate].
  - apply Nat.eqb_eq in N. subst. rewrite Ok. split; auto.
  - split; [discriminate | intros [E|E]; discriminate].
Qed.
