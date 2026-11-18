(* What is kept of a check and of an answer, over the design: each part
   is read, so none can be left out.

   - `every_part_of_a_kept_check_is_read`: for each field of a kept check
     (the question, the answer told, the fact it waits on, the variables
     its question uses, the scope, the contexts in force, the questions
     open and the place), two stores that differ only in that field of one
     kept check give two outcomes to one tell. Waiting.v says the same
     over a model with one kind of fact (`keeps_the_check`,
     `keeps_what_it_waits_on`, `keeps_that_it_waits`).
   - `told_is_not_in_the_store`: two runs end in one store, one having
     told a fact and the other not; asked again where the fact is not
     told, they differ. So what a run told is kept with its answer, beside
     what it read (Parts.v, `told_is_forced`). *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DBounds.
Import ListNotations.

Definition same (_ a b : nat) : option nat := if Nat.eqb a b then Some a else None.
Definition all_final (_ _ : nat) : bool := true.
Definition no_cells (_ : nat) : list nat := [].

(* Question 1 answers 1 at once. Question 2 answers the type of the
   variable it uses. Question 3 answers what is in force at slot 0.
   Question 4 asks question 5, which asks question 4 back: where 4 is
   open, 5 meets the cycle and refuses. Every question answers by the join
   that takes only equal values, at stage 0. *)
Definition rules (q : nat) : prog :=
  match q with
  | 1 => Ret (Ok 1)
  | 2 => Ask (TypeAt 0) Ret
  | 3 => Ask (InForce 0) Ret
  | 4 => Ask (Ruled 5 []) Ret
  | 5 => Ask (Ruled 4 []) (fun r => match r with Ok _ => Ret (Ok 1) | Refused _ => Ret (Ok 2) end)
  | _ => Ret (Ok 0)
  end.
Definition declared_plain (q : nat) : declared := Declared One (same q) (fun _ => true) None 0.

(* The fact told, and a store keeping one check. *)
Definition f0 := fact_code (Owned 0 0).
Definition keeping (c : pending) : state := State [] [0; 0] [] [] [(0, None)] [c] [1; 0].
Definition kept : pending := Pending 1 1 (Some f0) [] [] [] [] [0; 0].
Definition telling : prog := Tell (Owned 0 0) 1 (Ret (Ok 0)).

Ltac by_evaluation p :=
  apply (budget_only_refuses _ _ _ _ _ false eq_refl 200 (TRun p)); [vm_compute; reflexivity | discriminate].

(* Two stores that keep one check, alike but for that check, give two
   outcomes to the tell of the fact it waits on. *)
Definition tells_apart (c c' : pending) : Prop :=
  exists o o' s1 s2,
    run same all_final no_cells rules declared_plain (keeping c) telling o s1 /\
    run same all_final no_cells rules declared_plain (keeping c') telling o' s2 /\ o <> o'.

Ltac apart := do 4 eexists; split; [by_evaluation telling | split; [by_evaluation telling | discriminate]].

Theorem every_part_of_a_kept_check_is_read :
  (* the question *)
  tells_apart kept (Pending 2 1 (Some f0) [] [] [] [] [0; 0]) /\
  (* the answer told *)
  tells_apart kept (Pending 1 0 (Some f0) [] [] [] [] [0; 0]) /\
  (* the fact it waits on *)
  tells_apart (Pending 1 0 (Some f0) [] [] [] [] [0; 0]) (Pending 1 0 (Some 4) [] [] [] [] [0; 0]) /\
  (* the scope *)
  tells_apart (Pending 2 7 (Some f0) [Binding 7 None None] [] [] [0] [0; 0])
              (Pending 2 7 (Some f0) [Binding 8 None None] [] [] [0] [0; 0]) /\
  (* the variables its question uses *)
  tells_apart (Pending 2 7 (Some f0) [Binding 7 None None] [] [] [0] [0; 0])
              (Pending 2 7 (Some f0) [Binding 7 None None] [] [] [] [0; 0]) /\
  (* the contexts in force *)
  tells_apart (Pending 3 1 (Some f0) [] [(0, Some 0)] [] [] [0; 0]) (Pending 3 1 (Some f0) [] [] [] [] [0; 0]) /\
  (* the questions open *)
  tells_apart (Pending 5 1 (Some f0) [] [] [(key_of 4 [], Some 1)] [] [0; 0]) (Pending 5 1 (Some f0) [] [] [] [] [0; 0]) /\
  (* the place *)
  tells_apart (Pending 1 0 (Some f0) [] [] [] [] [0; 0]) (Pending 1 0 (Some f0) [] [] [] [] [3; 0; 0]).
Proof. repeat split; apart. Qed.

(* Two runs that end in one store, one having told the fact and the other
   not, and the same two asked again on a store without it. *)
Definition holding (F : list (nat * nat)) : state := State F [0; 0] [] [] [(0, None)] [] [1; 0].

Theorem told_is_not_in_the_store :
  run same all_final no_cells rules declared_plain (holding [(f0, 1)]) telling (Gives (Ok 0)) (holding [(f0, 1)]) /\
  run same all_final no_cells rules declared_plain (holding [(f0, 1)]) (Ret (Ok 0)) (Gives (Ok 0)) (holding [(f0, 1)]) /\
  run same all_final no_cells rules declared_plain (holding []) telling (Gives (Ok 0)) (holding [(f0, 1)]) /\
  run same all_final no_cells rules declared_plain (holding []) (Ret (Ok 0)) (Gives (Ok 0)) (holding []).
Proof. repeat split; [by_evaluation telling | apply run_ret | by_evaluation telling | apply run_ret]. Qed.
