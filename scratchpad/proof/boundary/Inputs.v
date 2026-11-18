(* What else enters or leaves a run.

   `readings_decide` (DCoverage.v): two states alike in every fact, the
   cells, the scope, the contexts in force, the questions open and the
   checks kept behave alike under every program, under every language.
   With the budget (`budget_only_refuses`, DBounds.v), that is all that
   enters: the language (rules, joins, what each question declares), the
   state where the run begins, the program, the budget. The design has no
   reading of anything else (a clock, the order threads ran in, a file),
   so anything else that is to enter is told as a fact or put as a
   context before the run, and is then an input like the rest.

   - `option_is_read`: an option of a run that changes answers is a
     context put at the root; the question that reads it answers by it,
     and records it, so its answer is not given again under another
     option. A tuning that changes no answer (memory, the order of
     waking, the size of a budget) is not an input of meaning: its
     theorems say so.
   - `assumed_is_an_input`: what is assumed of the library and not
     checked (an external's declared polarity, say) is a fact told before
     the run; the kernel reads it as it reads what it checked, and
     another assumption gives another answer. So what is assumed must be
     named among the inputs, as an axiom is.
   - `order_is_data`: two blocks that do not read each other, admitted in
     either order, leave stores that give the same answer for every
     fact; where one reads the other, what it may see is data (what is
     declared before it, `passes_in_order` in the catalogue), not the
     order the work ran in.
   - `exports_leave`: a name stays beside terms (Intake.v), so what a
     module exports, names to members, leaves with its blocks: a later
     module resolving a name reads it, and an export added or taken away
     changes its answer. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design Library.
Import ListNotations.

Definition exports := 70.
Definition laws (f : nat) := if Nat.eqb f exports then Collection else Once.
Definition Runs rule s p o t := block_runs laws plain no_cells rule p s o t.
Definition no_rule (_ : nat) := refuse.

(* -------------------------------------------------------------- options *)

Definition option_slot := 40.
Definition reads_option := 1.

Definition optioned (q : nat) : prog :=
  if Nat.eqb q reads_option then in_force option_slot (fun o => give (if Nat.eqb o 0 then 1 else 2)) else refuse.

Theorem option_is_read :
  Runs optioned empty (Ask (Ruled reads_option []) Ret) (Gives (Ok 1)) empty /\
  Runs optioned empty (Put (Context option_slot (Some 1)) (Ask (Ruled reads_option []) Ret) Ret) (Gives (Ok 2)) empty.
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------ assumed *)

Definition polarity_of_external := 71.
Definition uses_external := 2.

Definition kernel (q : nat) : prog :=
  if Nat.eqb q uses_external then final_of polarity_of_external (fun p => if Nat.eqb p 1 then give 0 else refuse) else refuse.

Theorem assumed_is_an_input :
  Runs kernel (State [(named polarity_of_external, 1)] [0] [] [] [] [] []) (Ask (Ruled uses_external []) Ret) (Gives (Ok 0))
    (State [(named polarity_of_external, 1)] [0] [] [] [] [] []) /\
  Runs kernel (State [(named polarity_of_external, 2)] [0] [] [] [] [] []) (Ask (Ruled uses_external []) Ret) (Gives (Refused 0))
    (State [(named polarity_of_external, 2)] [0] [] [] [] [] []).
Proof. conj_split; runs. Qed.

(* -------------------------------------------------------------- order *)

Definition admitted (b : nat) := 72 + b.

Definition admit (b : nat) (k : prog) : prog := tell (admitted b) 1 k.

Lemma find_swap (x y : nat * nat) l f : fst x <> fst y -> find (x :: y :: l) f = find (y :: x :: l) f.
Proof.
  destruct x as [kx vx], y as [ky vy]. simpl. intros D.
  destruct (Nat.eqb f kx) eqn:ex, (Nat.eqb f ky) eqn:ey; auto.
  apply Nat.eqb_eq in ex, ey. subst. contradiction.
Qed.

Theorem order_is_data :
  let s1 := with_facts [(named (admitted 2), 1); (named (admitted 1), 1)] in
  let s2 := with_facts [(named (admitted 1), 1); (named (admitted 2), 1)] in
  Runs no_rule empty (admit 1 (admit 2 (give 0))) (Gives (Ok 0)) s1 /\
  Runs no_rule empty (admit 2 (admit 1 (give 0))) (Gives (Ok 0)) s2 /\
  facts s1 <> facts s2 /\ forall f, find (facts s1) f = find (facts s2) f.
Proof.
  conj_split; [runs | runs | vm_compute; discriminate |].
  intros f. apply find_swap. vm_compute. discriminate.
Qed.

(* ------------------------------------------------------------ exports *)

Definition name_n := 3.
Definition resolves_n := 3.

Definition resolving (q : nat) : prog :=
  if Nat.eqb q resolves_n then final_of exports (fun e => if existsb (Nat.eqb name_n) (members e) then give 1 else refuse)
  else refuse.

Theorem exports_leave :
  Runs resolving (State [(named exports, sealed (set_of [name_n]))] [0] [] [] [] [] []) (Ask (Ruled resolves_n []) Ret) (Gives (Ok 1))
    (State [(named exports, sealed (set_of [name_n]))] [0] [] [] [] [] []) /\
  Runs resolving (State [(named exports, sealed (set_of [1]))] [0] [] [] [] [] []) (Ask (Ruled resolves_n []) Ret) (Gives (Refused 0))
    (State [(named exports, sealed (set_of [1]))] [0] [] [] [] [] []).
Proof. conj_split; runs. Qed.
