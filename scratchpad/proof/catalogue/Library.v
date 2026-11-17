(* What every file of the catalogue writes its cases with.

   - `computes`: a run found by the evaluator of Bounds.v, which never
     catches running out, is a run of the model. With `deterministic`
     (Model.v) the answer it gives is the only one, so a theorem that
     says "this program gives this answer and leaves this state" says
     what the program does, not one thing it may do.
   - `by_law`: the model has one join for every fact. A fact's law is
     carried in its value: told once (a cell), improved by the larger
     (`most`), or a set improved by union. Two values of two laws
     refuse. Each law is free of order (`by_law_comm`), so the one join
     serves every fact at once, as one join per question would.
   - A set of small numbers is a number, one bit for each member.
   - The helpers of programs pass a failure up and go on with an
     answer, as a rule written in Rust does with `?`. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model Bounds.
Import ListNotations.

(* ------------------------------------------------------------ running *)

Lemma computes join rule n s p r s1 :
  eval join rule false n s p = Some (r, s1) -> run join rule s p r s1.
Proof. apply (budget_only_refuses join rule false eq_refl n). Qed.

(* Proves a run by computing it. *)
Ltac runs := apply (computes _ _ 1000); vm_compute; reflexivity.

Definition empty := State [] 0 [] [] [].

(* -------------------------------------------------------------- laws *)

Definition told_once (x : nat) := 3 * x.
Definition most (x : nat) := 3 * x + 1.
Definition union (x : nat) := 3 * x + 2.

Definition by_law (a b : nat) : option nat :=
  if Nat.eqb (a mod 3) (b mod 3) then
    match a mod 3 with
    | 0 => if Nat.eqb a b then Some a else None
    | 1 => Some (most (Nat.max (a / 3) (b / 3)))
    | _ => Some (union (Nat.lor (a / 3) (b / 3)))
    end
  else None.

Lemma by_law_comm a b : by_law a b = by_law b a.
Proof.
  unfold by_law. rewrite (Nat.eqb_sym (a mod 3)).
  destruct (Nat.eqb (b mod 3) (a mod 3)) eqn:e; auto.
  apply Nat.eqb_eq in e. rewrite e.
  destruct (a mod 3) as [|[|]].
  - rewrite Nat.eqb_sym. destruct (Nat.eqb b a) eqn:x; auto. apply Nat.eqb_eq in x. subst. auto.
  - rewrite Nat.max_comm. auto.
  - rewrite Nat.lor_comm. auto.
Qed.

(* ---------------------------------------------------------------- sets *)

Definition set_of (l : list nat) : nat := fold_right (fun i acc => Nat.lor (2 ^ i) acc) 0 l.
Definition members (x : nat) : list nat := filter (fun i => Nat.testbit x i) (seq 0 (S (Nat.log2 x))).

(* ------------------------------------------------------------ programs *)

Definition on_ok (k : nat -> prog) (r : result) : prog :=
  match r with Ok v => k v | other => Ret other end.

Definition give v := Ret (Ok v).
Definition refuse := Ret Wrong.
Definition ask q (k : nat -> prog) := Ask q (on_ok k).
Definition tell f v (k : prog) := Tell f v (on_ok (fun _ => k)).
Definition put p (body : prog) (k : nat -> prog) := Put p body (on_ok k).

(* Asks a fact: with its answer, or with what to do while it is not told. *)
Definition fact f (told : nat -> prog) (untold : prog) :=
  Ask (Fact f) (fun r => match r with Ok v => told v | Waits _ => untold | Wrong => refuse end).

(* What is in force for a slot: 0 for nothing, S v for v. *)
Definition in_force c (k : nat -> prog) := ask (InForce c) k.

(* Runs `step` for each item of a list, in order, then `k`. *)
Fixpoint each {A} (l : list A) (step : A -> prog -> prog) (k : prog) : prog :=
  match l with [] => k | x :: rest => step x (each rest step k) end.

(* A failure passed through, kept apart from an answer. *)
Definition failed (r : result) : bool := negb (ok r).

(* Tries each choice in order, each in an attempt; the first that answers. *)
Fixpoint first_of (choices : list nat) (try : nat -> prog) : prog :=
  match choices with
  | [] => refuse
  | c :: rest => Attempt (try c) (fun r => if ok r then Ret r else first_of rest try)
  end.

(* ------------------------------------------------------------- waiting

   Waiting written as data and a program, with no part of the state of
   its own. What waits on a fact is a set of checks, itself a fact
   (`waiters`). A check is a question: its id names its body and the
   scope it was made in, as any finite data can be a question's id. A
   check whose body waits keeps itself on the fact and answers that it
   waits (0); one whose body answers, that it passed (1). Waking a fact
   asks again every check kept on it; a check refused when woken is
   reported at its own place (`refused`). *)

Definition floor := 9.
Definition waiters_at (fl f : nat) := 1000 + f + 5000 * fl.
Definition waiters (f : nat) := waiters_at 0 f.
Definition refused (c : nat) := 2000 + c.

(* A check is kept with the floor in force where it waits: an attempt
   puts its own floor, so what waits inside it is kept apart from what
   waits around it. *)
Definition park (f c : nat) (k : prog) :=
  in_force floor (fun fl => tell (waiters_at fl f) (union (2 ^ c)) k).

Definition check (c : nat) (body : prog) : prog :=
  Attempt body (fun r => match r with Waits f => park f c (give 0) | Ok _ => give 1 | Wrong => refuse end).

Definition wake_all (checks : list nat) (k : prog) : prog :=
  each checks (fun c next =>
    Ask (Ruled c) (fun r => match r with Wrong => tell (refused c) (told_once 1) next | _ => next end)) k.

(* Waking a fact asks again the checks kept on it at the floor in force:
   inside an attempt, those made inside it. *)
Definition wake (f : nat) (k : prog) : prog :=
  in_force floor (fun fl => fact (waiters_at fl f) (fun w => wake_all (members (w / 3)) k) k).

(* Telling an unknown, then waking what waits on it. *)
Definition solve (f v : nat) (k : prog) := tell f v (wake f k).

(* The body of a check, in the scope it was made in: woken at the depth
   of an ancestor, the puts it was made under are put again; asked where
   it stands, as is. *)
Definition kept_in (base : nat) (puts : list Model.put) (body : prog) : prog :=
  ask Depth (fun d => if Nat.eqb d base then fold_right (fun p b => Put p b Ret) body puts else body).
