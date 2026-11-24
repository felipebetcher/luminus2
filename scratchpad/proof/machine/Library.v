(* The catalogue's cases run on Machine.v's evaluator beside Design.v's.

   A case is a block run: its laws, what its questions declare, its
   cells, its rules, its work and the facts it starts from. `on_design`
   runs it as the catalogue does (`go` of DBounds.v, budget 2000, the
   conductor asking the block's question). `on_machine` runs it on the
   machine, conducted with the same block and those facts in Root, in
   two orders: the first step enabled each time, and the last.
   `compared` says how the design and the first order end: the same
   answer and facts, or how they differ; a case whose two orders end
   apart says so first. Facts are compared as each fact's latest value.
   `blocks_on_machine` runs several blocks, for the cases whose conductor
   asks more than one. *)
From Stdlib Require Import List Arith String.
From Proof Require Import Design DBounds Machine.
From Catalogue Require Import Library.
Import ListNotations.
Open Scope string_scope.

Fixpoint insert_fact (x : nat * nat) (l : list (nat * nat)) :=
  match l with [] => [x] | y :: r => if Nat.leb (fst x) (fst y) then x :: l else y :: insert_fact x r end.
(* Each fact's latest value, by fact. *)
Definition view (l : list (nat * nat)) : list (nat * nat) :=
  fold_right insert_fact []
    (fold_left (fun acc e => if existsb (fun y => Nat.eqb (fst y) (fst e)) acc then acc else app acc [e]) l []).
Fixpoint same_facts (a b : list (nat * nat)) : bool :=
  match a, b with
  | [], [] => true
  | (f, v) :: a', (g, w) :: b' => Nat.eqb f g && Nat.eqb v w && same_facts a' b'
  | _, _ => false
  end.

Definition on_design improve final cells declare (rule : nat -> prog) (work : prog) (s : state) :=
  match go improve final cells (in_block work rule) declare false 2000 (TRun conducted) s with
  | Some (o, s1) => Some (o, view (facts s1))
  | None => None
  end.

(* The catalogue's values are atoms: two that are not the same value are
   apart, so the rule that takes an equation of two values apart refuses
   every one it is given. *)
Definition apart_atoms (a b : nat) : prog := Ret (Refused 0).

Definition root_facts (m : machine) :=
  view (match List.find (fun g => same_path (gid g) []) (groups m) with Some g => layer g | None => [] end).
Definition on_machine_by pick improve final cells declare (rule : nat -> prog) (work : prog) (s : state) :=
  let m := Machine.run improve final (fun _ => None) cells (fun v => Rigid v []) (fun h _ => h) (in_block work rule) declare apart_atoms (fun _ => Question) Nat.ltb (fun _ => []) (fun _ => false) (fun _ => false) 5000 pick (conductor [block] (facts s) []) in
  (option_map snd (List.find (fun e => Nat.eqb (fst e) block) (verdicts m)), root_facts m, said m).
Definition first (n : nat) := 0.
Definition last (n : nat) := n - 1.

(* Blocks [bs] conducted in that order: each one's verdict, the facts,
   the log. *)
Definition blocks_on_machine pick improve final cells declare (rule : nat -> prog) (bs : list nat) :=
  let m := Machine.run improve final (fun _ => None) cells (fun v => Rigid v []) (fun h _ => h) rule declare apart_atoms (fun _ => Question) Nat.ltb (fun _ => []) (fun _ => false) (fun _ => false) 5000 pick (conductor bs [] []) in
  (map (fun b => (b, option_map snd (List.find (fun e => Nat.eqb (fst e) b) (verdicts m)))) bs, root_facts m, said m).

Inductive ended :=
  | Same                                (* the same answer, or refusal with its data, and facts *)
  | Facts_differ                        (* the same answer, other facts *)
  | Data_differs (d d' : nat)           (* a refusal, other data *)
  | Waited_refused (f : nat)            (* the design waits on f; the machine refuses, f in its log *)
  | Conflict_refused                    (* the design stops in conflict; the machine refuses *)
  | Differs                             (* anything else *)
  | Design_ran_out
  | Machine_open                        (* the machine gave the block no verdict *)
  | Orders_differ.                      (* the machine's two orders end apart *)

Definition waited_on (log : list (nat * met)) (f : nat) :=
  existsb (fun e => match snd e with Waited g => Nat.eqb f g | _ => false end) log.

Definition compared (d : option (outcome * list (nat * nat))) (mc : option result * list (nat * nat) * list (nat * met)) :=
  let '(mv, mf, log) := mc in
  match d, mv with
  | None, _ => Design_ran_out
  | _, None => Machine_open
  | Some (Gives (Ok v), df), Some (Ok w) => if Nat.eqb v w then (if same_facts df mf then Same else Facts_differ) else Differs
  | Some (Gives (Refused d), df), Some (Refused e) =>
      if Nat.eqb d e then (if same_facts df mf then Same else Facts_differ) else Data_differs d e
  | Some (Stops (Waits f), _), Some (Refused _) => if waited_on log f then Waited_refused f else Differs
  | Some (Stops (Conflict _ _ _), _), Some (Refused _) => Conflict_refused
  | _, _ => Differs
  end.

(* A case: its name, how the two end, and both ends where they differ. *)
Definition same_end (a b : option result * list (nat * nat) * list (nat * met)) :=
  let '(v, f, _) := a in let '(w, g, _) := b in
  match v, w with
  | Some (Ok x), Some (Ok y) | Some (Refused x), Some (Refused y) => Nat.eqb x y && same_facts f g
  | None, None => same_facts f g
  | _, _ => false
  end.
Definition case (name : string) improve final cells declare rule work s :=
  let d := on_design improve final cells declare rule work s in
  let mc := on_machine_by first improve final cells declare rule work s in
  let mc' := on_machine_by last improve final cells declare rule work s in
  if negb (same_end mc mc') then (name, Orders_differ, Some d, Some mc) else
  match compared d mc with
  | Same => (name, Same, None, None)
  | c => (name, c, Some d, Some mc)
  end.
