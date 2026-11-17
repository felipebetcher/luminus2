(* Group 13 of the catalogue: computing.

   Computing is a question like any other: its rule reads facts and the
   scope, and may wait or refuse. A shortcut is a second rule for the
   same question; it may save work and must not change an answer.

   - 13.1 `shortcut_changes_nothing`: for every a and b, the sum computed
     by its definition (one step per unit, each a question) and by the
     shortcut (at once) give the same answer and leave the same state. A
     shortcut that declines answers so (7.1); one that stops at a bound
     stops (Bounds.v).
   - 13.2 `generative_call`: a call that makes a new variable makes it
     once for each binding: two bindings give two variables, one binding
     opened twice gives one; one made in a failed attempt is never given
     again.
   - 13.3 `quoted_in_modes`: one value quoted as a message and as a
     solution gives two terms; as a solution, where it mentions an
     unknown not yet solved, it waits on it.
   - 13.4 `pattern_unification`: ?F(a, b) == a + b solves ?F to
     fun a b => a + b, by inverse renaming of the spine; ?F(a, a) is not
     a pattern and waits; a variable outside the spine is refused. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Model.
From Catalogue Require Import Library.
Import ListNotations.

(* ------------------------------------------------------------ 13.1 *)

Definition by_definition (a b : nat) : prog :=
  match b with 0 => give a | S b' => ask (Ruled b') (fun v => give (S v)) end.

Definition by_shortcut (a b : nat) : prog := give (a + b).

Lemma closed_opened q s : closed s (opened q s) = s.
Proof. destruct s; reflexivity. Qed.

Lemma definition_sums join a : forall b s,
  (forall q, In q (open s) -> b < q) -> asked join (by_definition a) s (Ruled b) (Ok (a + b)) s.
Proof.
  induction b as [|b IH]; intros s H.
  - assert (n : ~ In 0 (open s)) by (intros i; specialize (H 0 i); lia).
    pose proof (asked_ruled join (by_definition a) s 0 (Ok a) (opened 0 s) n (run_ret _ _ _ _)) as A.
    unfold settle in A. simpl in A. rewrite closed_opened in A. rewrite Nat.add_0_r. exact A.
  - assert (n : ~ In (S b) (open s)) by (intros i; specialize (H (S b) i); lia).
    assert (R : run join (by_definition a) (opened (S b) s) (by_definition a (S b)) (Ok (S (a + b))) (opened (S b) s)).
    { simpl. eapply run_ask; [apply IH | constructor].
      intros q [e | i]; [subst; lia | specialize (H q i); lia]. }
    pose proof (asked_ruled join (by_definition a) s (S b) _ _ n R) as A.
    unfold settle in A. simpl in A. rewrite closed_opened in A. rewrite Nat.add_succ_r. exact A.
Qed.

Theorem shortcut_changes_nothing join a b :
  run join (by_definition a) empty (Ask (Ruled b) Ret) (Ok (a + b)) empty /\
  run join (by_shortcut a) empty (Ask (Ruled b) Ret) (Ok (a + b)) empty.
Proof.
  split.
  - eapply run_ask; [apply definition_sums; simpl; tauto | constructor].
  - eapply run_ask; [| constructor].
    pose proof (asked_ruled join (by_shortcut a) empty b (Ok (a + b)) (opened b empty) (fun i => i) (run_ret _ _ _ _)) as A.
    exact A.
Qed.

(* ------------------------------------------------------------ 13.2 *)

Definition allocated (level : nat) := 540 + level.

(* alloc() bound at a level: the variable made for that binding, or a new
   one. *)
Definition allocating (level : nat) : prog :=
  fact (allocated level) (fun c => give (c / 3))
    (ask NewCell (fun c => tell (allocated level) (told_once c) (give c))).

Theorem generative_call :
  run by_law allocating empty
    (ask (Ruled 0) (fun a => ask (Ruled 1) (fun b => ask (Ruled 0) (fun a' =>
       give (10 * (if Nat.eqb a b then 1 else 0) + (if Nat.eqb a a' then 1 else 0))))))
    (Ok 1) (State [(allocated 1, told_once 1); (allocated 0, told_once 0)] 2 [] [] []) /\
  run by_law allocating empty (Attempt (ask (Ruled 2) (fun _ => refuse)) (fun _ => ask (Ruled 2) give))
    (Ok 1) (State [(allocated 2, told_once 1)] 2 [] [] []).
Proof. split; runs. Qed.

(* ------------------------------------------------------------ 13.3 *)

Definition mode := 3.
Definition as_message := 1.
Definition as_solution := 2.
Definition unknown_u2 := 560.
Definition quote := 1.

(* A value that mentions ?u2: as a message, ?u2 is printed; as a solution,
   it waits for ?u2. *)
Definition quoting (q : nat) : prog :=
  if Nat.eqb q quote then
    in_force mode (fun m => if Nat.eqb m (S as_solution) then fact unknown_u2 (fun v => give (100 + v / 3)) (Ret (Waits unknown_u2))
                            else give 1)
  else refuse.

Theorem quoted_in_modes :
  run by_law quoting empty (Put (Context mode (Some as_message)) (Ask (Ruled quote) Ret) Ret) (Ok 1) empty /\
  run by_law quoting empty (Put (Context mode (Some as_solution)) (Ask (Ruled quote) Ret) Ret) (Waits unknown_u2) empty /\
  run by_law quoting (State [(unknown_u2, told_once 4)] 0 [] [] [])
    (Put (Context mode (Some as_solution)) (Ask (Ruled quote) Ret) Ret) (Ok 104) (State [(unknown_u2, told_once 4)] 0 [] [] []).
Proof. repeat split; runs. Qed.

(* ------------------------------------------------------------ 13.4 *)

Inductive term := Var (level : nat) | Add (x y : term) | Bound (index : nat).

Fixpoint index_of (l : nat) (spine : list nat) : option nat :=
  match spine with
  | [] => None
  | x :: rest => if Nat.eqb x l then Some 0 else option_map S (index_of l rest)
  end.

(* Inverse renaming: each variable of the spine becomes the bound variable
   at its place; any other is outside what ?F may mention. *)
Fixpoint rename (spine : list nat) (t : term) : option term :=
  match t with
  | Var l => option_map Bound (index_of l spine)
  | Add x y => match rename spine x, rename spine y with Some x', Some y' => Some (Add x' y') | _, _ => None end
  | Bound i => Some (Bound i)
  end.

Fixpoint distinct (spine : list nat) : bool :=
  match spine with [] => true | x :: rest => negb (existsb (Nat.eqb x) rest) && distinct rest end.

Definition pair (x y : nat) := (x + y) * (x + y + 1) / 2 + y.
Fixpoint code (t : term) : nat :=
  match t with Var l => 3 * l | Bound i => 3 * i + 1 | Add x y => 3 * pair (code x) (code y) + 2 end.

Definition solution_f := 570.

(* ?F(spine) == rhs. *)
Definition unify (spine : list nat) (rhs : term) : prog :=
  if distinct spine then
    match rename spine rhs with
    | Some body => tell solution_f (told_once (code body)) (give 0)
    | None => refuse
    end
  else Ret (Waits solution_f).

Theorem pattern_unification :
  run by_law (fun _ => refuse) empty (unify [0; 1] (Add (Var 0) (Var 1))) (Ok 0)
    (State [(solution_f, told_once (code (Add (Bound 0) (Bound 1))))] 0 [] [] []) /\
  run by_law (fun _ => refuse) empty (unify [0; 0] (Add (Var 0) (Var 1))) (Waits solution_f) empty /\
  run by_law (fun _ => refuse) empty (unify [0] (Add (Var 0) (Var 1))) Wrong empty.
Proof. repeat split; runs. Qed.
