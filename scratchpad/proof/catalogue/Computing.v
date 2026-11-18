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
     a pattern and waits for ?F to be solved otherwise; a variable outside
     the spine is refused. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design.
From Catalogue Require Import Library.
Import ListNotations.

Definition laws (_ : nat) := Once.
Definition Runs := runs_in laws plain.
Definition no_rule (_ : nat -> option nat) (_ : nat) := refuse.

(* ------------------------------------------------------------ 13.1 *)

Definition by_definition (a : nat) (_ : nat -> option nat) (b : nat) : prog :=
  match b with 0 => give a | S b' => ask (Ruled b' []) (fun v => give (S v)) end.

Definition by_shortcut (a : nat) (_ : nat -> option nat) (b : nat) : prog := give (a + b).

Lemma closed_opened s s1 :
  facts s1 = facts s -> forces s1 = forces s -> waiting s1 = waiting s ->
  closed s s1 = with_place s (advance (place s)).
Proof. intros F X W. destruct s, s1; unfold closed, with_place; simpl in *; subst; reflexivity. Qed.

Lemma key_injective q q' : key_of q [] = key_of q' [] -> q = q'.
Proof.
  unfold key_of. intros e. apply (f_equal Cantor.of_nat) in e. rewrite !Cantor.cancel_of_to in e.
  inversion e. auto.
Qed.

Definition asked_from (s : state) := with_place s (advance (place s)).

Lemma definition_sums improve final a : forall b s,
  (forall q, q <= b -> find (open s) (key_of q []) = None) ->
  asked improve final (by_definition a) plain s (Ruled b []) (Gives (Ok (a + b))) (asked_from s).
Proof.
  induction b as [|b IH]; intros s H.
  - assert (R : rounds improve final (by_definition a) plain (viewed s []) 0 None (Gives (Ok a)) (opened (key_of 0 []) None (viewed s [])))
      by (apply rounds_found; [constructor | exact I]).
    pose proof (asked_ruled improve final (by_definition a) plain s 0 [] [] (Ok a) _ eq_refl (H 0 (le_n 0)) R) as A.
    simpl in A. rewrite (closed_opened s) in A by reflexivity. rewrite Nat.add_0_r. apply A. discriminate.
  - set (t := opened (key_of (S b) []) None (viewed s [])).
    assert (Rb : run improve final (by_definition a) plain t
                   (by_definition a (sealed_facts final (viewed s [])) (S b)) (Gives (Ok (S (a + b)))) (asked_from t)).
    { simpl. eapply run_ask; [apply IH | constructor].
      intros q L. unfold t. simpl. destruct (Nat.eqb (key_of q []) (key_of (S b) [])) eqn:e; [| apply H; lia].
      apply Nat.eqb_eq, key_injective in e. lia. }
    assert (R : rounds improve final (by_definition a) plain (viewed s []) (S b) None (Gives (Ok (S (a + b)))) (asked_from t))
      by (apply rounds_found; [exact Rb | exact I]).
    pose proof (asked_ruled improve final (by_definition a) plain s (S b) [] [] _ _ eq_refl (H (S b) (le_n _)) R) as A.
    simpl in A. rewrite (closed_opened s) in A by reflexivity. rewrite Nat.add_succ_r. apply A. discriminate.
Qed.

Theorem shortcut_changes_nothing improve final a b :
  run improve final (by_definition a) plain empty (Ask (Ruled b []) Ret) (Gives (Ok (a + b))) (asked_from empty) /\
  run improve final (by_shortcut a) plain empty (Ask (Ruled b []) Ret) (Gives (Ok (a + b))) (asked_from empty).
Proof.
  split.
  - eapply run_ask; [apply definition_sums; reflexivity | constructor].
  - eapply run_ask; [| constructor].
    assert (R : rounds improve final (by_shortcut a) plain (viewed empty []) b None (Gives (Ok (a + b)))
                  (opened (key_of b []) None (viewed empty [])))
      by (apply rounds_found; [constructor | exact I]).
    pose proof (asked_ruled improve final (by_shortcut a) plain empty b [] [] _ _ eq_refl eq_refl R) as A.
    simpl in A. rewrite (closed_opened empty) in A by reflexivity. apply A. discriminate.
Qed.

(* ------------------------------------------------------------ 13.2 *)

Definition allocated (level : nat) := 540 + level.

Definition allocating (_ : nat -> option nat) (level : nat) : prog :=
  ask (NewCell Name) (fun c => tell (allocated level) c (give c)).

Theorem generative_call :
  Runs allocating empty
    (ask (Ruled 0 []) (fun a => ask (Ruled 1 []) (fun b => ask (Ruled 0 []) (fun a' =>
       give (10 * (if Nat.eqb a b then 1 else 0) + (if Nat.eqb a a' then 1 else 0))))))
    (Gives (Ok 1)) (State [(named (allocated 1), cell_name Name [key_of 1 []] [0]); (named (allocated 0), cell_name Name [key_of 0 []] [0])] [0] [] [] [] []) /\
  Runs allocating empty (Attempt (ask (Ruled 0 []) (fun _ => refuse)) (fun _ => ask (Ruled 0 []) give))
    (Gives (Ok (cell_name Name [key_of 0 []] [0]))) (State [(named (allocated 0), cell_name Name [key_of 0 []] [0])] [0] [] [] [] []).
Proof. conj_split; runs. Qed.

(* ------------------------------------------------------------ 13.3 *)

Definition mode := 3.
Definition as_message := 1.
Definition as_solution := 2.
Definition unknown_u2 := 560.
Definition quote := 1.

Definition quoting (_ : nat -> option nat) (q : nat) : prog :=
  if Nat.eqb q quote then
    in_force mode (fun m => if Nat.eqb m (S as_solution) then final_of unknown_u2 (fun v => give (100 + v)) else give 1)
  else refuse.

Theorem quoted_in_modes :
  Runs quoting empty (Put (Context mode (Some as_message)) (Ask (Ruled quote []) Ret) Ret) (Gives (Ok 1)) empty /\
  Runs quoting empty (Put (Context mode (Some as_solution)) (Ask (Ruled quote []) Ret) Ret) (Stops (Waits (named unknown_u2))) empty /\
  Runs quoting (State [(named unknown_u2, 4)] [0] [] [] [] [])
    (Put (Context mode (Some as_solution)) (Ask (Ruled quote []) Ret) Ret) (Gives (Ok 104)) (State [(named unknown_u2, 4)] [0] [] [] [] []).
Proof. conj_split; runs. Qed.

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
    | Some body => tell solution_f (code body) (give 0)
    | None => refuse
    end
  else final_of solution_f (fun _ => give 0).

Theorem pattern_unification :
  Runs no_rule empty (unify [0; 1] (Add (Var 0) (Var 1))) (Gives (Ok 0))
    (State [(named solution_f, code (Add (Bound 0) (Bound 1)))] [0] [] [] [] []) /\
  Runs no_rule empty (unify [0; 0] (Add (Var 0) (Var 1))) (Stops (Waits (named solution_f))) empty /\
  Runs no_rule empty (unify [0] (Add (Var 0) (Var 1))) (Gives (Refused 0)) empty.
Proof. conj_split; runs. Qed.
