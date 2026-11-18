(* What enters: the tree a parser hands over.

   What is written is terms of the ordinary kinds, with a few of the
   elaborator's own (a name, a blank, a number), read by the same verbs
   as every other question: elaborating a part is asking a question
   whose subject is the written part. Beside its structure, each node of
   the written tree has its place in the source; a name is written in
   the tree, and is gone from the term.

   - `names_leave_no_trace`: the term elaborated from a written tree
     depends on names only through which binder each refers to: renaming
     every name by one injective map, in the tree and in the names in
     scope, gives the same term. So the term holds no name, and two
     writings that differ only in names are one term.
   - `place_of_a_shared_part`: a part written twice is one question,
     asked twice, with one answer. Where its rule does not read where it
     stands, a refusal of it is the same wherever it stands: from the
     answer alone, the place cannot be told.
   - `place_in_force`: the walk puts the place of each part in force (a
     context) before asking it, and a rule reads it only when it
     refuses. An answer that reads no place is the same at both places,
     so it is given again from memory (`reuse_is_sound`, DReuse.v,
     records only what is read); a refusal carries the place of the part
     that refused; of two parts that refuse, the first asked is blamed.
   - `kept_check_keeps_its_place`: a check kept where a part stands and
     woken from another place is run again under the contexts it was
     kept with; its refusal stops the work in conflict, naming the check
     and the place it was kept at, not the place that woke it.

   So the written tree carries one datum beside each node: where it
   stands, from which the parser derives its name's text and its place in
   bytes. A name is read by elaboration; a place is read only by a
   refusal, from the context in force. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design Library.
Import ListNotations.

(* ------------------------------------------------------------- names *)

(* A written tree: a name, a function whose binder is written with a
   name, a call. A term: a variable by how many binders out, a function,
   a call. *)
Inductive written := WName (n : nat) | WFunction (binder : nat) (body : written) | WCall (f a : written).
Inductive term := Var (index : nat) | Lambda (body : term) | Apply (f a : term).

Fixpoint index_of (n : nat) (names : list nat) : option nat :=
  match names with
  | [] => None
  | m :: rest => if Nat.eqb m n then Some 0 else option_map S (index_of n rest)
  end.

(* The names in scope, the innermost first. *)
Fixpoint elaborate (names : list nat) (w : written) : option term :=
  match w with
  | WName n => option_map Var (index_of n names)
  | WFunction b body => option_map Lambda (elaborate (b :: names) body)
  | WCall f a => match elaborate names f, elaborate names a with Some f', Some a' => Some (Apply f' a') | _, _ => None end
  end.

Fixpoint renamed (rename : nat -> nat) (w : written) : written :=
  match w with
  | WName n => WName (rename n)
  | WFunction b body => WFunction (rename b) (renamed rename body)
  | WCall f a => WCall (renamed rename f) (renamed rename a)
  end.

Lemma index_of_renamed rename (injective : forall a b, rename a = rename b -> a = b) n names :
  index_of (rename n) (map rename names) = index_of n names.
Proof.
  induction names as [|m rest IH]; simpl; auto.
  destruct (Nat.eqb m n) eqn:e.
  - apply Nat.eqb_eq in e. subst. rewrite Nat.eqb_refl. auto.
  - destruct (Nat.eqb (rename m) (rename n)) eqn:e'.
    + apply Nat.eqb_eq, injective in e'. subst. rewrite Nat.eqb_refl in e. discriminate.
    + rewrite IH. auto.
Qed.

Theorem names_leave_no_trace rename (injective : forall a b, rename a = rename b -> a = b) :
  forall w names, elaborate (map rename names) (renamed rename w) = elaborate names w.
Proof.
  induction w as [n | b body IH | f IHf a IHa]; intros names; simpl.
  - rewrite index_of_renamed; auto.
  - change (rename b :: map rename names) with (map rename (b :: names)). rewrite IH. auto.
  - rewrite IHf, IHa. auto.
Qed.

Corollary one_term_for_two_writings :
  elaborate [] (WFunction 1 (WName 1)) = elaborate [] (WFunction 2 (WName 2)).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------ places *)

Definition laws (_ : nat) := Once.
Definition Runs rule s p o t := block_runs laws plain no_cells rule p s o t.

Definition place := 20.          (* the slot: where the part in work stands *)
Definition good := 1.            (* a part that is typed *)
Definition bad := 2.             (* a part that refuses, saying where it stands *)
Definition bad_unplaced := 3.    (* a part that refuses, not saying where *)
Definition comparison := 4.      (* a check that waits on ?a *)
Definition unknown_a := 60.

(* A refusal: its reason, and the place in force, read only now. *)
Definition refuse_here (reason : nat) : prog := in_force place (fun p => Ret (Refused (100 * reason + p))).

Definition parts (q : nat) : prog :=
  match q with
  | 1 => give 7
  | 2 => refuse_here 1
  | 3 => Ret (Refused 100)
  | 4 => final_of unknown_a (fun v => if Nat.eqb v 1 then give 0 else refuse_here 2)
  | _ => refuse
  end.

(* A part asked where it stands; a call of two parts. *)
Definition at_ (p q : nat) (k : nat -> prog) : prog := put (Context place (Some p)) (Ask (Ruled q []) Ret) k.
Definition call_of (first second : nat) : prog :=
  at_ 1 first (fun a => at_ 2 second (fun b => give (a + b))).

Theorem place_of_a_shared_part :
  Runs parts empty (Ask (Ruled bad_unplaced []) Ret) (Gives (Refused 100)) empty /\
  Runs parts empty (call_of bad_unplaced good) (Gives (Refused 100)) empty /\
  Runs parts empty (call_of good bad_unplaced) (Gives (Refused 100)) empty.
Proof. conj_split; runs. Qed.

Theorem place_in_force :
  Runs parts empty (at_ 1 good give) (Gives (Ok 7)) empty /\
  Runs parts empty (at_ 2 good give) (Gives (Ok 7)) empty /\
  Runs parts empty (call_of good good) (Gives (Ok 14)) empty /\
  Runs parts empty (call_of bad good) (Gives (Refused (100 + S 1))) empty /\
  Runs parts empty (call_of good bad) (Gives (Refused (100 + S 2))) empty /\
  Runs parts empty (call_of bad bad) (Gives (Refused (100 + S 1))) empty.
Proof. conj_split; runs. Qed.

Theorem kept_check_keeps_its_place :
  exists s1, run (improve_by laws) (final_by laws) no_cells (in_block refuse parts) plain (framed_block empty)
    (Put (Context place (Some 3)) (Check comparison [] 0 (give 0)) (fun _ =>
     Put (Context place (Some 9)) (tell unknown_a 2 (give 0)) Ret))
    (Stops (Conflict comparison 0 [1; 0])) s1.
Proof. eexists. run_now. Qed.
