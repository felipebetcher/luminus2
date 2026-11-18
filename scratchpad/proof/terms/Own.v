(* The engine's own kinds: a variable by index in a term, a variable by
   level in a value, a hole, and a name.

   - The comparison must know, of each empty cell it meets, whether it
     may still be filled (`one_cell_cannot`, `told_at_making_can`). A hole
     is filled once, later; a name never is. Two distinct empty cells
     compared must wait where one may still be filled (a refusal would be
     overturned by the fill) and must be refused where neither ever is (a
     wait would never end, and holds back an attempt's other way). The two
     values alone are the same in both runs, so one outcome is wrong. With
     what the run will do told of each cell when it is made, as a fact
     (Design.v: a name's filling is a fact whose join refuses every tell),
     the outcome is read off that fact and is right in every run. The
     fact must be told before any comparison can meet the cell, and is
     read as a read of the record: final once told, never a wait. This
     is #1039's split: a hole read only by waiting, a name compared by
     identity; `stable` of `two_readers` holds by construction for names
     (`names_are_stable`).
   - A name is the engine's: a number in a kind's data is not seen by the
     key or by `rewrite` (`Shape.data_hides_it`). It is not a variable by
     level either (argued): a level is given again to every sibling scope
     at its depth, which is what lets what a body comes to under either be
     one object, where a name must be distinct from every other the run
     made, and outlives the scope it was made in.
   - A variable in a term is by index, in a value by level, each forced
     by "equal by shape is the same object" for its phase: a closed term
     is the same object at every depth (`terms_stay_where_moved`, while a
     term by level changes with the depth, `levels_in_terms_move`), and a
     value is the same object when more variables are opened
     (`Terms.below_mono`: nothing is rewritten), which costs, by index, a
     shift of every value around (`indices_in_values_move`).
   - A hole's mention carries the terms of its context
     (`Terms.contextual_commutes`); a hole's identity is its occurrence
     (`../conduct/`, #1041).

   So the least of the engine's own: in a term a variable by index and a
   mention of a cell with the terms of its scope; in a value a variable
   by level and an empty cell with the values of its scope; and of each
   cell, told when it is made, whether it is a hole or a name. The
   prototype has the four kinds, but its cells carry no scope and nothing
   says which are names. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Terms.
Import ListNotations.
Set Warnings "-register-all".

(* ------------------------------------------------------------ a hole and a name *)

(* The leaves two values may differ at: a variable by level, an empty
   cell, a name. *)
Inductive leaf := Bound (l : nat) | Cell (c : nat) | Name (n : nat).

Inductive outcome := Same | Waits (c : nat) | Refused.

(* The right outcome of comparing two leaves, given which cells will be
   filled in the rest of the run: the same; or a cell still to be filled
   may make them alike, so wait for it; or nothing can, so refuse. *)
Definition right (fillable : nat -> bool) (x y : leaf) : outcome :=
  if (match x, y with
      | Bound a, Bound b | Cell a, Cell b | Name a, Name b => Nat.eqb a b
      | _, _ => false end)
  then Same
  else match x, y with
       | Cell c, _ => if fillable c then Waits c else match y with Cell d => if fillable d then Waits d else Refused | _ => Refused end
       | _, Cell d => if fillable d then Waits d else Refused
       | _, _ => Refused
       end.

(* The values alone: two runs in which the engine sees the same two
   cells, `a` filled later in one and never in the other, need two
   outcomes; an outcome read off the values gives one. *)
Theorem one_cell_cannot a b (V : leaf -> leaf -> outcome) :
  a <> b -> exists f1 f2, V (Cell a) (Cell b) <> right f1 (Cell a) (Cell b) \/ V (Cell a) (Cell b) <> right f2 (Cell a) (Cell b).
Proof.
  intros D. exists (fun _ => true), (fun _ => false). unfold right. simpl.
  apply Nat.eqb_neq in D. rewrite D.
  destruct (V (Cell a) (Cell b)); [left | right | left]; discriminate.
Qed.

(* Told when each cell is made: a hole may still be filled, a name never
   is (`Cell` and `Name` here). The outcome read off the two leaves is the
   right one in every run where what was told holds. *)
Definition verdict (x y : leaf) : outcome := right (fun _ => true) x y.

Theorem told_at_making_can (fillable : nat -> bool) x y :
  (forall c, fillable c = true) -> verdict x y = right fillable x y.
Proof.
  intros F. unfold verdict, right. destruct x as [a|a|a], y as [b|b|b]; simpl; try reflexivity;
    destruct (Nat.eqb a b); try reflexivity; repeat (rewrite F); reflexivity.
Qed.

(* A name compared is stable: no fill of any hole changes the outcome of
   comparing names. *)
Theorem names_are_stable f1 f2 m n : right f1 (Name m) (Name n) = right f2 (Name m) (Name n).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------ levels and indices *)

Section Variables.
Variable outline : Type.
Variable slots : outline -> list nat.

(* A term that mentions no variable around it is the same object at every
   depth: moving it under more binders changes nothing. *)
Theorem terms_stay_where_moved t : forall c k, scoped slots c t -> shift slots c k t = t.
Proof.
  induction t as [i|h a IH|o ps IH] using term_ind'; intros c k S; simpl in *.
  - destruct (i <? c) eqn:E; auto. apply Nat.ltb_ge in E. lia.
  - f_equal. apply all_map in S. apply map_id_forall. rewrite Forall_forall in *. intros x I. apply IH; auto.
  - f_equal. transitivity (along (fun _ p => p) ps (slots o)).
    + eapply along_ext; [exact S |]. rewrite Forall_forall in *.
      intros p I b Sp. apply IH; auto.
    + apply along_id.
Qed.

(* By level, the same closed function, `fun x => x`, is one term at depth
   0 and another at depth 1: the variable is numbered from the outside. *)
Theorem levels_in_terms_move (lam : outline) :
  let at_depth d := @Node outline lam [Var d] in at_depth 0 <> at_depth 1.
Proof. simpl. intros E. inversion E. Qed.

(* By index, a value that mentions a variable must be moved when one more
   is opened inside it; by level it is not (`below_mono`). *)
Theorem indices_in_values_move i k : 0 < k -> shift slots 0 k (@Var outline i) <> Var i.
Proof. intros K. simpl. intros E. inversion E. lia. Qed.
End Variables.
