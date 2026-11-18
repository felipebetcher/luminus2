(* Early cutoff where an inner question has effects, over the design. For
   cutoff, an inner question's output is its answer with what it told and
   the checks it kept. *)
From Stdlib Require Import List Arith Lia.
From Proof Require Import Design DCore DSimulate DCoverage DBounds.
Import ListNotations.

Section Effects.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.

Lemma asked_frame s q o s1 :
  asked improve final cells_of rule declare s q o s1 -> scope s1 = scope s /\ forces s1 = forces s /\ open s1 = open s /\ mark s1 = mark s.
Proof.
  intros H. inversion H; subst; auto.
  - match goal with e : reading _ _ _ _ = _ |- _ => destruct q; simpl in e; inversion e; subst; auto end.
  - match goal with R : rounds _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct (extent_rounds _ _ _ _ _ _ _ _ _ _ R) as [e1 [e2 [e3 _]]];
      destruct (refused r); [rewrite (undo_closed_rounds _ _ _ _ _ _ _ _ _ _ _ R) |]; unfold closed, viewed in *; simpl in *; auto end.
  - match goal with R : rounds _ _ _ _ _ _ _ _ _ _ |- _ => rewrite (undo_closed_rounds _ _ _ _ _ _ _ _ _ _ _ R) end. auto.
  - match goal with R : rounds _ _ _ _ _ _ _ _ _ _ |- _ => rewrite (undo_closed_rounds _ _ _ _ _ _ _ _ _ _ _ R) end. auto.
Qed.

Lemma find_front (w l m : list (nat * nat)) f : find l f = find m f -> find (w ++ l) f = find (w ++ m) f.
Proof. induction w as [|[g v] w IH]; simpl; auto. intros E. destruct (Nat.eqb f g); auto. Qed.

(* The same answer, what it told and the checks kept, from the same
   place: the asker goes on alike. The cells the question made are named
   under it, so they are in what it told. *)
Theorem answer_and_change_suffice s t q us r s1 t1 w k o s2 :
  alike s t ->
  asked improve final cells_of rule declare s (Ruled q us) (Gives r) s1 -> asked improve final cells_of rule declare t (Ruled q us) (Gives r) t1 ->
  facts s1 = w ++ facts s -> facts t1 = w ++ facts t -> place s1 = place t1 ->
  waiting s1 = waiting t1 ->
  run improve final cells_of rule declare s1 (k r) o s2 -> exists t2, run improve final cells_of rule declare t1 (k r) o t2 /\ alike s2 t2.
Proof.
  intros A H1 H2 F1 F2 C W R.
  apply (readings_decide improve final cells_of rule declare s1 (k r) o s2 t1 R).
  destruct (asked_frame _ _ _ _ H1) as [S1 [X1 [O1 M1]]]. destruct (asked_frame _ _ _ _ H2) as [S2 [X2 [O2 M2]]].
  destruct A as [Ff [Fc [Fs [Fx [Fo [Fw Fm]]]]]].
  split; [intros f; rewrite F1, F2; apply find_front; auto |].
  split; [exact C |]. split; [congruence |]. split; [congruence |]. split; [congruence |]. split; congruence.
Qed.

End Effects.

(* The inner question reads the type of variable 0; where it is 1 it tells
   a fact its block owns, in the frame its rule opens, and in both scopes
   it answers 0. The asker then reads that fact: it is there in one scope
   and the asker waits in the other. *)
Definition block_of_s := key_of 0 [Binding 1 None None].

Definition tells_where_one : nat -> prog :=
  fun _ => Attempt (Ask (TypeAt 0) (fun r => match r with Ok 1 => Tell (Owned block_of_s 0) 1 (Ret (Ok 0)) | _ => Ret (Ok 0) end)) Ret.

Definition asks_then_reads : prog := Ask (Ruled 0 [0]) (fun _ => Ask (Final (Owned block_of_s 0)) Ret).

Definition plain_question : nat -> declared :=
  fun _ => Declared One (fun a b => if Nat.eqb a b then Some a else None) (fun _ => true) None 0.

Theorem answer_alone_is_not_enough :
  let all_final := fun (_ _ : nat) => true in
  let same := fun (_ a b : nat) => if Nat.eqb a b then Some a else None in
  let no_cells := fun (_ : nat) => @nil nat in
  let s := State [] [0] [Binding 1 None None] [] [] [] [] in
  let t := State [] [0] [Binding 2 None None] [] [] [] [] in
  run same all_final no_cells tells_where_one plain_question s asks_then_reads (Gives (Ok 1))
    (State [(fact_code (Owned block_of_s 0), 1)] [1] [Binding 1 None None] [] [] [] []) /\
  run same all_final no_cells tells_where_one plain_question t asks_then_reads
    (Stops (Waits (fact_code (Owned block_of_s 0)))) (with_place t [1]).
Proof.
  cbv zeta. split;
    (apply (budget_only_refuses _ _ _ _ _ false eq_refl 50 (TRun asks_then_reads)); [vm_compute; reflexivity | discriminate]).
Qed.
