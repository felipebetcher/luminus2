(* `propagation_ends_alike` is false as stated, for a language that keeps
   its laws wherever one does.

   `alike` reads where a fact came from (`told_by`, as a set), but a tell
   that does not raise a fact's value leaves the layer as it is, and the
   sources of the teller with it (`told_in`). Two actions told the same
   value of one fact, from two places: whichever tells first is the
   fact's source at rest. The two runs end at rest, fault free, with no
   head in any class, and are not alike.

   The language: [L]'s values, holes, heads and equation, so its laws are
   [L]'s; facts joined by the larger word; a block's question that tries a
   body posting two actions, each telling [Fact 0] the value 7.

   So `alike_from_the_fixed_point` cannot hold of it at every reached
   start where soundness, completeness and the frontier do: the fixed
   point reads a fact by its value alone (`covered`), and `alike` by its
   sources too. *)
From Stdlib Require Import List Arith Lia Relations Permutation Setoid.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.Assembly fixpoint.lemmas.Assembly.
Import ListNotations.

Lemma Forall2_In_left_ex {A B} (R : A -> B -> Prop) l1 l2 x :
  Forall2 R l1 l2 -> In x l1 -> exists y, In y l2 /\ R x y.
Proof.
  intros F; induction F as [|a b l1 l2 Hab _ IH]; intros H; [destruct H|].
  destruct H as [<-|H]; [exists b; split; [now left|exact Hab]|].
  destruct (IH H) as (y & Hy & Ry). exists y. split; [now right|exact Ry].
Qed.

Definition larger (a b : value) : value := match a, b with Value x, Value y => Value (Nat.max x y) end.

Definition two_tellers (L : language) : language :=
  Language (shape_of L) (rebuild L) (of_hole L)
           (fun _ a b => Some (larger a b)) (fun _ _ => false) (fun _ => None) (fun _ => Block 1)
           (fun _ => Attempt (Post (Action 1) (Post (Action 2) (Ret (Ok (Value 0))))) (fun r => Ret r))
           (answer_join L) (fun _ => None) (fun _ => Question 0)
           (fun _ => TellFact (Fact 0) (Value 7) (Ret (Ok (Value 0)))) (fun _ => 0)
           (fun a => match a with Action n => Some (Place n 0 0) end) (fun _ => false)
           (equation L) (value_before L) (action_before L).

Section TwoTellers.
Variable L : language.
Local Abbreviation M := (two_tellers L).

(* ------------------------------------------------------------ its laws are L's *)

Lemma runs_alike n s g b p told made : run_in M n s g b p told made = run_in L n s g b p told made.
Proof.
  revert p told made. induction n as [|n IH]; intros p told made; [reflexivity|].
  destruct p as [[]| | | | | x k | | | | | | | | | |]; cbn [run_in]; try reflexivity; apply IH.
Qed.

Lemma equation_runs_alike s g a b : equation_run M s g a b = equation_run L s g a b.
Proof. apply runs_alike. Qed.

Lemma two_tellers_laws : laws L -> laws M.
Proof.
  intros [(H1 & H2 & H3 & H4 & _ & _ & _ & _ & _ & Ha & Hv & Hc) He]. split.
  - refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj _ (conj _ (conj _ (conj _ (conj Ha (conj Hv Hc))))))))))).
    + intros f [a]; cbn. now rewrite Nat.max_id.
    + intros f [a] [b]; cbn. now rewrite Nat.max_comm.
    + intros f [a] [b] [c]; cbn. now rewrite Nat.max_assoc.
    + intros f v w u E; discriminate.
    + intros f z E; discriminate.
  - unfold equation_law. setoid_rewrite equation_runs_alike. exact He.
Qed.

(* ------------------------------------------------------------ the two runs *)

Definition pick (s : state) (k : nat) : state := nth k (map (step_ends M) (propagation_steps M s)) s.

(* The steps [ks] from [s], each taken where nothing has faulted. *)
Fixpoint walk_ok (s : state) (ks : list nat) : bool :=
  match ks with
  | [] => true
  | k :: rest => match faulted s, fault_now M s with
                 | None, None => Nat.ltb k (length (propagation_steps M s)) && walk_ok (pick s k) rest
                 | _, _ => false
                 end
  end.

Lemma walk_ok_propagates s ks : walk_ok s ks = true -> propagates M s (fold_left pick ks s).
Proof.
  revert s; induction ks as [|k ks IH]; intros s H; [apply rt_refl|].
  cbn [walk_ok] in H. destruct (faulted s) eqn:F; [discriminate|]. destruct (fault_now M s) eqn:N; [discriminate|].
  apply andb_prop in H. destruct H as [Hk H]. apply Nat.ltb_lt in Hk.
  apply rt_trans with (pick s k); [apply rt_step|now apply IH].
  split; [split; assumption|]. apply nth_In. now rewrite length_map.
Qed.

Definition s0 := start M Running [Block 1] [].
(* The question asked, the body tried, the two actions posted; then the
   action of place 2 tells first, or the one of place 1; then every task
   runs to its end. *)
Definition first_two := fold_left pick [0; 0; 0; 0; 1; 0; 0; 0; 0] s0.
Definition first_one := fold_left pick [0; 0; 0; 0; 2; 0; 0; 0; 0] s0.

(* What the try [[1;1]] holds of [Fact 0] at rest. *)
Definition told_there (s : state) := option_map (fun h => assoc fact_eqb (facts h) (Fact 0)) (find (fun h => same_path (gid h) [1; 1]) (groups s)).
Definition from (n : nat) := Told (Value 7) [FromRun (Some (Place n 0 0))].

Lemma at_rest_alone s : propagation_steps M s = [] -> forall s', ~ propagation_step M s s'.
Proof. intros E s' [_ H]. rewrite E in H. exact H. Qed.

Lemma no_equations_no_heads s :
  laws L -> Forall (fun h => equations h = []) (groups s) -> one_head_each M s.
Proof.
  intros [(H1 & _) _] Hall g x.
  assert (E : store_at s g = []).
  { unfold store_at. induction (chain s g) as [|h l IH]; [reflexivity|]. cbn. rewrite IH, app_nil_r.
    unfold layer_equations. destruct (find_group s h) as [k|] eqn:F; [|reflexivity].
    apply find_some in F. apply (proj1 (Forall_forall _ _) Hall), F. }
  unfold heads_of, class_values, class_of. rewrite E. cbn. rewrite H1. cbn. auto.
Qed.

Lemma ends_hold_no_heads : laws L -> one_head_each M first_two /\ one_head_each M first_one.
Proof. intros Hl; split; apply (no_equations_no_heads _ Hl); vm_compute; repeat constructor. Qed.

Theorem propagation_ends_alike_fails : laws L -> ~ propagation_ends_alike M.
Proof.
  intros Hl Hends.
  destruct (ends_hold_no_heads Hl) as [O2 O1].
  assert (A : alike first_two first_one).
  { apply (Hends s0 first_two first_one (two_tellers_laws Hl)).
    - exists Running, [Block 1], []. apply rt_refl.
    - reflexivity.
    - apply walk_ok_propagates. vm_compute. reflexivity.
    - apply at_rest_alone. vm_compute. reflexivity.
    - vm_compute. split; reflexivity.
    - exact O2.
    - apply walk_ok_propagates. vm_compute. reflexivity.
    - apply at_rest_alone. vm_compute. reflexivity.
    - vm_compute. split; reflexivity.
    - exact O1. }
  destruct A as (_ & (gs & P & F) & _).
  assert (T2 : told_there first_two = Some (Some (from 2))) by (vm_compute; reflexivity).
  unfold told_there in T2. destruct (find _ (groups first_two)) as [h|] eqn:Fh; [|discriminate].
  injection T2 as T2. apply find_some in Fh. destruct Fh as [Hh Gh].
  destruct (Forall2_In_left_ex _ _ _ _ F Hh) as (k & Hk & (Gk & _ & _ & _ & Fk & _)).
  apply (Permutation_in _ (Permutation_sym P)) in Hk.
  assert (O : Forall (fun k => same_path (gid k) [1; 1] = true -> assoc fact_eqb (facts k) (Fact 0) = Some (from 1))
                     (groups first_one)).
  { vm_compute. repeat constructor; intros E; first [discriminate E | reflexivity]. }
  rewrite Forall_forall in O. specialize (O k Hk). rewrite <- Gk in O. specialize (O Gh).
  specialize (Fk (Fact 0)). rewrite T2, O in Fk. destruct Fk as (_ & I & _).
  destruct (I (FromRun (Some (Place 2 0 0))) (or_introl eq_refl)) as [E|[]]. discriminate E.
Qed.
(* Where the fixed point is alike at every start, propagation ends alike;
   it does not, so the fixed point's three parts and its last step cannot
   all hold. *)
Theorem alike_from_the_fixed_point_fails_somewhere :
  laws L -> alike_from_the_fixed_point M ->
  ~ (forall s, reached M s -> mode_of s = Running -> soundness M s /\ completeness M s /\ rest_is_frontier M s).
Proof.
  intros Hl Halike Hall. apply (propagation_ends_alike_fails Hl). apply ends_from_the_fixed_point_holds.
  intros s Hr Hm. destruct (Hall s Hr Hm) as (So & Co & Fr). exact (Halike s So Co Fr).
Qed.
End TwoTellers.
