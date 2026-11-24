(* Four statements of `Tell` and `Ret` are false as stated, for every
   language that keeps its laws, on well-formed states.
   - `rises_tell`: a tell walks its value for the holes it names, and
     waits where the walk is cut short; the walk's limit grows with the
     equations of the view. More information may hold the same classes by
     fewer equations, so a value the less information walks whole, the
     more cuts short, and the tell waits there.
   - `grows_tell`: as `ends_grow` (FoundationsCounterexamples.v), a layer
     that keeps an older entry of a fact below its first holds an item
     `held` does not read; a tell in an equation's run changes no group.
   - `sound_ret`, `grows_ret`: a return whose top frame is a block's,
     above another frame, is a task's step (`step_task` waits only on a
     block's frame alone) that keeps the block's group (`keep`). Keeping
     moves every other task of the group to the group around: the state
     the items hold has no such task to move, and no state covers the
     task moved by the one it was. *)
From Stdlib Require Import List PeanoNat.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.Ret fixpoint.Tell
  fixpoint.lemmas.Assembly fixpoint.lemmas.FoundationsCounterexamples EngineLayer1.
Import ListNotations.

Section Counterexamples.
Variable L : language.

Definition x : hole := Described (Block 0) (Opened 0).
(* A hole under [k] heads of one part. *)
Definition deep (k : nat) : value := Nat.iter k (fun v => rebuild L (Head 0) [v]) (of_hole L x).

Lemma holes_in_deep : value_laws L -> forall k n, holes_in L n (deep k) = if Nat.ltb k n then Some [x] else None.
Proof.
  intros Hv k. induction k as [|k IH]; intros [|n]; try reflexivity.
  - change (deep 0) with (of_hole L x). cbn [holes_in]. now rewrite (proj1 Hv).
  - change (deep (S k)) with (rebuild L (Head 0) [deep k]). cbn [holes_in].
    rewrite (proj1 (proj2 Hv)). cbn [fold_right]. rewrite IH.
    change (Nat.ltb (S k) (S n)) with (Nat.ltb k n). destruct (Nat.ltb k n); reflexivity.
Qed.

(* ------------------------------------------------------------ rises_tell *)

Definition same_x : equality := Equality (of_hole L x) (of_hole L x) [] false.
Definition telling_deep : task :=
  Task (Tell x (deep 100) (Ret (Ok (Value 0)))) [] [] [] [0] (Block 0) (Own (Block 0)) [].
(* Root made [x]; the less information holds also [x = x], which the more
   holds by the closure alone. *)
Definition less : list item := [IGroup [] [] Root None; IEquality [] same_x; IMade [] x; ITask telling_deep].
Definition more : list item := [IGroup [] [] Root None; IMade [] x; ITask telling_deep].

Lemma task_alike_refl t : task_alike t t.
Proof. repeat split; apply incl_refl. Qed.

Theorem rises_tell_fails : laws L -> ~ rises_tell L.
Proof.
  intros Hl H. unfold rises_tell, rises in H. destruct Hl as [Hv He].
  assert (Hshape := proj1 Hv).
  assert (Hcov : forall j, In j less -> covered L (state_of more) j).
  { intros j Hj. right. destruct Hj as [<-|[<-|[<-|[<-|[]]]]].
    - cbn; tauto.
    - apply same_class_same.
    - cbn; tauto.
    - exists telling_deep. split; [cbn; tauto|apply task_alike_refl]. }
  assert (Hquiet : quiet L (state_of more)).
  { split.
    - intros g y. unfold conflicting_in. apply existsb_false. intros h.
      unfold find_group. cbn. destruct h; reflexivity.
    - intros g f _. exists (Value 0). intros y v _ Hy. unfold layer_facts, find_group in Hy. cbn in Hy.
      destruct y; discriminate. }
  assert (Hone : one_head_each L (state_of more)).
  { intros g y.
    assert (Hst : store_at (state_of more) g = []).
    { unfold store_at. generalize (chain (state_of more) g). intros l. induction l as [|h l IH]; [reflexivity|].
      cbn [flat_map]. rewrite IH. unfold layer_equations, find_group. cbn.
      destruct h; reflexivity. }
    unfold heads_of, class_values, class_of. rewrite Hst. cbn. rewrite Hshape. cbn. auto. }
  assert (Hwf_less : wf L (with_tasks (state_of less) [telling_deep])).
  { unfold wf, well_formed. cbn -[cycle_in]. unfold root_without_cycle, cycle_in. cbn. rewrite Hshape. reflexivity. }
  assert (Hwf_more : wf L (with_tasks (state_of more) [telling_deep])) by reflexivity.
  assert (Hdeep := holes_in_deep Hv 100).
  destruct (step_task L (with_tasks (state_of less) [telling_deep]) 0 telling_deep) as [s'|] eqn:Hs.
  - destruct (H less more telling_deep s' (conj Hv He)) as [s'' Hs'']; try assumption; try reflexivity.
    + now exists x, (deep 100), (Ret (Ok (Value 0))).
    + revert Hs''. unfold step_task. cbn -[holes_in equate deep]. rewrite Hdeep. discriminate.
  - revert Hs. unfold step_task. cbn -[holes_in equate deep]. rewrite Hdeep. discriminate.
Qed.

(* ------------------------------------------------------------ grows_tell *)

(* A tell of an equation's run, in Root, which holds [latest] of a fact
   above [older]. *)
Definition kept_tell : task :=
  Task (Tell x (Value 0) (Ret (Ok (Value 0)))) [EquationOf (Value 0) (Value 1) None []] [] [] [0] (Block 0) (Own (Block 0)) [].
Definition falling_tell (latest older : value) : state :=
  State [kept_tell] [falling_root latest older] [] [] [] [] [] None Running.

Theorem grows_tell_fails : laws L -> ~ grows_tell L.
Proof.
  intros Hl H. destruct (one_falls L Hl) as (a & b & N).
  set (t' := Task (Ret (Ok (Value 0))) [EquationOf (Value 0) (Value 1) None [(of_hole L x, Value 0)]] [] [] [0]
                  (Block 0) (Own (Block 0)) []).
  assert (Hc : covered L (step_ends L (replace (falling_tell a b) 0 [t'])) (IFact [] fact_zero (Told b []))).
  { apply (H (falling_tell a b) 0 kept_tell); try reflexivity; try assumption.
    - now exists x, (Value 0), (Ret (Ok (Value 0))).
    - cbn; tauto.
    - discriminate. }
  destruct Hc as [[g [Hg Hf]]|[w [Hw J]]]; [injection Hg as <-; discriminate Hf|].
  cbn in Hw; injection Hw as <-. exact (N J).
Qed.

(* ------------------------------------------------------------ sound_ret, grows_ret *)

Definition root : group := Group [] [] Root None [] [] [] [] None [] [] [] [] [].
Definition block_group : group := Group [1] [] (OfBlock (Block 0)) None [] [] [] [] None [] [] [] [] [].
(* A return to a block's frame over an action's, and another task of the
   block's group. *)
Definition returning : task :=
  Task (Ret (Ok (Value 0))) [BlockOf (Block 0); ActionOf (Action 0)] [] [1] [0; 1] (Block 0) (Own (Block 0)) [].
Definition other : task := Task (Ret (Ok (Value 0))) [] [] [1] [2; 1] (Block 0) (Own (Block 0)) [].
Definition kept_state : state := State [returning; other] [root; block_group] [] [] [] [] [] None Running.
(* The other task, moved to Root by the keeping. *)
Definition moved_other : task := moved other [].

Lemma kept_state_wf : wf L kept_state.
Proof. reflexivity. Qed.

Lemma returning_steps : step_task L kept_state 0 returning = Some (back_to L kept_state 0 returning (Ok (Value 0))).
Proof. reflexivity. Qed.

Lemma moved_after : In (ITask moved_other) (items_of (step_ends L (back_to L kept_state 0 returning (Ok (Value 0))))).
Proof. cbn. tauto. Qed.

Theorem sound_ret_fails : laws L -> ~ sound_ret L.
Proof.
  intros Hl H.
  destruct (H kept_state 0 returning _ Hl eq_refl kept_state_wf eq_refl (ex_intro _ _ eq_refl) returning_steps)
    as [s'' [Hs Hj]].
  destruct (Hj _ moved_after) as [Hin|Hin]; revert Hin.
  - cbn. intuition discriminate.
  - cbn in Hs. injection Hs as <-. cbn. intuition discriminate.
Qed.

Theorem grows_ret_fails : laws L -> ~ grows_ret L.
Proof.
  intros Hl H.
  assert (Hc : covered L (step_ends L (back_to L kept_state 0 returning (Ok (Value 0)))) (ITask other)).
  { apply (H kept_state 0 returning); try reflexivity; try assumption.
    - now exists (Ok (Value 0)).
    - cbn; tauto.
    - discriminate. }
  destruct Hc as [[g [Hg Hf]]|(u & Hu & Ha)].
  - injection Hg as <-. discriminate Hf.
  - cbn in Hu. destruct Hu as [<-|[]]. destruct Ha as (_ & _ & _ & Hg & _). discriminate Hg.
Qed.
End Counterexamples.
