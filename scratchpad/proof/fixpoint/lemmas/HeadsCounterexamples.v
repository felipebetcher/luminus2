(* Five statements of the verbs `Attempt`, `TellFact` and `Decide` are
   false as stated, for every language that keeps its laws. Each fails for
   a reason that holds for every verb of its family:
   - `local` and `grows` are over any state, and a state may name two
     groups alike. `state_of (items_of s)` then merges them, and
     `set_group` writes an edit over both (`sound_attempt_fails`,
     `grows_tell_fact_fails`).
   - `grows` fails as well where every group has a name of its own and
     every chain ends at Root: `covered` reads a fact through `held`,
     which keeps a layer inside a round provisional, so a fact told there
     is held and not covered (`grows_attempt_fails`).
   - `closed` is over any list of derivable items, which may leave out
     that a group failed. The operator then steps a task that the run
     never steps (`closed_attempt_fails`).
   - `rises` is over any two lists of items. Holding every item of the
     first does not keep the chains of its groups, so a read along a
     chain can stop answering (`rises_decide_fails`). *)
From Stdlib Require Import List PeanoNat.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.Attempt fixpoint.TellFact fixpoint.Decide.
Import ListNotations.

Section Counter.
Variable L : language.
Hypothesis Hl : laws L.

Definition b1 := Block 1.
Definition empty_group g up k m :=
  Group g up k None [] [] [] [] m [] [] [] [] [].
Definition attempt_task g := Task (Attempt (Ret (Ok (Value 0))) (fun r => Ret r)) [] [] g g b1 (Own b1) [].

(* Two groups named [5]; the first has not failed, the second has. The
   state the items hold merges them, and its first [5] has failed. *)
Definition twins := State [attempt_task [5]]
  [empty_group [5] [5] Root None; empty_group [5] [5] Root (Some Failed)] [] [] [] [] [] None Running.

Theorem sound_attempt_fails : ~ sound_attempt L.
Proof.
  intros H.
  destruct (H twins 0 (attempt_task [5]) (attempted L twins 0 (attempt_task [5]) (Ret (Ok (Value 0))) (fun r => Ret r)))
    as (s'' & Hs & _); try reflexivity; try assumption.
  - now exists (Ret (Ok (Value 0))), (fun r => Ret r).
  - vm_compute in Hs. discriminate.
Qed.
End Counter.

Section Closed.
Variable L : language.
Hypothesis Hl : laws L.

(* A failed group [1], at rest, holding an attempt. The information
   [ITask t] alone omits the failure, so the operator opens the attempt,
   and the group it opens is nowhere in the run. *)
Definition failed_one := State [attempt_task [1]] [empty_group [1] [] Frame (Some Failed)] [] [] [] [] [] None Running.

Theorem closed_attempt_fails : ~ closed_attempt L failed_one.
Proof.
  intros H.
  set (t := attempt_task [1]).
  set (s'' := attempted L (with_tasks (state_of [ITask t]) [t]) 0 t (Ret (Ok (Value 0))) (fun r => Ret r)).
  assert (Hc := H [] failed_one [ITask t] t s'' Hl eq_refl (path_here L failed_one)).
  assert (Hrest : at_rest L failed_one).
  { intros [|[|i]] u Hu; simpl in Hu; try discriminate. injection Hu as <-. vm_compute. reflexivity. }
  assert (Hfree : fault_free L failed_one) by (split; vm_compute; reflexivity).
  specialize (Hc Hrest Hfree).
  assert (Hd : forall j, In j [ITask t] -> derivable L failed_one j).
  { intros j [<-|[]]. apply from_start. simpl. right; right; left; reflexivity. }
  assert (Hcov : forall j, In j [ITask t] -> covered_by_run L failed_one [] failed_one j).
  { intros j [<-|[]]. left. left. exists [1]. split; [reflexivity|vm_compute; reflexivity]. }
  specialize (Hc Hd Hcov (or_introl eq_refl) ltac:(now exists (Ret (Ok (Value 0))), (fun r => Ret r)) eq_refl
                 (IGroup [2] [1] Frame None)).
  assert (Hin : In (IGroup [2] [1] Frame None) (IStepped t :: items_of (step_ends L s''))).
  { vm_compute. right. left. reflexivity. }
  destruct (Hc Hin) as [[[g [Hg Hf]] | Hin'] | []].
  - injection Hg as <-. vm_compute in Hf. discriminate.
  - vm_compute in Hin'. intuition discriminate.
Qed.
End Closed.

Section Grows.
Variable L : language.
Hypothesis Hl : laws L.

Definition hole0 := Described (Block 0) (Opened 0).
Definition tell_task b := Task (TellFact (Fact 1) (Value 0) (Ret (Ok (Value 0)))) [] [] [5] [5] b (Own b) [].
(* Two groups named [5], tries of the fact's block; the second made a
   hole. The tell edits the first, and `set_group` puts the edit in place
   of both, so the hole the second made is gone. *)
Definition twin_tries b := State [tell_task b]
  [empty_group [5] [5] (Try b) None; Group [5] [5] (Try b) None [] [] [hole0] [] None [] [] [] [] []]
  [] [] [] [] [] None Running.

Theorem grows_tell_fact_fails : ~ grows_tell_fact L.
Proof.
  intros H.
  remember (owner L (Fact 1)) as b eqn:Hb.
  destruct (step_task L (twin_tries b) 0 (tell_task b)) as [s'|] eqn:Hs.
  2:{ unfold step_task in Hs. cbn in Hs. unfold takes_tell in Hs. cbn in Hs. rewrite <- Hb in Hs.
      destruct b as [w]. cbn in Hs. rewrite Nat.eqb_refl in Hs. discriminate. }
  assert (Hs' := Hs). unfold step_task in Hs'. cbn in Hs'. unfold takes_tell in Hs'. cbn in Hs'. rewrite <- Hb in Hs'.
  destruct b as [w]. cbn in Hs'. rewrite Nat.eqb_refl in Hs'. injection Hs' as <-.
  assert (Hin : In (IMade [5] hole0) (items_of (twin_tries (Block w)))).
  { vm_compute. repeat (try (left; reflexivity); right). }
  assert (Hc := H (twin_tries (Block w)) 0 (tell_task (Block w)) _ Hl eq_refl eq_refl ltac:(now exists (Fact 1), (Value 0), (Ret (Ok (Value 0)))) Hs
                  ltac:(vm_compute; reflexivity) _ Hin ltac:(discriminate)).
  destruct Hc as [[g [Hg Hf]] | Hin'].
  - injection Hg as <-. vm_compute in Hf. discriminate.
  - vm_compute in Hin'. intuition discriminate.
Qed.
End Grows.

Section GrowsAttempt.
Variable L : language.
Hypothesis Hl : laws L.

(* Root, a round [3] in it, and [1] inside the round, whose layer holds
   [Fact 1] at [Value 0]; an attempt in [1]. Every group has a name of its
   own and every chain ends at Root. The attempt opens a group and
   nothing fails, but the view of [1] keeps a layer inside the round
   provisional where the round does not make the fact, so the fact the
   state holds is not covered, before the step or after it. *)
Definition round_start := attempt_task [3].
Definition told_in_a_round := State [attempt_task [1]]
  [Group [1] [3] Frame None [(Fact 1, Told (Value 0) [])] [] [] [] None [] [] [] [] [];
   empty_group [3] [] (Round (Question 0) (Value 0) round_start) None;
   empty_group [] [] Root None]
  [] [] [] [] [] None Running.

Lemma told_in_a_round_does_not_cover_it : ~ covered L told_in_a_round (IFact [1] (Fact 1) (Told (Value 0) [])).
Proof.
  intros [[g [Hg Hf]] | (w & Hw & _)].
  - cbn in Hg. injection Hg as <-. vm_compute in Hf. discriminate.
  - vm_compute in Hw. discriminate.
Qed.

Theorem grows_attempt_fails : ~ grows_attempt L.
Proof.
  intros H.
  assert (Hin : In (IFact [1] (Fact 1) (Told (Value 0) [])) (items_of told_in_a_round)).
  { vm_compute. repeat (try (left; reflexivity); right). }
  assert (Hc := H told_in_a_round 0 (attempt_task [1]) _ Hl eq_refl eq_refl
                  ltac:(now exists (Ret (Ok (Value 0))), (fun r => Ret r)) eq_refl
                  ltac:(vm_compute; reflexivity) _ Hin ltac:(discriminate)).
  destruct Hc as [[g [Hg Hf]] | (w & Hw & _)].
  - cbn in Hg. injection Hg as <-. vm_compute in Hf. discriminate.
  - vm_compute in Hw. discriminate.
Qed.
End GrowsAttempt.

Section Rises.
Variable L : language.
Hypothesis Hl : laws L.

(* [1] inside [2], and Root, which made the decided hole: a decision in
   [1] steps where [2] is not known, its chain reaching Root. Where [2]
   is known as a group of its own name that is its own group around, the
   chain of [1] stops at [2], and the decision waits. *)
Definition decided0 := DecidedHole (Block 0) 0.
Definition decide_task := Task (Decide decided0 (Value 0) (Ret (Ok (Value 0)))) [] [] [1] [1] (Block 0) (Own (Block 0)) [].
Definition less := [IGroup [1] [2] Frame None; IGroup [] [] Root None; IMade [] (decided_hole decided0); ITask decide_task].
Definition more := less ++ [IGroup [2] [2] Frame None].

Theorem rises_decide_fails : ~ rises_decide L.
Proof.
  intros H.
  set (y := decided_hole decided0).
  set (SI := with_tasks (state_of less) [decide_task]).
  set (SJ := with_tasks (state_of more) [decide_task]).
  assert (Hs : step_task L SI 0 decide_task =
               Some (decide L (replace SI 0 [stays decide_task (Ret (Ok (Value 0)))]) [1] (sources_of L decide_task) decided0 (Value 0))).
  { assert (Hf : failed_at SI [1] = false) by (vm_compute; reflexivity).
    assert (Hm : made_around SI [1] y = true) by (vm_compute; reflexivity).
    unfold step_task. cbv beta zeta iota delta [decide_task program group_of]. fold y. rewrite Hf, Hm. reflexivity. }
  assert (Hcov : forall j, In j less -> covered L (state_of more) j).
  { intros j Hj. right. destruct Hj as [<-|[<-|[<-|[<-|[]]]]]; vm_compute; repeat (try (left; reflexivity); right). }
  assert (Hone : one_head_each L (state_of more)).
  { destruct Hl as [[Hshape _] _]. intros g x.
    unfold heads_of, class_values, class_of.
    assert (Hlayer : forall h, layer_equations (state_of more) h = []).
    { intros h. unfold layer_equations, find_group.
      destruct (find _ _) as [k|] eqn:E; [|reflexivity].
      apply find_some in E as [Hk _]. vm_compute in Hk.
      repeat (destruct Hk as [Hk|Hk]; [subst k; reflexivity|]). destruct Hk. }
    assert (Hstore : store_at (state_of more) g = []).
    { unfold store_at. induction (chain (state_of more) g) as [|h l IH]; [reflexivity|]. simpl. now rewrite Hlayer, IH. }
    rewrite Hstore. simpl. rewrite Hshape. simpl. auto. }
  destruct (H less more decide_task _ Hl ltac:(now exists decided0, (Value 0), (Ret (Ok (Value 0))))
              Hcov ltac:(vm_compute; reflexivity) Hone Hs) as (s'' & Hs'').
  fold SJ in Hs''.
  assert (Hf : failed_at SJ [1] = false) by (vm_compute; reflexivity).
  assert (Hm : made_around SJ [1] y = false) by (vm_compute; reflexivity).
  revert Hs''. unfold step_task. cbv beta zeta iota delta [decide_task program group_of]. fold y. rewrite Hf, Hm. intros E; discriminate E.
Qed.
End Rises.
