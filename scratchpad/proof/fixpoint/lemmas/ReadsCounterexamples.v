(* Why `rises` takes `chain_unfailed` (Information.v): for every
   language that keeps its laws, a read the less information answers, the
   more does not, every premise of `rises` as it was stated holding, with
   only the task's own group unfailed in the more. The less holds the task's group [2] under [1], and a value of
   the fact in [1]. The more has failed [1], so neither [2]'s place under
   [1] nor the value is asked of it, and holds [2] under another group
   [3], whose view holds no value. A run never reaches such a pair: a
   group's parent never moves in propagation. *)
From Stdlib Require Import List Bool PeanoNat.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.AtLeast fixpoint.lemmas.Foundations.
From Proof Require fixpoint.lemmas.Reads.
Import ListNotations.

Section ReadsCounterexample.
Variable L : language.
Hypothesis Hl : laws L.

Definition the_fact := Fact 0.
Definition reader (n : nat) :=
  Task (AtLeast the_fact (Value 0) (Ret (Ok (Value 0)))) [] [] [2] [0] (Block n) (Own (Block n)) [].
(* The less: [2] under [1], under Root; [1] holds the fact at 0. *)
Definition less (n : nat) : list item :=
  [IGroup [] [] Root None; IGroup [1] [] Frame None; IGroup [2] [1] Frame None;
   IFact [1] the_fact (Told (Value 0) []); ITask (reader n)].
(* The more: [1] failed, [2] under [3], under Root. *)
Definition more : list item :=
  [IGroup [] [] Root None; IGroup [1] [] Frame None; IMain [1] Failed []; IGroup [3] [] Frame None;
   IGroup [2] [3] Frame None].

Lemma more_groups : groups (state_of more) =
  [Group [] [] Root None [] [] [] [] None [] [] [] [] [] None; Group [1] [] Frame None [] [] [] [] (Some Failed) [] [] [] [] [] None;
   Group [3] [] Frame None [] [] [] [] None [] [] [] [] [] None; Group [2] [3] Frame None [] [] [] [] None [] [] [] [] [] None].
Proof. reflexivity. Qed.

Lemma more_bare h : In h (groups (state_of more)) ->
  facts h = [] /\ equations h = [] /\ met_here h = [].
Proof. rewrite more_groups. intros H. repeat (destruct H as [<-|H]; [repeat split|]). destruct H. Qed.

Lemma more_layers s x : groups s = groups (state_of more) ->
  layer_facts s x = [] /\ layer_equations s x = [].
Proof.
  intros G. unfold layer_facts, layer_equations. destruct (find_group s x) as [h|] eqn:F; [|split; reflexivity].
  apply find_group_some in F as [Hh _]. rewrite G in Hh. now destruct (more_bare h Hh) as (-> & -> & _).
Qed.

Lemma more_unmarked s g x : groups s = groups (state_of more) -> conflicting_in L s g x = false.
Proof.
  intros G. unfold conflicting_in, marked, marked_as, entries_around.
  rewrite Reads.flat_map_none; [reflexivity|]. intros y. destruct (find_group s y) as [h|] eqn:F; [|reflexivity].
  apply find_group_some in F as [Hh _]. rewrite G in Hh. now destruct (more_bare h Hh) as (_ & _ & ->).
Qed.

Lemma more_quiet : quiet L (state_of more).
Proof.
  split; [intros g x; now apply more_unmarked|].
  intros g f _. exists (Value 0). intros x v _ A. rewrite (proj1 (more_layers _ x eq_refl)) in A. discriminate A.
Qed.

Lemma more_one_head : one_head_each L (state_of more).
Proof.
  intros g x. unfold heads_of, class_values, class_of.
  assert (S : store_at (state_of more) g = []).
  { unfold store_at. apply Reads.flat_map_none. intros y. exact (proj2 (more_layers _ y eq_refl)). }
  rewrite S. cbn. rewrite (proj1 (proj1 Hl)). cbn. auto.
Qed.

Lemma less_steps n : owner L the_fact = Block n ->
  exists s', step_task L (with_tasks (state_of (less n)) [reader n]) 0 (reader n) = Some s'.
Proof.
  intros Ow. pose proof Hl as ((_ & _ & _ & _ & Hi & _) & _).
  unfold step_task, read, seen. cbn -[join owner]. rewrite Ow. cbn -[join]. rewrite Nat.eqb_refl. cbn -[join].
  rewrite Hi. cbn. eexists; reflexivity.
Qed.

Lemma more_waits n : step_task L (with_tasks (state_of more) [reader n]) 0 (reader n) = None.
Proof. unfold step_task, read, seen. cbn -[owner]. destruct (_ || _); reflexivity. Qed.

(* `rises` as it was stated: the task's own group unfailed in the more. *)
Definition rises_own_group_unfailed (P : prog -> Prop) : Prop :=
  forall I J t s', laws L -> P (program t) ->
    (forall j, In j I -> (forall u, j <> ITask u) ->
       (forall g x, item_group j = Some g -> In x (chain (state_of I) g) -> failed_at (state_of J) x = false) ->
       covered L (state_of J) j) ->
    failed_at (state_of J) (group_of t) = false ->
    wf L (with_tasks (state_of I) [t]) -> wf L (with_tasks (state_of J) [t]) -> quiet L (state_of J) -> one_head_each L (state_of J) ->
    step_task L (with_tasks (state_of I) [t]) 0 t = Some s' ->
    exists s'', step_task L (with_tasks (state_of J) [t]) 0 t = Some s''.

Theorem rises_at_least_fails : ~ rises_own_group_unfailed is_at_least.
Proof.
  intros H. destruct (owner L the_fact) as [n] eqn:Ow.
  destruct (less_steps n Ow) as (s' & Hs).
  destruct (H (less n) more (reader n) s' Hl) as (s'' & E).
  - do 3 eexists; reflexivity.
  - (* each item of the less not covered has its group failed in the more, or lies under [1] *)
    intros j Hj Hnt Hf. destruct Hj as [<-|[<-|[<-|[<-|[<-|[]]]]]].
    + right. cbn. tauto.
    + exfalso. specialize (Hf [1] [1] eq_refl ltac:(cbn; tauto)). discriminate Hf.
    + exfalso. specialize (Hf [2] [1] eq_refl ltac:(cbn; tauto)). discriminate Hf.
    + exfalso. specialize (Hf [1] [1] eq_refl ltac:(cbn; tauto)). discriminate Hf.
    + exfalso. eapply Hnt; reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact more_quiet.
  - exact more_one_head.
  - exact Hs.
  - rewrite more_waits in E. discriminate E.
Qed.
End ReadsCounterexample.
