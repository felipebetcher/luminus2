(* `covered_refl` and `covered_transitive` are false as stated, for every
   language that keeps its laws.

   An equality its rule decided is covered by the decision the view reads
   (`decision_of`), the first in the view's store. A well-formed state
   with no clash may still hold two decisions of one hole in a view that
   has not failed: `clash_free` bounds a fact's values, not a hole's
   decisions. Then the decision read is one of the two, and the other
   equality is not covered.
   - `covered_refl`: Root holds [x = y2] then [x = y1]; its own item
     [x = y1] is not covered.
   - `covered_transitive`: [s1] holds [x = y1] at Root, so the view of
     group [1] reads it. [s2] adds [x = y2] in [1]'s own layer. [s2]
     covers every item of [s1], since Root's view still reads [x = y1],
     but [1]'s view now reads [x = y2].

   `covered_transitive` fails a second way. An equality its rule decided
   that names no hole is covered by anything (`covered` reads `True`), but
   it joins its two sides in the view's closure. [s1] holds such an
   equality of two values of different heads at Root, so their equality
   not decided by rule is covered by [s1]; [s2] holds nothing, and covers
   every item of [s1].

   `covered_refl` fails a second way. A layer's items are every entry it
   keeps of a fact, but `held` reads the first entry alone, and nothing
   asks an older entry to be below it. Of two values of a lawful join,
   one is not below the other, so Root keeping the other first leaves its
   older entry uncovered. *)
From Stdlib Require Import List.
From Proof Require Import Engine EngineStatements EngineLayer1 fixpoint.Information fixpoint.lemmas.Covering.
Import ListNotations.

Definition decided_x := Described (Block 0) (Decides 0).
Definition first_value := Described (Block 0) (Opened 1).
Definition second_value := Described (Block 0) (Opened 2).

Section TwoDecisions.
Variable L : language.

Definition decision (y : hole) := Equality (of_hole L decided_x) (of_hole L y) [] true.
Definition root_holding (es : list equality) := Group [] [] Root None [] es [] [] None [] [] [] [] [].
Definition inner_holding (es : list equality) := Group [1] [] Frame None [] es [] [] None [] [] [] [] [].
Definition holding (gs : list group) := State [] gs [] [] [] [] [] None Running.

Definition both_at_root := holding [root_holding [decision second_value; decision first_value]].
Definition outer_only := holding [inner_holding []; root_holding [decision first_value]].
Definition inner_too := holding [inner_holding [decision second_value]; root_holding [decision first_value]].

Section Laws.
Hypothesis Hl : laws L.

Lemma shape_hole x : shape_of L (of_hole L x) = IsHole x.
Proof. apply (proj1 (proj1 Hl)). Qed.

Lemma hole_apart x y : x <> y -> of_hole L x <> of_hole L y.
Proof. intros N E. apply N. pose proof (shape_hole x) as A. rewrite E, shape_hole in A. now injection A. Qed.

Lemma decided_side_decision y : decided_side L (decision y) = Some (decided_x, of_hole L y).
Proof. unfold decided_side, decision; cbn. now rewrite shape_hole. Qed.

(* The view of a store whose first decision of [x] is [y] reads [y]. *)
Lemma decision_first y rest g s :
  store_at s g = decision y :: rest -> decision_of L s g decided_x = Some (of_hole L y).
Proof. intros E. unfold decision_of. rewrite E. unfold is_side, decision. cbn -[value_eqb]. rewrite value_eqb_refl. cbn -[value_eqb]. rewrite ?value_eqb_refl. reflexivity. Qed.

(* A state of these groups, which hold no fact and no cycle, is well
   formed and has no clash. *)
Lemma no_cycle s g : (forall e, In e (store_at s g) -> exists y, e = decision y) -> cycle_in L s g = None.
Proof.
  intros H. unfold cycle_in.
  induction (store_at s g) as [|e es IH]; [reflexivity|]. cbn.
  destruct (H e (or_introl eq_refl)) as [y ->]. cbn. rewrite !shape_hole.
  apply IH. intros e' He'. apply H. now right.
Qed.

Lemma no_clash s : (forall h, In h (groups s) -> facts h = []) -> clash_free L s.
Proof.
  intros H g f _. exists (Value 0). intros x v _ A.
  unfold layer_facts in A. destruct (find_group s x) as [h|] eqn:F; [|discriminate].
  apply find_some in F. rewrite (H h (proj1 F)) in A. discriminate.
Qed.
End Laws.

Theorem covered_refl_fails : laws L -> ~ covered_refl L.
Proof.
  intros Hl H.
  assert (W : wf L both_at_root).
  { unfold wf, well_formed. cbn -[cycle_in refutation].
    unfold root_without_cycle. rewrite no_cycle; [reflexivity|exact Hl|].
    cbn. intros e [<-|[<-|[]]]; eexists; reflexivity. }
  assert (C : clash_free L both_at_root) by (apply no_clash; intros h [<-|[]]; reflexivity).
  destruct (H both_at_root (IEquality [] (decision first_value)) Hl W C) as [(g & G & F)|D].
  - cbn; tauto.
  - injection G as <-. discriminate F.
  - cbn [covered by_rule] in D. rewrite (decided_side_decision Hl) in D. cbn [by_rule decision] in D.
    rewrite (decision_first second_value [decision first_value]) in D by reflexivity.
    injection D as D. apply (hole_apart Hl second_value first_value); [discriminate|exact D].
Qed.

Theorem covered_transitive_fails : laws L -> ~ covered_transitive L.
Proof.
  intros Hl H.
  assert (W : forall s, s = outer_only \/ s = inner_too -> wf L s).
  { intros s [->| ->]; unfold wf, well_formed; cbn -[cycle_in refutation];
      unfold root_without_cycle, refuted_failed, refutation; cbn -[cycle_in];
      repeat match goal with |- context [cycle_in L ?s ?g] =>
        rewrite (no_cycle Hl s g) by (cbn; intros e He; repeat destruct He as [<-|He]; solve [eexists; reflexivity | contradiction]) end;
      reflexivity. }
  assert (B : below L outer_only inner_too).
  { intros i Hi. right. cbn in Hi.
    destruct Hi as [<-|[<-|[<-|[]]]]; cbn; [tauto|tauto|].
    rewrite (decided_side_decision Hl). apply (decision_first first_value []). reflexivity. }
  assert (Cov : covered L outer_only (IEquality [1] (decision first_value))).
  { right. cbn [by_rule]. rewrite (decided_side_decision Hl). apply (decision_first first_value []). reflexivity. }
  assert (NC : clash_free L inner_too)
    by (apply no_clash; intros h Hh; cbn in Hh; repeat destruct Hh as [<-|Hh]; solve [reflexivity | contradiction]).
  destruct (H outer_only inner_too _ Hl (W _ (or_introl eq_refl)) (W _ (or_intror eq_refl))
              NC
              B Cov) as [(g & G & F)|D].
  - injection G as <-. discriminate F.
  - cbn [by_rule] in D. rewrite (decided_side_decision Hl) in D. cbn [by_rule decision] in D.
    rewrite (decision_first second_value [decision first_value]) in D by reflexivity.
    injection D as D. apply (hole_apart Hl second_value first_value); [discriminate|exact D].
Qed.

Definition two_heads (h : nat) := rebuild L (Head h) [].
Definition no_hole_decision := Equality (two_heads 0) (two_heads 1) [] true.
Definition no_hole_equality := Equality (two_heads 0) (two_heads 1) [] false.
Definition holding_no_hole_decision := holding [root_holding [no_hole_decision]].
Definition holding_nothing := holding [root_holding []].

Theorem covered_transitive_fails_where_a_decision_names_no_hole : laws L -> ~ covered_transitive L.
Proof.
  intros Hl H. pose proof (proj1 (proj2 (proj1 Hl))) as H2.
  assert (Apart : two_heads 1 <> two_heads 0).
  { intros E. pose proof (H2 (Head 1) []) as A. unfold two_heads in E. rewrite E, H2 in A. discriminate A. }
  assert (W1 : wf L holding_no_hole_decision).
  { unfold wf, well_formed. cbn -[cycle_in refutation]. unfold root_without_cycle, refuted_failed, refutation.
    cbn -[cycle_in]. unfold cycle_in. cbn. unfold two_heads. rewrite !H2. reflexivity. }
  assert (W2 : wf L holding_nothing) by reflexivity.
  assert (C : clash_free L holding_nothing).
  { intros g f _. exists (Value 0). intros x v _ A. unfold layer_facts in A.
    destruct (find_group _ x) as [h|] eqn:F; [|discriminate]. apply find_some in F as [[<-|[]] _]. discriminate. }
  assert (B : below L holding_no_hole_decision holding_nothing).
  { intros i Hi. cbn in Hi. destruct Hi as [<-|[<-|[]]]; right; [cbn; tauto|].
    cbn [by_rule]. unfold decided_side, no_hole_decision, two_heads. cbn. rewrite !H2. exact I. }
  assert (Cov : covered L holding_no_hole_decision (IEquality [] no_hole_equality)).
  { right. cbn [by_rule]. unfold same_class, class_of. apply existsb_exists. exists (two_heads 1).
    split; [|apply value_eqb_refl]. apply (in_class_in _ no_hole_decision). cbn. now left. }
  destruct (H _ _ _ Hl W1 W2 C B Cov) as [(g & G & F)|D].
  - injection G as <-. discriminate F.
  - cbn [by_rule] in D. unfold same_class, class_of, class_in, store_at in D. cbn -[value_eqb] in D.
    rewrite (value_eqb_false _ _ Apart) in D. discriminate D.
Qed.
End TwoDecisions.

Section OlderEntry.
Variable L : language.

Definition fact_zero := Fact 0.
Definition keeping (newer older : value) :=
  State [] [Group [] [] Root None [(fact_zero, Told newer []); (fact_zero, Told older [])] [] [] [] None [] [] [] [] []]
        [] [] [] [] [] None Running.

(* Two values of which the second is not below the first: if [1] is
   below [0], [0] is not below [1], the join being commutative. *)
Lemma one_not_below : laws L ->
  exists newer older, join L fact_zero (holds (Told older [])) (holds (Told newer [])) <> Some newer.
Proof.
  intros [(_ & _ & _ & _ & _ & Hc & _) _].
  destruct (join L fact_zero (Value 1) (Value 0)) as [[n]|] eqn:E.
  - destruct n as [|n].
    + exists (Value 1), (Value 0). cbn [holds]. rewrite Hc, E. congruence.
    + exists (Value 0), (Value 1). cbn [holds]. rewrite E. congruence.
  - exists (Value 0), (Value 1). cbn [holds]. rewrite E. discriminate.
Qed.

Theorem covered_refl_fails_where_a_layer_keeps_an_older_value : laws L -> ~ covered_refl L.
Proof.
  intros Hl H. destruct (one_not_below Hl) as (newer & older & N).
  assert (W : wf L (keeping newer older)) by reflexivity.
  assert (C : clash_free L (keeping newer older)).
  { intros g f _. exists newer. intros x v Hx A.
    unfold layer_facts in A. destruct (find_group _ x) as [h|] eqn:F; [|discriminate].
    apply find_some in F. destruct F as [[<-|[]] _]. cbn in A.
    destruct (fact_eqb f fact_zero); [|discriminate A].
    injection A as <-. apply (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 Hl)))))). }
  destruct (H (keeping newer older) (IFact [] fact_zero (Told older [])) Hl W C) as [(g & G & F)|(w & Hw & J)].
  - cbn; tauto.
  - injection G as <-. discriminate F.
  - cbn in Hw. injection Hw as <-. exact (N J).
Qed.
End OlderEntry.
