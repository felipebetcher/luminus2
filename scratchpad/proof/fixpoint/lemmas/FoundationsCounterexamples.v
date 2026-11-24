(* Why `ends_grow`, `meeting_grows` and `meeting_joins` ask a well-formed
   state (`wf`), and the last a group of the state: without those
   premises, as first stated, they are false for every language that
   keeps its laws.
   - `ends_grow` and `meeting_grows` ask every item a state holds to be
     covered after the step. Over a state whose groups share a name,
     `covered` is not reflexive: the equations of the second group of a
     name are in `items_of`, but `layer_equations` reads the first. Where
     no group refutes a cycle, `step_ends` is the identity, and where the
     two sides are one already, so is `equate`.
   - `meeting_joins` asks the two sides to be one in [g]'s view. Where [g]
     is no group of the state, `add_equation` adds nothing, and the view
     of [g] holds no equation. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.Meeting fixpoint.Ends.
Import ListNotations.

Definition zero_is_one := Equality (Value 0) (Value 1) [] false.
Definition root_with (es : list equality) := Group [] [] Root None [] es [] [] None [] [] [] [] [].
(* Two groups named [[]], the second holding [0 = 1]. *)
Definition two_roots := State [] [root_with []; root_with [zero_is_one]] [] [] [] [] [] None Running.
(* No group at all. *)
Definition no_groups := State [] [] [] [] [] [] [] None Running.

Section Counterexamples.
Variable L : language.

Lemma two_roots_hold_it : In (IEquality [] zero_is_one) (items_of two_roots).
Proof. cbn; tauto. Qed.

Lemma two_roots_do_not_cover_it : ~ covered L two_roots (IEquality [] zero_is_one).
Proof. intros [[g [Hg Hf]]|H]; [injection Hg as <-|]; discriminate. Qed.

Lemma two_roots_end_as_they_are : step_ends L two_roots = two_roots.
Proof. reflexivity. Qed.

Lemma two_roots_meet_as_they_are n : equate L n two_roots [] (Teller [] None) None false (Value 0) (Value 0) = two_roots.
Proof. destruct n; reflexivity. Qed.

(* The three as they were stated without the premises. *)
Definition ends_grow_alone : Prop :=
  forall s j, laws L -> In j (items_of s) -> covered L (step_ends L s) j.
Definition meeting_grows_alone : Prop :=
  forall n s g by_ kept by_rule a b j, laws L ->
    In j (items_of s) -> covered L (equate L n s g by_ kept by_rule a b) j.
Definition meeting_joins_alone : Prop :=
  forall s g by_ kept by_rule a b, laws L ->
    same_class (equate L tell_fuel s g by_ kept by_rule a b) g a b = true.

Theorem ends_grow_fails : laws L -> ~ ends_grow_alone.
Proof.
  intros Hl H. apply two_roots_do_not_cover_it.
  rewrite <- two_roots_end_as_they_are. exact (H _ _ Hl two_roots_hold_it).
Qed.

Theorem meeting_grows_fails : laws L -> ~ meeting_grows_alone.
Proof.
  intros Hl H. apply two_roots_do_not_cover_it.
  rewrite <- (two_roots_meet_as_they_are 0). exact (H 0 _ _ _ _ _ _ _ _ Hl two_roots_hold_it).
Qed.

(* Over no group, the meeting leaves no group. *)
Lemma no_groups_stay n :
  (forall s g by0 kept br a b, groups s = [] -> groups (equate L n s g by0 kept br a b) = []) /\
  (forall s g by_ c1 c2, groups s = [] -> groups (meet L n s g by_ c1 c2) = []) /\
  (forall s g by_ a b, groups s = [] -> groups (meet_one L n s g by_ a b) = []).
Proof.
  assert (Ed : forall s g f, groups s = [] -> groups (edit_group s g f) = []).
  { intros s g f H; unfold edit_group, find_group; now rewrite H. }
  assert (Eq : forall s g by_ a b, groups s = [] -> groups (equation_task L s g by_ a b) = []).
  { intros s g by_ a b H; unfold equation_task; destruct (oriented L a b);
      destruct (_ || _); [exact H|]. cbn; now apply Ed. }
  induction n as [|m [IHe [IHm IHo]]]; (split; [|split]).
  - intros s g by0 kept br a b H; cbn [equate]. destruct (_ && _); [exact H|]. now apply Eq.
  - intros; exact H.
  - intros; cbn [meet_one]; now apply Eq.
  - intros s g by0 kept br a b H; cbn [equate]. destruct (_ && _); [exact H|].
    assert (H1 : groups (add_equation s g (Equality a b (told_from (meeting L s g by0 a b)) br)) = []) by now apply Ed.
    rewrite H1; cbn [fold_left]. destruct (same_class s g a b); [exact H1|]. now apply IHm.
  - intros s g by_ c1 c2 H; cbn [meet].
    assert (H1 : groups (match canonical L (values_in L c1), canonical L (values_in L c2) with
                         | Some x, Some y => meet_one L m s g by_ x y | _, _ => s end) = []).
    { destruct (canonical L (values_in L c1)), (canonical L (values_in L c2)); try exact H. now apply IHo. }
    revert H1; generalize (match canonical L (values_in L c1), canonical L (values_in L c2) with
                           | Some x, Some y => meet_one L m s g by_ x y | _, _ => s end); intros r H1.
    repeat match goal with |- context [match ?z with _ => _ end] => destruct z end; try exact H1; now apply Eq.
  - intros s g by_ a b H; cbn [meet_one]. destruct (oriented L a b) as [x y].
    destruct (_ || _); [exact H|]. destruct (taken_apart L x y) as [pairs|]; [|now apply Eq].
    assert (H0 : groups (posting s g (Equated x y)) = []) by now apply Ed.
    revert H0; generalize (posting s g (Equated x y)); induction pairs as [|p pairs IH]; intros r H0; [exact H0|].
    cbn; apply IH; now apply IHe.
Qed.

Theorem meeting_joins_fails : laws L -> ~ meeting_joins_alone.
Proof.
  intros Hl H. specialize (H no_groups [] (Teller [] None) None false (Value 0) (Value 1) Hl).
  pose proof (proj1 (no_groups_stay tell_fuel) no_groups [] (Teller [] None) None false (Value 0) (Value 1) eq_refl) as G.
  revert H G; generalize (equate L tell_fuel no_groups [] (Teller [] None) None false (Value 0) (Value 1)).
  intros [ts gs ws cs xs vs ks f m] H G; cbn in G; subst gs. discriminate H.
Qed.
End Counterexamples.

(* `ends_grow` is false with its premise: a layer holds every value told
   of a fact, the latest first, and `covered` reads the latest alone
   (`held`). A layer whose older value is not below its latest, its groups
   named apart, does not cover the older value. Of two values, one is not below the other, so every language
   that keeps its laws has such a layer. The engine never writes one:
   `told_in` writes the join of what the layer held and what is told. *)
Definition fact_zero := Fact 0.
Definition falling_root (latest older : value) :=
  Group [] [] Root None [(fact_zero, Told latest []); (fact_zero, Told older [])] [] [] [] None [] [] [] [] [].
(* Root alone, holding [latest] of [fact_zero] above [older]. *)
Definition falling (latest older : value) := State [] [falling_root latest older] [] [] [] [] [] None Running.

Section Falling.
Variable L : language.

Lemma falling_holds_older a b : In (IFact [] fact_zero (Told b [])) (items_of (falling a b)).
Proof. cbn; tauto. Qed.

Lemma falling_ends_as_it_is a b : step_ends L (falling a b) = falling a b.
Proof. reflexivity. Qed.

Lemma falling_names_apart a b : names_apart (falling a b).
Proof. reflexivity. Qed.

Lemma falling_does_not_cover a b : join L fact_zero b a <> Some a ->
  ~ covered L (falling a b) (IFact [] fact_zero (Told b [])).
Proof.
  intros N [[g [Hg Hf]]|[w [Hw J]]]; [injection Hg as <-; discriminate|].
  cbn in Hw; injection Hw as <-. exact (N J).
Qed.

(* Of [0] and [1], one is not below the other. *)
Lemma one_falls : laws L -> exists a b, join L fact_zero b a <> Some a.
Proof.
  intros [V _]. assert (Comm : forall f a b, join L f a b = join L f b a) by apply V.
  destruct (join L fact_zero (Value 1) (Value 0)) as [u|] eqn:E.
  - destruct (value_eqb u (Value 0)) eqn:U.
    + exists (Value 1), (Value 0). rewrite Comm, E. intros H; injection H as ->. discriminate U.
    + exists (Value 0), (Value 1). rewrite E. intros H; injection H as ->. discriminate U.
  - exists (Value 0), (Value 1). rewrite E; discriminate.
Qed.

Theorem ends_grow_fails_on_a_falling_layer : laws L -> ~ ends_grow L.
Proof.
  intros Hl H. destruct (one_falls Hl) as (a & b & N). apply (falling_does_not_cover a b N).
  rewrite <- falling_ends_as_it_is. exact (H _ _ Hl (falling_names_apart a b) (falling_holds_older a b)).
Qed.

End Falling.

(* `ends_covered` is false: a state at rest whose round has failed and the
   attempt around it has not. Information with the same groups, the round
   not failed, refutes the round's cycle, and `step_ends` fails the attempt
   around the round, which the state at rest does not hold failed. The
   engine never fails a round: `met_conflict` fails the attempt around
   the group that met the conflict. *)
Section FailedRound.
Variable L : language.
Variables (x0 : hole) (h0 : head) (hx v : value).
Hypothesis hx_shape : shape_of L hx = IsHole x0.
Hypothesis v_shape : shape_of L v = HeadOver h0 [hx].
Hypotheses (hx_v : value_eqb hx v = false) (v_hx : value_eqb v hx = false)
           (hx_hx : value_eqb hx hx = true) (v_v : value_eqb v v = true).

Definition round_start := Task (Ret (Ok (Value 0))) [] [] [] [] (Block 0) (Own (Block 0)) [].
Definition empty_group g u k m := Group g u k None [] [] [] [] m [] [] [] [] [].
Definition cyclic_round m :=
  Group [0; 0] [0] (Round (Question 0) (Value 0) round_start) None [] [Equality hx v [] false] [] [] m [] [] [] [] [].
(* Root, an attempt [[0]] in it, and a round [[0; 0]] in the attempt whose
   layer holds [x0 = h0(x0)]. *)
Definition with_round m (attempt : option outcome) :=
  State [] [empty_group [] [] Root None; empty_group [0] [] Frame attempt; cyclic_round m] [] [] [] [] [] None Running.
Definition at_rest_state := with_round (Some Failed) None.
Definition information := with_round None None.

Lemma round_cycle : cycle_in L information [0; 0] = Some (x0, v).
Proof.
  unfold cycle_in. cbn [information with_round store_at chain climb length groups up_of find_group find gid same_path
                         Nat.eqb andb layer_equations flat_map app one other cyclic_round empty_group up equations].
  cbn - [value_eqb reaches shape_of value_before].
  rewrite hx_shape, v_shape. cbn - [value_eqb reaches shape_of value_before].
  unfold class_of, class_in, store_at, chain. cbn - [value_eqb reaches shape_of value_before].
  do 12 (repeat (first [rewrite hx_v | rewrite v_hx | rewrite hx_hx | rewrite v_v | rewrite hx_shape | rewrite v_shape]);
         cbn - [value_eqb shape_of value_before]).
  reflexivity.
Qed.

Lemma round_refuted : refutation L information [0; 0] = Some (x0, v).
Proof. unfold refutation; cbn [same_path orb]. change (failed_at information [0; 0]) with false. now rewrite round_cycle. Qed.

Lemma attempt_not_refuted : refutation L information [0] = None.
Proof. reflexivity. Qed.

(* What the end of the information's step comes to: the attempt failed. *)
Lemma information_ends : step_ends L information = with_round None (Some Failed).
Proof.
  unfold step_ends. cbn [length groups information with_round refuted map gid filter cyclic_round empty_group].
  rewrite attempt_not_refuted, round_refuted.
  change (refutation L information []) with (@None (hole * value)). cbn - [refutation].
  rewrite round_refuted. reflexivity.
Qed.

Lemma at_rest_well_formed : wf L at_rest_state.
Proof. reflexivity. Qed.

Lemma information_covered : forall j, In j (items_of information) -> covered L at_rest_state j.
Proof.
  intros j H; cbn in H.
  repeat destruct H as [<-|H]; try contradiction;
    first [right; cbn; tauto | left; exists [0; 0]; split; reflexivity].
Qed.

Lemma attempt_failed_not_covered : ~ covered L at_rest_state (IMain [0] Failed []).
Proof. intros [[g [Hg Hf]]|H]; [injection Hg as <-; discriminate|]. cbn in H; intuition discriminate. Qed.

Theorem ends_covered_fails_where_a_round_failed : laws L -> ~ ends_covered L at_rest_state.
Proof.
  intros Hl H. apply attempt_failed_not_covered.
  apply (H [] at_rest_state information Hl eq_refl at_rest_well_formed (path_here L at_rest_state)).
  - intros i t E; destruct i; discriminate.
  - split; reflexivity.
  - exact at_rest_well_formed.
  - exact information_covered.
  - rewrite information_ends. cbn; tauto.
Qed.
End FailedRound.

Lemma value_eqb_same a b : value_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; intros H; now apply PeanoNat.Nat.eqb_eq in H as ->. Qed.

Lemma value_eqb_itself a : value_eqb a a = true.
Proof. destruct a; apply PeanoNat.Nat.eqb_refl. Qed.

(* For every language that keeps its laws: the round's cycle is a hole
   told the head over itself. *)
Theorem ends_covered_fails L : laws L -> exists s0, ~ ends_covered L s0.
Proof.
  intros Hl. pose proof Hl as [[Hh [Hr _]] _].
  set (x0 := Described (Block 0) (Opened 0)). set (hx := of_hole L x0). set (v := rebuild L (Head 0) [hx]).
  assert (Sx : shape_of L hx = IsHole x0) by apply Hh.
  assert (Sv : shape_of L v = HeadOver (Head 0) [hx]) by apply Hr.
  assert (N1 : value_eqb hx v = false).
  { destruct (value_eqb hx v) eqn:E; [|reflexivity]. apply value_eqb_same in E. rewrite E, Sv in Sx. discriminate. }
  assert (N2 : value_eqb v hx = false).
  { destruct (value_eqb v hx) eqn:E; [|reflexivity]. apply value_eqb_same in E. rewrite E, Sx in Sv. discriminate. }
  eexists. exact (ends_covered_fails_where_a_round_failed L x0 (Head 0) hx v Sx Sv N1 N2
                    (value_eqb_itself hx) (value_eqb_itself v) Hl).
Qed.
