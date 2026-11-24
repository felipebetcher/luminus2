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

(* `ends_grow` and `covered_refl` are false with their premises: a layer
   holds every value told of a fact, the latest first, and `covered` reads
   the latest alone (`held`). A layer whose older value is not below its
   latest is well formed and has no clash, and does not cover the older
   value. Of two values, one is not below the other, so every language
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

Lemma falling_well_formed a b : wf L (falling a b).
Proof. reflexivity. Qed.

Lemma falling_clash_free a b : laws L -> clash_free L (falling a b).
Proof.
  intros [V _]. assert (Idem : forall f a, join L f a a = Some a) by apply V.
  intros g f _. exists a. intros x v _ E.
  destruct x as [|k x]; cbn in E; [|discriminate].
  destruct f as [[|n]]; cbn in E; [injection E as <-; apply Idem|discriminate].
Qed.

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

Theorem covered_refl_fails_on_a_falling_layer : laws L -> ~ covered_refl L.
Proof.
  intros Hl H. destruct (one_falls Hl) as (a & b & N). apply (falling_does_not_cover a b N).
  exact (H _ _ Hl (falling_well_formed a b) (falling_clash_free a b Hl) (falling_holds_older a b)).
Qed.
End Falling.
