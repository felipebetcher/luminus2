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
     of [g] holds no equation.
   And why `meeting_reads_groups` asks the two states to run in one mode:
   explaining, a tell the view holds
   already is added for where it comes from, and running it is not. A run
   explaining and one running start with the same groups. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.Meeting fixpoint.Ends.
Import ListNotations.

Definition zero_is_one := Equality (Value 0) (Value 1) [] false.
Definition root_with (es : list equality) := Group [] [] Root None [] es [] [] None [] [] [] [] [] None.
(* Two groups named [[]], the second holding [0 = 1]. *)
Definition two_roots := State [] [root_with []; root_with [zero_is_one]] [] [] [] [] [] None Running.
(* No group at all. *)
Definition no_groups := State [] [] [] [] [] [] [] None Running.
(* Root alone, running and explaining. *)
Definition root_running := State [] [root_with []] [] [] [] [] [] None Running.
Definition root_explaining := State [] [root_with []] [] [] [] [] [] None Explaining.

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
    same_class (equated L s g by_ kept by_rule a b) g a b = true.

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
      destruct (_ || _); [exact H|].
      destruct (_ && _); [unfold met_conflict; destruct (explained _ _); cbv zeta; apply Ed|cbn]; now apply Ed. }
  induction n as [|m [IHe [IHm IHo]]]; (split; [|split]).
  - intros s g by0 kept br a b H; cbn [equate]. destruct (_ && _); [|now apply Eq].
    destruct (existsb _ _); [destruct (mode_of s); [exact H|now apply Ed]|]. apply Eq, Ed, H.
  - intros s g by_ c1 c2 H; cbn [meet].
    destruct (canonical L (values_in L c1)), (canonical L (values_in L c2)); first [now apply Eq | exact H].
  - intros; cbn [meet_one]; now apply Eq.
  - intros s g by0 kept br a b H; cbn [equate]. destruct (_ && _).
    { destruct (existsb _ _); [destruct (mode_of s); [exact H|now apply Ed]|].
      assert (H2 : groups (add_equation s g (Equality a b (told_from (meeting L s g by0 a b)) false)) = []) by now apply Ed.
      destruct (_ || _); [exact H2|]. apply IHm; exact H2. }
    assert (H1 : groups (add_equation s g (Equality a b (told_from (meeting L s g by0 a b)) br)) = []) by now apply Ed.
    unfold outside_in; rewrite H1; cbn [fold_left flat_map filter seq length app]. destruct (_ || _); [exact H1|]. now apply IHm.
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
    match goal with |- groups (if _ then with_tasks ?r0 _ else ?r0) = [] =>
      assert (Hr : groups r0 = []) by
        (revert H0; generalize (posting s g (Equated x y)); induction pairs as [|p pairs IH]; intros r H0; [exact H0|];
         cbn; apply IH; now apply IHe) end.
    destruct (heads_apart L x y); exact Hr.
Qed.

Theorem meeting_joins_fails : laws L -> ~ meeting_joins_alone.
Proof.
  intros Hl H. specialize (H no_groups [] (Teller [] None) None false (Value 0) (Value 1) Hl).
  unfold equated in H.
  pose proof (proj1 (no_groups_stay (meeting_depth L no_groups (Value 0) (Value 1))) no_groups [] (Teller [] None) None false
                (Value 0) (Value 1) eq_refl) as G.
  revert H G; generalize (equate L (meeting_depth L no_groups (Value 0) (Value 1)) no_groups [] (Teller [] None) None false
                            (Value 0) (Value 1)).
  intros [ts gs ws cs xs vs ks f m] H G; cbn in G; subst gs. discriminate H.
Qed.
(* `meeting_reads_groups` as it was stated, of two states in any modes. *)
Definition meeting_reads_groups_any_mode : Prop :=
  forall n s1 s2 g by_ kept by_rule a b,
    groups s1 = groups s2 ->
    groups (equate L n s1 g by_ kept by_rule a b) = groups (equate L n s2 g by_ kept by_rule a b).

(* A tell of [0 = 0] at Root: explaining, Root's layer holds it after. *)
Theorem meeting_reads_groups_fails : ~ meeting_reads_groups_any_mode.
Proof.
  intros H. pose proof (H 1 root_explaining root_running [] (Teller [] None) None false (Value 0) (Value 0) eq_refl) as G.
  cbn in G. destruct (find _ _) in G; discriminate G.
Qed.
End Counterexamples.
