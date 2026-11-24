(* Five statements of `Tell` and `Ret` are false as stated, for every
   language that keeps its laws: a state may hold two groups of one name.
   `find_group` reads the first, `set_group` sets both to the edited first,
   and `state_of` merges the two into one that holds the parts of both.
   - `sound_ret`, `sound_tell`: the state the items hold has failed where
     the state read the copy that has not, so it takes no step.
   - `grows_ret`: a body's answer, set on the first copy, drops a fact of
     the second.
   - `rises_tell`: more information holds a second group of the tell's
     name, read first, around which no group made the hole told.
   - `closed_tell`: a state rests where the tell waits for its hole, which
     only the second copy made; the items, merged, let it step to a task no
     run holds.
   - `grows_tell`: as `ends_grow` (FoundationsCounterexamples.v), the
     second copy's equation is an item no state of two copies covers, and
     a tell of a hole with itself changes nothing. *)
From Stdlib Require Import List PeanoNat.
From Proof Require Import Engine EngineStatements fixpoint.Information fixpoint.Ret fixpoint.Tell.
Import ListNotations.

Section NamesApart.
Variable L : language.

Definition plain (k : option outcome) (m : list hole) : group :=
  Group [1] [] Frame None [] [] m [] k [] [] [] [] [].
Definition returning (st : list frame) : task :=
  Task (Ret (Ok (Value 0))) st [] [1] [] (Block 0) (Own (Block 0)) [].

(* [s] reads group [1] by its first copy, which has not failed; the state
   its items hold merges the two copies into one that has. *)
Theorem sound_ret_needs_names_apart : laws L -> ~ sound_ret L.
Proof.
  intros Hl H.
  set (t := returning []).
  set (s := State [t] [plain None []; plain (Some Failed) []] [] [] [] [] [] None Running).
  destruct (H s 0 t (replace s 0 [])) as [s'' [Hs _]]; try reflexivity; try assumption.
  - now exists (Ok (Value 0)).
  - discriminate Hs.
Qed.

(* Editing group [1] sets both copies to the first: a fact of the second is
   lost. *)
Theorem grows_ret_needs_names_apart : laws L -> ~ grows_ret L.
Proof.
  intros Hl H.
  set (t := returning [MainOf [1]]).
  set (g2 := Group [1] [] Frame None [(Fact 0, Told (Value 0) [])] [] [] [] None [] [] [] [] []).
  set (s := State [t] [plain None []; g2] [] [] [] [] [] None Running).
  set (j := IFact [1] (Fact 0) (Told (Value 0) [])).
  assert (Hc : covered L (step_ends L (back_to L s 0 t (Ok (Value 0)))) j).
  { apply (H s 0 t); try reflexivity; try assumption.
    - now exists (Ok (Value 0)).
    - cbn. tauto.
    - discriminate. }
  destruct Hc as [[g [Hg Hf]]|[w [Hw _]]].
  - injection Hg as <-. discriminate Hf.
  - discriminate Hw.
Qed.

Definition x : hole := Described (Block 0) (Opened 0).
Definition telling : task :=
  Task (Tell x (of_hole L x) (Ret (Ok (Value 0)))) [] [] [1] [] (Block 0) (Own (Block 0)) [].

Lemma holes_of_x : value_laws L -> forall n, holes_in L (S n) (of_hole L x) = [x].
Proof. intros Hv n. cbn [holes_in]. now rewrite (proj1 Hv). Qed.

(* The same as for a return: the copy read first has not failed. *)
Theorem sound_tell_needs_names_apart : laws L -> ~ sound_tell L.
Proof.
  intros Hl H.
  set (s := State [telling] [plain None [x]; plain (Some Failed) []] [] [] [] [] [] None Running).
  destruct (step_task L s 0 telling) as [s'|] eqn:Hs.
  - destruct (H s 0 telling s') as [s'' [Hs'' _]]; try reflexivity; try assumption.
    + now exists x, (of_hole L x), (Ret (Ok (Value 0))).
    + discriminate Hs''.
  - revert Hs. unfold step_task. cbn -[holes_in equate]. try rewrite (holes_of_x (proj1 Hl)). discriminate.
Qed.

Lemma value_eqb_same v : value_eqb v v = true.
Proof. destruct v; apply Nat.eqb_refl. Qed.

Lemma through_keeps fuel eqs seen v : In v seen -> In v (equal_through fuel eqs seen).
Proof.
  revert seen. induction fuel as [|n IH]; intros seen Hv; [exact Hv|].
  cbn [equal_through]. destruct (flat_map _ eqs); [exact Hv|].
  apply IH. apply in_or_app. now right.
Qed.

Lemma same_class_same s g a : same_class s g a a = true.
Proof.
  apply existsb_exists. exists a. split; [|apply value_eqb_same].
  apply through_keeps. now left.
Qed.

(* A tell of a value with itself, already one, changes nothing. *)
Lemma equate_same n s g b k a : equate L n s g b k false a a = s.
Proof. destruct n; cbn [equate]; now rewrite same_class_same. Qed.

Theorem grows_tell_needs_names_apart : laws L -> ~ grows_tell L.
Proof.
  intros Hl H.
  set (e := Equality (Value 0) (Value 1) [] false).
  set (g2 := Group [1] [] Frame None [] [e] [] [] None [] [] [] [] []).
  set (s := State [telling] [plain None [x]; g2] [] [] [] [] [] None Running).
  set (s' := replace s 0 [stays telling (Ret (Ok (Value 0)))]).
  assert (Hs : step_task L s 0 telling = Some s').
  { unfold step_task. cbn -[holes_in equate]. rewrite (holes_of_x (proj1 Hl)). cbn -[equate].
    now rewrite equate_same. }
  assert (Hc : covered L (step_ends L s') (IEquality [1] e)).
  { apply (H s 0 telling s' Hl); try reflexivity; try assumption.
    - now exists x, (of_hole L x), (Ret (Ok (Value 0))).
    - cbn; tauto.
    - discriminate. }
  destruct Hc as [[g [Hg Hf]]|Hc]; [injection Hg as <-; discriminate Hf|discriminate Hc].
Qed.

(* [I] reads group [1] as inside [2], which made [x]; [J] holds that group
   and a second of the same name inside [3], read first, around which
   nothing made [x]. *)
Theorem rises_tell_needs_names_apart : laws L -> ~ rises_tell L.
Proof.
  intros Hl H.
  set (I := [IGroup [1] [2] Frame None; IGroup [2] [] Frame None; IMade [2] x; ITask telling]).
  set (J := IGroup [1] [3] Frame None :: I).
  assert (Hcov : forall j, In j I -> covered L (state_of J) j).
  { intros j Hj. right. destruct Hj as [<-|[<-|[<-|[<-|[]]]]]; cbn; tauto. }
  assert (Hone : one_head_each L (state_of J)).
  { intros g y.
    assert (Hst : store_at (state_of J) g = []).
    { unfold store_at. generalize (chain (state_of J) g). intros l. induction l as [|h l IH]; [reflexivity|].
      cbn [flat_map]. rewrite IH. unfold layer_equations, find_group. cbn.
      repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity. }
    unfold heads_of, class_values, class_of. rewrite Hst. cbn. rewrite (proj1 (proj1 Hl)). cbn. auto. }
  destruct (step_task L (with_tasks (state_of I) [telling]) 0 telling) as [s'|] eqn:Hs.
  - destruct (H I J telling s' Hl) as [s'' Hs'']; try assumption; try reflexivity.
    + now exists x, (of_hole L x), (Ret (Ok (Value 0))).
    + revert Hs''. unfold step_task. cbn -[holes_in equate]. try rewrite (holes_of_x (proj1 Hl)). discriminate.
  - revert Hs. unfold step_task. cbn -[holes_in equate]. try rewrite (holes_of_x (proj1 Hl)). discriminate.
Qed.

(* [s0] rests: the copy of group [1] read first made no [x], so the tell
   waits. Its items hold the group as one, which made [x], and there the
   tell steps to a task no run from [s0] holds. *)
Theorem closed_tell_needs_names_apart : laws L -> ~ forall s0, closed_tell L s0.
Proof.
  intros Hl H.
  set (s0 := State [telling] [plain None []; plain None [x]] [] [] [] [] [] None Running).
  set (I := [IGroup [1] [] Frame None; IMade [1] x; ITask telling]).
  set (k := stays telling (Ret (Ok (Value 0)))).
  set (s'' := replace (with_tasks (state_of I) [telling]) 0 [k]).
  assert (Hs : step_task L (with_tasks (state_of I) [telling]) 0 telling = Some s'').
  { unfold step_task. cbn -[holes_in equate]. rewrite (holes_of_x (proj1 Hl)). cbn -[equate].
    now rewrite equate_same. }
  assert (Hc : covered_by_run L s0 [] s0 (ITask k)).
  { apply (H s0 [] s0 I telling s'' Hl); try reflexivity; try assumption.
    - constructor.
    - intros i t' Hn. destruct i as [|[|]]; try discriminate. injection Hn as <-. reflexivity.
    - split; reflexivity.
    - intros j Hj. apply from_start. destruct Hj as [<-|[<-|[<-|[]]]]; cbn; tauto.
    - intros j Hj. left. right. destruct Hj as [<-|[<-|[<-|[]]]]; cbn; tauto.
    - cbn; tauto.
    - now exists x, (of_hole L x), (Ret (Ok (Value 0))).
    - right. cbn. tauto. }
  destruct Hc as [[[g [Hg Hf]]|Hin]|[a [Ha [Hin _]]]].
  - injection Hg as <-. discriminate Hf.
  - destruct Hin as [E|[]]. discriminate E.
  - destruct Ha as [<-|[]]. destruct Hin as [E|[]]. discriminate E.
Qed.
End NamesApart.
