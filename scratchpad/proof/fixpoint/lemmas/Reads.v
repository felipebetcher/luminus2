(* The verbs that read and make: the parts of the fixed point proved of
   them. A step of `AtLeast`, `FinalValue`, `Bound` or `Require` only
   replaces its task, so it keeps what the state held where the end of a
   step does (`ends_grow`, Ends.v, taken as a hypothesis). A step of `Ask`,
   `Require`, `MakeHole`, `MakeDecided` or `Post` is taken wherever its
   group has not failed, so it rises with any information. *)
From Stdlib Require Import List.
From Proof Require Import Engine fixpoint.Information fixpoint.Ends
  fixpoint.Ask fixpoint.Require fixpoint.AtLeast fixpoint.FinalValue fixpoint.Bound
  fixpoint.MakeHole fixpoint.MakeDecided fixpoint.Post.
Import ListNotations.

(* ------------------------------------------------------------ a task replaced *)

Lemma skipn_at {A} (l : list A) i (t : A) : nth_error l i = Some t -> skipn i l = t :: skipn (S i) l.
Proof.
  revert l. induction i as [|i IH]; intros [|a l] H; simpl in *; try discriminate.
  - now injection H as ->.
  - now apply IH.
Qed.

(* Every other task stays where one is taken out. *)
Lemma in_without {A} (l : list A) i (t u : A) : nth_error l i = Some t -> In u l -> u <> t -> In u (without i l).
Proof.
  intros Ht Hu Hne. unfold without.
  rewrite <- (firstn_skipn i l), (skipn_at l i t Ht) in Hu.
  apply in_app_or in Hu as [Hu|[Hu|Hu]]; [now apply in_or_app; left| congruence | now apply in_or_app; right].
Qed.

Section Reads.
Variable L : language.

(* What a state holds, but the task replaced, a state that replaces it holds. *)
Lemma items_replace s i t ts j :
  nth_error (tasks s) i = Some t -> In j (items_of s) -> j <> ITask t -> In j (items_of (replace s i ts)).
Proof.
  intros Ht Hj Hne. unfold items_of, replace, with_tasks in *; simpl in *.
  apply in_app_or in Hj as [Hj|Hj]; apply in_or_app; [now left|right].
  apply in_app_or in Hj as [Hj|Hj]; apply in_or_app; [left|now right].
  apply in_map_iff in Hj as (u & <- & Hu). apply in_map. apply in_or_app; right.
  apply (in_without _ _ t); [assumption|assumption|congruence].
Qed.

(* A verb whose step only replaces its task keeps what the state held. *)
Lemma grows_of_replace (P : prog -> Prop) :
  (forall s i t s', P (program t) -> step_task L s i t = Some s' -> exists ts, s' = replace s i ts) ->
  ends_grow L -> grows L P.
Proof.
  intros Hrep Hends s i t s' Hl _ Ht Hp Hs _ j Hj Hne.
  destruct (Hrep _ _ _ _ Hp Hs) as (ts & ->).
  apply Hends; [assumption|]. now apply (items_replace _ _ t).
Qed.

(* Whether a group has failed reads the groups alone. *)
Lemma failed_at_groups s1 s2 g : groups s1 = groups s2 -> failed_at s1 g = failed_at s2 g.
Proof.
  intros E. unfold failed_at, chain, find_group. rewrite E.
  assert (Hc : forall n g, climb n s1 g = climb n s2 g).
  { intros n; induction n as [|n IH]; intros g'; simpl; [reflexivity|].
    unfold up_of, find_group. rewrite E, IH. reflexivity. }
  now rewrite Hc.
Qed.

(* A verb taken wherever its group has not failed rises. *)
Lemma rises_of_unread (P : prog -> Prop) :
  (forall s i t, P (program t) -> failed_at s (group_of t) = false -> step_task L s i t <> None) -> rises L P.
Proof.
  intros Hstep I J t s' _ Hp _ Hf _ _.
  destruct (step_task L (with_tasks (state_of J) [t]) 0 t) as [s''|] eqn:E; [now exists s''|].
  exfalso. apply (Hstep (with_tasks (state_of J) [t]) 0 t Hp); [rewrite (failed_at_groups _ (state_of J)); [exact Hf|reflexivity]|exact E].
Qed.

(* A read that answers replaces its task by the one reading on. *)
Lemma read_replaces s i t s' :
  (exists f v k, program t = AtLeast f v k) \/ (exists f k, program t = FinalValue f k) \/ (exists x k, program t = Bound x k) ->
  step_task L s i t = Some s' -> exists ts, s' = replace s i ts.
Proof.
  intros Hp Hs. unfold step_task in Hs. destruct (failed_at s (group_of t)); [discriminate|].
  destruct Hp as [(f & v & k & Hp)|[(f & k & Hp)|(x & k & Hp)]]; rewrite Hp in Hs;
    destruct (read L s t) as [[p from]|]; try discriminate; injection Hs as <-; eauto.
Qed.

Theorem grows_at_least_proved : ends_grow L -> grows_at_least L.
Proof. apply grows_of_replace. intros s i t s' Hp. apply read_replaces. now left. Qed.

Theorem grows_final_value_proved : ends_grow L -> grows_final_value L.
Proof. apply grows_of_replace. intros s i t s' Hp. apply read_replaces. now right; left. Qed.

Theorem grows_bound_proved : ends_grow L -> grows_bound L.
Proof. apply grows_of_replace. intros s i t s' Hp. apply read_replaces. now right; right. Qed.

Theorem grows_require_proved : ends_grow L -> grows_require L.
Proof.
  apply grows_of_replace. intros s i t s' (q & a & k & Hp) Hs.
  unfold step_task in Hs. destruct (failed_at s (group_of t)); [discriminate|].
  rewrite Hp in Hs. injection Hs as <-. eauto.
Qed.

(* Each of these steps wherever its group has not failed. *)
Ltac taken Hp Hf := unfold step_task; rewrite Hf, Hp;
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; discriminate.

Theorem rises_ask_proved : rises_ask L.
Proof. apply rises_of_unread. intros s i t (q & k & Hp) Hf. taken Hp Hf. Qed.

Theorem rises_require_proved : rises_require L.
Proof. apply rises_of_unread. intros s i t (q & a & k & Hp) Hf. taken Hp Hf. Qed.

Theorem rises_make_hole_proved : rises_make_hole L.
Proof. apply rises_of_unread. intros s i t (w & k & Hp) Hf. taken Hp Hf. Qed.

Theorem rises_make_decided_proved : rises_make_decided L.
Proof. apply rises_of_unread. intros s i t (w & k & Hp) Hf. taken Hp Hf. Qed.

Theorem rises_post_proved : rises_post L.
Proof. apply rises_of_unread. intros s i t (a & k & Hp) Hf. taken Hp Hf. Qed.
End Reads.
