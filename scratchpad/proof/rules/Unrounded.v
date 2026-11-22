(* Rules where no question assumes anything of itself reach only
   machines with no round.

   A round is opened only where a question assumes something of itself
   (Machine.v `enter_rule`), and started again only where one is open
   (`again`). What a trial sets aside is taken from its frame, and given
   back where it fails, so it holds no round either. *)
From Stdlib Require Import List Arith Bool Lia.
From Proof Require Import Design Machine Invariants Independence Alike Respect Preserved.
Import ListNotations.

Section Unrounded.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable whole : nat -> option nat.
Variable cells_of : nat -> list nat.
Variable shape_of : nat -> shape.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
(* No question assumes anything of itself. *)
Hypothesis D : forall q, assumed (declare q) = None.

Definition no_round (k : gkind) := match k with Round _ _ _ _ => False | _ => True end.

(* What a trial set aside holds no round, nor what the trials it set
   aside hold. *)
Fixpoint saved_ok (s : saved) : Prop :=
  match s with
  | Saved _ gs _ _ xs =>
      (forall h, In h gs -> no_round (kind h)) /\
      (fix go (xs : list set_aside) : Prop :=
         match xs with [] => True | Aside _ s' :: rest => saved_ok s' /\ go rest end) xs
  end.
Definition aside_ok (e : set_aside) := match e with Aside _ s => saved_ok s end.

Definition unrounded (m : machine) := (forall h, In h (groups m) -> no_round (kind h)) /\ (forall e, In e (aside m) -> aside_ok e).

Lemma asides_ok_iff xs :
  (fix go (xs : list set_aside) : Prop := match xs with [] => True | Aside _ s' :: rest => saved_ok s' /\ go rest end) xs <->
  forall e, In e xs -> aside_ok e.
Proof.
  induction xs as [| [x s] xs IH]; simpl; [split; [intros _ e [] | intros _; exact I] |].
  rewrite IH. split; [intros [S F] e [<- | He]; [exact S | apply F, He] | intro F; split; [apply (F (Aside x s)); left; reflexivity | intros e He; apply F; right; exact He]].
Qed.

Lemma un_groups m gs : unrounded m -> (forall h, In h gs -> no_round (kind h)) -> unrounded (with_groups m gs).
Proof. intros [_ A] G. split; [exact G | exact A]. Qed.

Lemma un_tasks m ts : unrounded m -> unrounded (with_tasks m ts).
Proof. intros [G A]. split; assumption. Qed.

Lemma un_replace m i ts : unrounded m -> unrounded (replace m i ts).
Proof. apply un_tasks. Qed.

Lemma un_set_group m h : no_round (kind h) -> unrounded m -> unrounded (set_group m h).
Proof.
  intros Hk [G A]. split; [| exact A]. intros x Hx. unfold set_group, with_groups in Hx. simpl in Hx.
  apply in_map_iff in Hx as [y [<- Hy]]. destruct (same_path (gid y) (gid h)); [exact Hk | apply G, Hy].
Qed.

Lemma un_tell_in m g f x : unrounded m -> unrounded (tell_in m g f x).
Proof.
  intro U. unfold tell_in. destruct (find_group m g) as [h |] eqn:E; [| exact U].
  apply un_set_group; [simpl | exact U]. apply find_group_some in E as [Hin _]. apply U, Hin.
Qed.

Lemma un_told_in m g f v m' : told_in improve shape_of m g f v = Some m' -> unrounded m -> unrounded m'.
Proof. intros T U. destruct (told_in_shape improve m g f v m' T) as [-> | [x ->]]; [exact U | apply un_tell_in, U]. Qed.

Lemma un_cleared m g : unrounded m -> unrounded (cleared m g).
Proof.
  intros [G A]. unfold cleared. split; simpl.
  - intros h Hh. apply filter_In in Hh as [Hh _]. apply G, Hh.
  - intros e He. apply filter_In in He as [He _]. apply A, He.
Qed.

Lemma un_rehomed m g n : unrounded m -> unrounded (rehomed m g n).
Proof.
  intros [G A]. unfold rehomed. split; simpl; [| exact A].
  intros h Hh. apply in_map_iff in Hh as [h0 [<- Hh0]]. simpl. apply G, Hh0.
Qed.

Lemma un_resume m g r a : unrounded m -> unrounded (resume m g r a).
Proof.
  intro U. unfold resume. destruct (List.find (fun e => same_path (fst (fst e)) g) (awaiting m)) as [[[x k] t] |]; [| exact U].
  destruct U as [G A]. split; assumption.
Qed.

Lemma un_said m s : unrounded m -> unrounded (with_said m s).
Proof. intros [G A]. split; assumption. Qed.

Lemma un_verdicts m v : unrounded m -> unrounded (with_verdicts m v).
Proof. intros [G A]. split; assumption. Qed.

Lemma un_ended m g why r : unrounded m -> unrounded (ended m g why r).
Proof.
  intro U. unfold ended. cbv zeta. apply un_resume.
  assert (U1 : unrounded (match kind_of m g, why with
                          | Try b, Some w => with_said (cleared m g) ((b, w) :: said (cleared m g))
                          | Block q, _ => let m' := with_verdicts (cleared m g) ((q, r) :: verdicts (cleared m g)) in
                                          match why with Some w => with_said m' ((key_of q [], w) :: said m') | None => m' end
                          | _, _ => cleared m g end)).
  { destruct (kind_of m g), why; repeat first [apply un_said | apply un_verdicts | apply un_cleared | exact U]. }
  destruct (List.find (fun e => same_path (trial_of e) g) (aside m)) as [[x [ts gs ws its xs]] |] eqn:E; [| exact U1].
  apply find_some in E as [Hin _]. pose proof (proj2 U _ Hin) as S. simpl in S. destruct S as [Sg Sx].
  rewrite asides_ok_iff in Sx. destruct U1 as [G1 A1]. split; simpl.
  - intros h Hh. apply in_app_iff in Hh as [Hh | Hh]; [apply Sg, Hh | apply G1, Hh].
  - intros e He. apply in_app_iff in He as [He | He]; [apply Sx, He | apply A1, He].
Qed.

Lemma un_drop m g w : unrounded m -> unrounded (drop m g w).
Proof. apply un_ended. Qed.

Lemma un_conflict m g w : unrounded m -> unrounded (conflict m g w).
Proof. apply un_drop. Qed.

Lemma un_joins m u xs m1 : joins improve m u xs = inl m1 -> unrounded m -> unrounded m1.
Proof.
  revert m1. induction xs as [| [f v] xs IH]; intros m1 E U; simpl in E.
  - injection E as <-. exact U.
  - destruct (joins improve m u xs) as [m0 |] eqn:E0; [| discriminate]. simpl in E.
    destruct (told_in improve shape_of m0 u f v) as [m2 |] eqn:T; [| discriminate]. injection E as <-.
    apply (un_told_in m0 u f v); [exact T | apply IH; auto].
Qed.

Lemma un_keep m g v : unrounded m -> unrounded (keep improve shape_of m g v).
Proof.
  intro U. unfold keep. cbv zeta. rewrite join_into_joins.
  destruct (joins improve m (up_of m g) (rev (view_layer (layer_of m g)))) as [m1 | [f w]] eqn:E; [| apply un_conflict, U].
  pose proof (un_joins _ _ _ _ E U) as U1. apply un_resume.
  assert (U2 : unrounded (match find_group m1 (up_of m g) with
                          | Some h => set_group m1 (Group (gid h) (up h) (kind h) (layer h) (made_of m g ++ made h) (main h) (ends h) (frozen h))
                          | None => m1 end)).
  { destruct (find_group m1 (up_of m g)) as [h |] eqn:Eh; [| exact U1].
    apply un_set_group; [simpl | exact U1]. apply find_group_some in Eh as [Hin _]. apply U1, Hin. }
  pose proof (un_rehomed _ g (up_of m g) U2) as [G A]. split; simpl.
  - intros h Hh. apply filter_In in Hh as [Hh _]. apply G, Hh.
  - intros e He. apply filter_In in He as [He _]. apply A, He.
Qed.

Lemma un_attempted m i t body k kd : unrounded m -> no_round kd -> unrounded (attempted m i t body k kd).
Proof.
  intros U Hk. assert (U1 : unrounded (replace m i [])) by (apply un_replace, U).
  unfold attempted. cbv zeta.
  assert (U2 : unrounded (match kd with
                          | Trial =>
                              let x := strictly (replace m i []) in
                              let ins y := within (replace m i []) y (group_of t) in
                              let s := Saved (filter (fun u => ins (group_of u)) (tasks (replace m i [])))
                                             (filter (fun h => x (gid h) (group_of t)) (groups (replace m i [])))
                                             (filter (fun e => x (fst (fst e)) (group_of t)) (awaiting (replace m i [])))
                                             (filter (fun e => ins (fst (fst e))) (items (replace m i [])))
                                             (filter (fun e => x (trial_of e) (group_of t)) (aside (replace m i []))) in
                              let m3 := rehomed (replace m i []) (group_of t) (advance (place_of t)) in
                              Machine (tasks m3) (groups m3) (awaiting m3) (items m3) (Aside (advance (place_of t)) s :: aside m3)
                                      (verdicts m3) (said m3) (steps m3)
                          | _ => replace m i [] end)).
  { destruct kd; try exact U1. cbv zeta. pose proof (un_rehomed _ (group_of t) (advance (place_of t)) U1) as [G3 A3].
    destruct U1 as [G1 A1]. split; simpl; [exact G3 |].
    intros e [<- | He]; [| apply A3, He]. simpl. split.
    - intros h Hh. apply filter_In in Hh as [Hh _]. apply G1, Hh.
    - apply asides_ok_iff. intros e He. apply filter_In in He as [He _]. apply A1, He. }
  destruct U2 as [G2 A2]. split; simpl; [| exact A2].
  intros h [<- | Hh]; [exact Hk | apply G2, Hh].
Qed.

Lemma un_step_task m i t m' :
  unrounded m -> step_task improve final cells_of shape_of rule declare m i t = Some m' -> unrounded m'.
Proof.
  intros U E. unfold step_task in E. cbv zeta in E.
  assert (Bt : forall r, unrounded (back_to improve declare m i t r)).
  { intro r. unfold back_to. destruct (stack t) as [| [k q sc fo op pl st | g | q a | b] rest].
    - apply un_replace, U.
    - destruct q; apply un_replace, U.
    - destruct (find_group m g) as [h |] eqn:Eh; [| apply un_replace, U].
      assert (U1 : unrounded (set_group (replace m i []) (Group (gid h) (up h) (kind h) (layer h) (made h) (Some r) (place_of t) (frozen h)))).
      { apply un_set_group; [simpl | apply un_replace, U]. apply find_group_some in Eh as [Hin _]. apply U, Hin. }
      destruct r; [destruct (round_kept declare _); [apply un_keep |] |]; exact U1.
    - destruct (agrees declare q a r); [apply un_replace, U | apply un_conflict, U].
    - apply un_keep, un_verdicts, un_replace, U. }
  destruct (prog_of t) as [r | q k | f v k | q us a k | p body k | body k].
  - destruct (stack t) as [| [] [|]]; try (injection E as <-; apply Bt).
    all: try (destruct (same_path _ _); [injection E as <-; apply Bt | discriminate]).
    destruct (_ || _); [discriminate | injection E as <-; apply Bt].
  - destruct q as [f v | f | q us | | l | l | l | c | kd]; try (injection E as <-; apply un_replace, U).
    + destruct (seen improve m t (fact_code f)); [| discriminate]. destruct (at_least _ _ _ _); [| discriminate].
      injection E as <-. apply un_replace, U.
    + destruct (seen improve m t (fact_code f)); [| discriminate]. destruct (final _ _); [| discriminate].
      injection E as <-. apply un_replace, U.
    + injection E as <-. destruct (_ && _); [apply un_replace, U |].
      unfold enter_rule. destruct (view_of (scope_of t) us) as [v |]; [| apply un_replace, U].
      destruct (find (open_of t) (key_of q v)) as [[a |] |]; try apply un_replace, U.
      rewrite D. apply un_replace, U.
    + injection E as <-. destruct kd; [| apply un_replace, U].
      destruct (find_group m (group_of t)) as [h |] eqn:Eh; [| apply un_replace, U].
      apply un_replace, un_set_group; [simpl | exact U]. apply find_group_some in Eh as [Hin _]. apply U, Hin.
  - destruct (negb (holds_no_hole cells_of f v)); [injection E as <-; apply un_conflict, U |].
    destruct (made_here m (group_of t) (fact_code f)).
    + destruct (told_in improve shape_of m (group_of t) (fact_code f) v) as [m1 |] eqn:T; injection E as <-; [| apply un_conflict, U].
      apply un_replace, (un_told_in m _ _ _ m1 T U).
    + destruct (_ || _); [injection E as <-; apply un_conflict, U |].
      destruct (negb _); [discriminate |]. destruct (held improve m (group_of t) (fact_code f)); [| discriminate].
      destruct (improve _ _ v); [| injection E as <-; apply un_conflict, U].
      destruct (Nat.eqb _ _); [injection E as <-; apply un_replace, U | discriminate].
  - destruct (Nat.eqb (stage (declare q)) 0); injection E as <-; [apply un_replace, U |].
    destruct U as [G A]. split; assumption.
  - destruct (entered_put t p) as [[sc' fo'] |]; injection E as <-; apply un_replace, U.
  - destruct (Nat.ltb 0 (stage_of t)); [discriminate |]. injection E as <-. apply un_attempted; [exact U |].
    destruct (_ && _ && _); exact Logic.I.
Qed.

Lemma un_group_step m g m' :
  unrounded m -> group_step improve final whole cells_of shape_of rule declare m g = Some m' -> unrounded m'.
Proof.
  intros U E.
  destruct (group_step_shape improve final whole cells_of shape_of rule declare m g m' E) as
    [(i & t & body & k & Hi & P & ->) | [(why & r & ->) | [(v & ->) | [(h & q & key & x & y & start & Fh & K & ->) | [(j & a & s & t & Hj & ->) | [(c & ->) | (c & ->)]]]]]].
  - apply un_attempted; [exact U | exact Logic.I].
  - apply un_ended, U.
  - apply un_keep, U.
  - exfalso. apply find_group_some in Fh as [Hin _]. pose proof (proj1 U h Hin) as R. rewrite K in R. exact R.
  - destruct U as [G A]. split; assumption.
  - apply un_drop, un_said, U.
  - unfold freeze. destruct (find_group m g) as [h |] eqn:Eh; [| exact U]. destruct (held_whole improve whole m g c); [| exact U].
    apply un_tasks, un_set_group; [simpl | exact U]. apply find_group_some in Eh as [Hin _]. apply U, Hin.
Qed.

Lemma un_conductor blocks given answered : unrounded (conductor blocks given answered).
Proof.
  unfold conductor. cbv zeta. split; simpl; [| intros e []].
  intros h Hh. apply in_app_iff in Hh as [Hh | [<- | []]]; [| exact Logic.I].
  apply in_map_iff in Hh as [e [<- _]]. exact Logic.I.
Qed.

Theorem reached_unrounded m : reached improve final whole cells_of shape_of rule declare m -> unrounded m.
Proof.
  intros (b & g & a & _ & R). remember (conductor b g a) as c eqn:Ec. assert (U : unrounded c) by (subst; apply un_conductor).
  clear Ec. induction R as [x | x y z E R IH | x y z E R IH]; [exact U | |]; apply IH.
  - destruct (in_enabled improve final whole cells_of shape_of rule declare x y E) as
      [(? & ? & ? & _ & ->) | [_ [[i [t [Hi St]]] | [h [_ [_ Gs]]]]]].
    + destruct U as [G _]. split; [| intros e []]. intros h Hh. apply filter_In in Hh as [Hh _]. apply G, Hh.
    + eapply un_step_task; eassumption.
    + eapply un_group_step; eassumption.
  - destruct E as [[i [t [Hi St]]] | [h [_ [_ Gs]]]].
    + eapply un_step_task; eassumption.
    + eapply un_group_step; eassumption.
Qed.

End Unrounded.
