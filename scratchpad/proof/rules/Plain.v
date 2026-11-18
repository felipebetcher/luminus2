(* Plain rules reach only plain machines.

   Where no question assumes anything of itself and every question is of
   stage 0 (Diamond.v, `simple_decl`), no round is opened (a rule runs in
   a round only where its question assumes), no item is kept (a check is
   an item only of a later stage) and no trial opens (only a task of a
   later stage opens one), so nothing is set aside. Every task stays of
   stage 0, and so does every frame a task will return to. *)
From Stdlib Require Import List Arith Bool Lia.
From Proof Require Import Design Machine Invariants Independence Alike Respect.
Import ListNotations.

Section Plain.
Variable improve : nat -> nat -> nat -> option nat.
Variable final : nat -> nat -> bool.
Variable cells_of : nat -> list nat.
Variable rule : nat -> prog.
Variable declare : nat -> declared.
(* Rules where no question assumes anything of itself and every question
   is of stage 0: no round, no item, no trial. The diamond is proved for
   these first. *)
Definition simple_decl := (forall q, assumed (declare q) = None) /\ (forall q, stage (declare q) = 0).

(* What such rules leave out of every machine they reach. *)
Definition plain (m : machine) :=
  items m = [] /\ aside m = [] /\
  (forall h, In h (groups m) -> match kind h with Trial | Round _ _ _ _ => False | _ => True end) /\
  (forall t, In t (tasks m) -> stage_of t = 0) /\ (forall e, In e (awaiting m) -> stage_of (snd e) = 0).

(* With no round, a read joins every layer from Root in. *)
Lemma held_plain m g f : plain m -> held improve m g f = held_in improve m (chain m g) f.
Proof.
  intros (_ & _ & K & _). unfold held. f_equal.
  assert (R : forall x, is_round m x = false).
  { intro x. unfold is_round, kind_of. destruct (find_group m x) as [h |] eqn:Eh; [| reflexivity].
    apply find_group_some in Eh as [Hin _]. specialize (K h Hin). destruct (kind h); simpl in K; tauto. }
  assert (E : forall l, filter (fun h => match round_around m h with Some r => made_inside m r f | None => true end) l = l).
  { induction l as [| x l IH]; simpl; [reflexivity |].
    assert (Rn : round_around m x = None) by (unfold round_around; apply find_none_intro; intros y _; apply R).
    rewrite Rn, IH. reflexivity. }
  apply E.
Qed.

Hypothesis D : simple_decl.

Definition low (t : task) :=
  stage_of t = 0 /\ forall k q sc fo op pl st, In (Back k q sc fo op pl st) (stack t) -> st = 0.

Definition kind_ok (k : gkind) := match k with Trial | Round _ _ _ _ => False | _ => True end.

Definition low_machine (m : machine) :=
  (forall t, In t (tasks m) -> low t) /\ (forall e, In e (awaiting m) -> low (snd e)) /\
  items m = [] /\ aside m = [] /\ (forall h, In h (groups m) -> kind_ok (kind h)).

Lemma low_plain m : low_machine m -> plain m.
Proof.
  intros (T & W & I & X & G). split; [assumption | split; [assumption | split; [| split]]].
  - intros h Hh. apply G in Hh. destruct (kind h); simpl in *; tauto.
  - intros t Ht. apply T. assumption.
  - intros e He. apply W. assumption.
Qed.

Lemma low_with m ts : (forall t, In t ts -> low t) -> low_machine m -> low_machine (with_tasks m ts).
Proof. intros H (T & W & I & X & G). unfold with_tasks; simpl. split; [exact H | split; [exact W | split; [exact I | split; [exact X | exact G]]]]. Qed.

Lemma in_without_inv {A} (l : list A) i x : In x (without i l) -> In x l.
Proof.
  unfold without. revert i. induction l as [| y l IH]; intros [| i] H; simpl in *; try contradiction; [right; assumption |].
  destruct H as [<- | H]; [left; reflexivity | right; apply (IH i H)].
Qed.

Lemma low_replace m i ts : (forall t, In t ts -> low t) -> low_machine m -> low_machine (replace m i ts).
Proof.
  intros H L. pose proof L as (T & _). apply low_with; [| assumption].
  intros t Ht. apply in_app_iff in Ht as [Ht | Ht]; [apply H; assumption |].
  apply T. eapply in_without_inv. eassumption.
Qed.

Lemma low_set_group m h : kind_ok (kind h) -> low_machine m -> low_machine (set_group m h).
Proof.
  intros Hk (T & W & I & X & G). unfold set_group, with_groups; simpl.
  split; [exact T | split; [exact W | split; [exact I | split; [exact X |]]]].
  intros x Hx. apply in_map_iff in Hx as [y [<- Hy]]. destruct (same_path (gid y) (gid h)); [assumption | apply G; assumption].
Qed.

Lemma low_tell_in m g f x : low_machine m -> low_machine (tell_in m g f x).
Proof.
  intro L. unfold tell_in. destruct (find_group m g) as [h |] eqn:E; [| assumption].
  apply low_set_group; [| assumption]. simpl. apply find_group_some in E as [Hin _]. apply L. assumption.
Qed.

Lemma low_told_in m g f v m' : told_in improve m g f v = Some m' -> low_machine m -> low_machine m'.
Proof. intros T L. destruct (told_in_shape improve m g f v m' T) as [-> | [x ->]]; [assumption | apply low_tell_in; assumption]. Qed.

Lemma low_cleared m g : low_machine m -> low_machine (cleared m g).
Proof.
  intros (T & W & I & X & G). unfold cleared; simpl. split; [| split; [| split; [| split]]].
  - intros t Ht. apply filter_In in Ht as [Ht _]. auto.
  - intros e He. apply filter_In in He as [He _]. auto.
  - rewrite I. reflexivity.
  - rewrite X. reflexivity.
  - intros h Hh. apply filter_In in Hh as [Hh _]. auto.
Qed.

Lemma low_moved t g : low t -> low (moved t g).
Proof. intros [S F]. split; assumption. Qed.

Lemma low_rehomed m g n : low_machine m -> low_machine (rehomed m g n).
Proof.
  intros (T & W & I & X & G). unfold rehomed; simpl. split; [| split; [| split; [| split]]].
  - intros t Ht. apply in_map_iff in Ht as [t0 [<- Ht0]]. apply low_moved. auto.
  - intros e He. apply in_map_iff in He as [[[a k] t0] [<- Ht0]]. simpl. apply low_moved. apply (W _ Ht0).
  - rewrite I. reflexivity.
  - assumption.
  - intros h Hh. apply in_map_iff in Hh as [h0 [<- Hh0]]. simpl. auto.
Qed.

Lemma low_resume m g r a : low_machine m -> low_machine (resume m g r a).
Proof.
  intros L. pose proof L as (T & W & I & X & G). unfold resume.
  destruct (List.find (fun e => same_path (fst (fst e)) g) (awaiting m)) as [[[x k] t] |] eqn:E; [| assumption].
  apply find_some in E as [Ein _]. pose proof (W _ Ein) as [S F]. simpl in S, F.
  unfold with_awaiting, with_tasks; simpl. split; [| split; [| split; [exact I | split; [exact X | exact G]]]].
  - intros u [<- | Hu]; [split; simpl; assumption | auto].
  - intros e He. apply filter_In in He as [He _]. auto.
Qed.

Lemma low_said m s : low_machine m -> low_machine (with_said m s).
Proof. intros (T & W & I & X & G). unfold with_said; simpl. split; [exact T | split; [exact W | split; [exact I | split; [exact X | exact G]]]]. Qed.

Lemma low_verdicts m v : low_machine m -> low_machine (with_verdicts m v).
Proof. intros (T & W & I & X & G). unfold with_verdicts; simpl. split; [exact T | split; [exact W | split; [exact I | split; [exact X | exact G]]]]. Qed.

Lemma low_ended m g why r : low_machine m -> low_machine (ended m g why r).
Proof.
  intro L. pose proof L as (T & W & I & X & G). unfold ended. cbv zeta. rewrite X. simpl. apply low_resume.
  destruct (kind_of m g), why; repeat first [apply low_said | apply low_verdicts | apply low_cleared | assumption].
Qed.

Lemma low_drop m g w : low_machine m -> low_machine (drop m g w).
Proof. apply low_ended. Qed.

Lemma low_conflict m g w : low_machine m -> low_machine (conflict m g w).
Proof. apply low_drop. Qed.

Lemma low_joins m u xs m1 : joins improve m u xs = inl m1 -> low_machine m -> low_machine m1.
Proof.
  revert m1. induction xs as [| [f v] xs IH]; intros m1 E L; simpl in E.
  - injection E as <-. assumption.
  - destruct (joins improve m u xs) as [m0 |] eqn:E0; [| discriminate]. simpl in E.
    destruct (told_in improve m0 u f v) as [m2 |] eqn:T; [| discriminate]. injection E as <-.
    apply (low_told_in m0 u f v); [assumption | apply IH; auto].
Qed.

Lemma low_keep m g v : low_machine m -> low_machine (keep improve m g v).
Proof.
  intro L. unfold keep. cbv zeta. rewrite join_into_joins.
  destruct (joins improve m (up_of m g) (rev (view_layer (layer_of m g)))) as [m1 | [f w]] eqn:E; [| apply low_conflict; assumption].
  pose proof (low_joins _ _ _ _ E L) as L1.
  apply low_resume.
  assert (L2 : low_machine (match find_group m1 (up_of m g) with
                            | Some h => set_group m1 (Group (gid h) (up h) (kind h) (layer h) (made_of m g ++ made h) (main h) (ends h))
                            | None => m1 end)).
  { destruct (find_group m1 (up_of m g)) as [h |] eqn:Eh; [| assumption].
    apply low_set_group; [simpl | assumption]. apply find_group_some in Eh as [Hin _]. apply L1. assumption. }
  pose proof (low_rehomed _ g (up_of m g) L2) as (T & W & I & X & G).
  simpl. split; [exact T | split; [exact W | split; [exact I | split]]].
  - simpl in X |- *. rewrite X. reflexivity.
  - intros h Hh. apply filter_In in Hh as [Hh _]. auto.
Qed.

Lemma low_task_in m i t : low_machine m -> nth_error (tasks m) i = Some t -> low t.
Proof. intros (T & _) Hi. apply T. eapply nth_error_In. eassumption. Qed.

Lemma low_stays t p : low t -> low (stays t p).
Proof. intros [S F]. split; assumption. Qed.
Lemma low_goes_on t p : low t -> low (goes_on t p).
Proof. intros [S F]. split; assumption. Qed.

Lemma low_attempted m i t body k kd :
  low_machine m -> nth_error (tasks m) i = Some t -> kind_ok kd -> low_machine (attempted m i t body k kd).
Proof.
  intros L Hi Hk. pose proof (low_task_in m i t L Hi) as [S F].
  assert (L1 : low_machine (replace m i [])) by (apply low_replace; [intros u [] | assumption]).
  unfold attempted. cbv zeta.
  pose proof L1 as (T & W & I & X & G).
  destruct kd; try contradiction.
  all: (simpl; split; [| split; [| split; [exact I | split; [exact X |]]]];
        [ intros u [<- | Hu]; [split; simpl; [assumption | intros ? ? ? ? ? ? ? [E | []]; discriminate] | auto]
        | intros e [<- | He]; [split; simpl; assumption | auto]
        | intros h [<- | Hh]; [exact Logic.I | auto] ]).
Qed.

Lemma low_back_to m i t r : low_machine m -> nth_error (tasks m) i = Some t -> low_machine (back_to improve declare m i t r).
Proof.
  intros L Hi. pose proof (low_task_in m i t L Hi) as [S F].
  assert (L0 : low_machine (replace m i [])) by (apply low_replace; [intros u [] | assumption]).
  unfold back_to. destruct (stack t) as [| fr rest] eqn:Es; [assumption |].
  destruct fr as [k q sc fo op pl st | g | q a | b].
  - assert (Hst : st = 0) by (apply (F k q sc fo op pl st); try rewrite Es; left; reflexivity).
    assert (Hr : forall k' q' sc' fo' op' pl' st', In (Back k' q' sc' fo' op' pl' st') rest -> st' = 0)
      by (intros; apply (F k' q' sc' fo' op' pl' st'); try rewrite Es; right; assumption).
    destruct q; apply low_replace; try assumption; intros u [<- | []]; split; simpl; assumption.
  - destruct (find_group m g) as [h |] eqn:Eh; [| assumption].
    assert (L1 : low_machine (set_group (replace m i []) (Group (gid h) (up h) (kind h) (layer h) (made h) (Some r) (place_of t)))).
    { apply low_set_group; [simpl | assumption]. apply find_group_some in Eh as [Hin _]. apply L. assumption. }
    destruct r; [destruct (round_kept declare _); [apply low_keep |] |]; assumption.
  - destruct (agrees declare q a r); [assumption | apply low_conflict; assumption].
  - apply low_keep, low_verdicts. assumption.
Qed.

Lemma low_step_task m i t m' :
  low_machine m -> nth_error (tasks m) i = Some t -> step_task improve final cells_of rule declare m i t = Some m' -> low_machine m'.
Proof.
  intros L Hi E. destruct D as [Da Ds]. pose proof (low_task_in m i t L Hi) as Lt. pose proof Lt as [S F].
  assert (R1 : forall p, low_machine (replace m i [stays t p])) by (intro; apply low_replace; [intros u [<- | []]; apply low_stays, Lt | assumption]).
  assert (R2 : forall p, low_machine (replace m i [goes_on t p])) by (intro; apply low_replace; [intros u [<- | []]; apply low_goes_on, Lt | assumption]).
  unfold step_task in E. destruct (prog_of t) as [r | q k | f v k | q us a k | p body k | body k] eqn:Ep.
  - destruct (stack t) as [| [] [|]]; try (injection E as <-; apply low_back_to; assumption).
    destruct (_ || _); [discriminate | injection E as <-; apply low_back_to; assumption].
  - destruct q as [f v | f | q us | | l | l | l | c | kd].
    + destruct (seen improve m t (fact_code f)); [| discriminate]. destruct (at_least _ _ _ _); [| discriminate].
      injection E as <-. apply R1.
    + destruct (seen improve m t (fact_code f)); [| discriminate]. destruct (final _ _); [| discriminate].
      injection E as <-. apply R1.
    + injection E as <-. destruct (_ && _); [apply R2 |].
      unfold enter_rule. destruct (view_of (scope_of t) us) as [v |]; [| apply R2].
      destruct (find (open_of t) (key_of q v)) as [[a |] |]; try apply R2.
      rewrite Da. apply low_replace; [| assumption].
      intros u [<- | []]. split; simpl; [apply Ds |].
      intros k0 q0 sc fo op pl st [Eb | Hb]; [injection Eb as _ _ _ _ _ _ <-; assumption | apply (F _ _ _ _ _ _ _ Hb)].
    + injection E as <-. apply R1.
    + injection E as <-. apply R1.
    + injection E as <-. apply R1.
    + injection E as <-. apply R1.
    + injection E as <-. apply R1.
    + injection E as <-. destruct kd; [| apply R2].
      destruct (find_group m (group_of t)) as [h |] eqn:Eh; [| apply R2].
      apply low_replace; [intros u [<- | []]; apply low_goes_on, Lt |]. apply low_set_group; [simpl | assumption].
      apply find_group_some in Eh as [Hin _]. apply L. assumption.
  - destruct (holds_no_hole cells_of f v); simpl in E; [| injection E as <-; apply low_conflict; assumption].
    destruct (made_here m (group_of t) (fact_code f)).
    + destruct (told_in improve m (group_of t) (fact_code f) v) as [m1 |] eqn:T; injection E as <-; [| apply low_conflict; assumption].
      apply low_replace; [intros u [<- | []]; apply low_stays, Lt | apply (low_told_in m _ _ _ m1 T L)].
    + destruct (_ || _); [injection E as <-; apply low_conflict; assumption |].
      destruct (negb _); [discriminate |]. destruct (held improve m (group_of t) (fact_code f)); [| discriminate].
      destruct (improve _ _ v); [| injection E as <-; apply low_conflict; assumption].
      destruct (Nat.eqb _ _); [injection E as <-; apply R1 | discriminate].
  - rewrite Ds in E. simpl in E. injection E as <-. apply low_replace; [| assumption].
    intros u [<- | [<- | []]]; [apply low_goes_on, Lt | split; simpl; [assumption | intros ? ? ? ? ? ? ? [Eb | []]; discriminate]].
  - destruct (entered_put t p) as [[sc' fo'] |]; injection E as <-; [| apply R2].
    apply low_replace; [| assumption]. intros u [<- | []]. split; simpl; [assumption |].
    intros k0 q0 sc fo op pl st [Eb | Hb]; [injection Eb as _ _ _ _ _ _ <-; assumption | apply (F _ _ _ _ _ _ _ Hb)].
  - rewrite S in E. simpl in E. injection E as <-. apply low_attempted; try assumption.
    destruct (_ && _ && _); exact Logic.I.
Qed.

Lemma least_at_none {A} (ok : A -> bool) (lt : A -> A -> bool) l : (forall x, In x l -> ok x = false) -> least_at ok lt l = None.
Proof.
  intro H. unfold least_at, least. replace (filter (fun e => ok (snd e)) (indexed l)) with (@nil (nat * A)); [reflexivity |].
  symmetry. apply filter_none. intros [i x] Hin. simpl. apply H. apply in_indexed in Hin. eapply nth_error_In. eassumption.
Qed.

Lemma low_group_step m g m' :
  low_machine m -> group_step improve final cells_of rule declare m g = Some m' -> low_machine m'.
Proof.
  intros L E. pose proof L as (T & W & I & X & G). unfold group_step in E.
  destruct (negb (settled _ _ _ _ _ m g)); [discriminate |].
  destruct (find_group m g) as [h |] eqn:Eh; [| discriminate].
  destruct (deferring _ _ _ _ _ m h); [discriminate |]. cbv zeta in E.
  rewrite least_at_none in E.
  2: { intros t Ht. destruct (T t Ht) as [S _]. unfold opener. destruct (prog_of t); rewrite ?S; apply andb_false_r. }
  rewrite I in E. unfold least_at, least in E. simpl in E.
  assert (Hk : kind_ok (kind h)) by (apply find_group_some in Eh as [Hin _]; apply G; assumption).
  assert (Rf : forall m0, match least (fun a b => earlier a b) (stuck_inside m g) with
                          | Some c => Some (drop (with_said m (waited m c ++ said m)) c None) | None => None end = Some m0 ->
                          low_machine m0).
  { intros m0 E0. destruct (least _ _); [injection E0 as <-; apply low_drop, low_said; assumption | discriminate]. }
  destruct (main h) as [[v | d] |], (kind h); simpl in Hk; try contradiction;
    try (injection E as <-; apply low_ended; assumption);
    try (apply Rf; assumption).
  all: destruct (negb _); [injection E as <-; apply low_keep; assumption | apply Rf; assumption].
Qed.

Lemma low_conductor blocks given answered : low_machine (conductor blocks given answered).
Proof.
  unfold conductor. cbv zeta. split; [| split; [intros e [] | split; [reflexivity | split; [reflexivity |]]]]; simpl.
  - intros t Ht. apply in_map_iff in Ht as [e [<- _]]. split; [reflexivity |]. simpl. intros ? ? ? ? ? ? ? [Eb | []]; discriminate.
  - intros h Hh. apply in_app_iff in Hh as [Hh | [<- | []]]; [| exact Logic.I].
    apply in_map_iff in Hh as [e [<- _]]. exact Logic.I.
Qed.

Lemma low_step m m' : low_machine m -> In m' (enabled improve final cells_of rule declare m) -> low_machine m'.
Proof.
  intros L E. destruct (in_enabled improve final cells_of rule declare m m' E) as [[i [t [Hi St]]] | [h [_ [_ Gs]]]].
  - eapply low_step_task; eassumption.
  - eapply low_group_step; eassumption.
Qed.

Theorem reached_plain_proof m : reached improve final cells_of rule declare m -> plain m.
Proof.
  intros [blocks [given [answered R]]]. apply low_plain.
  assert (L : low_machine (conductor blocks given answered)) by apply low_conductor.
  revert L. revert R. generalize (conductor blocks given answered) as m0. intros m0 R L.
  induction R as [x | x y z Hs R IH]; [assumption |]. apply IH. apply (low_step x); assumption.
Qed.

End Plain.
