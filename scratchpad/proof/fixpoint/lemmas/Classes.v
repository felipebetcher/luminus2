(* A class is the connected component of the equations' graph
   (`class_in`): what `equal_through` reaches from a value is connected
   to it, and closed under every equation, so `same_class` is an
   equivalence, and a closure that holds every equation of another holds
   its classes.

   Closed: a round adds the far end of each equation one end of which is
   seen and the other not. A round that adds something leaves at least
   one more equation with both ends seen, so after at most as many rounds
   as there are equations a round adds nothing, and nothing is left with
   one end seen and the other not. `class_in` gives one round more. *)
From Stdlib Require Import List Bool Arith Lia Relations.
From Proof Require Import Engine EngineLayer1 fixpoint.lemmas.Foundations fixpoint.lemmas.Assembly.
Import ListNotations.

Section Graph.
Variable eqs : list (value * value).

Definition edge (a b : value) : Prop := In (a, b) eqs \/ In (b, a) eqs.
Definition connected := clos_refl_trans value edge.
Definition closed_set (S : list value) : Prop := forall a b, edge a b -> In a S -> In b S.

Definition has (seen : list value) (v : value) : bool := existsb (value_eqb v) seen.
Lemma has_in seen v : has seen v = true <-> In v seen.
Proof.
  unfold has. rewrite existsb_exists. split.
  - intros (x & Hx & E). now apply value_eqb_true in E as ->.
  - intros H. exists v. split; [exact H|apply value_eqb_refl].
Qed.

(* One round from [seen]. *)
Definition round (seen : list value) : list value :=
  flat_map (fun e => let '(a, b) := e in
                     if has seen a && negb (has seen b) then [b]
                     else if has seen b && negb (has seen a) then [a] else []) eqs.

Lemma through_round n seen :
  equal_through (S n) eqs seen = match round seen with [] => seen | _ => equal_through n eqs (round seen ++ seen) end.
Proof. reflexivity. Qed.

(* What a round adds is the far end of an equation from what is seen. *)
Lemma round_far seen u : In u (round seen) -> exists v, In v seen /\ edge v u.
Proof.
  unfold round. intros H. apply in_flat_map in H as ([a b] & He & H).
  destruct (has seen a && negb (has seen b)) eqn:E1.
  - destruct H as [<-|[]]. apply andb_prop in E1 as [Ha _]. exists a. split; [now apply has_in|now left].
  - destruct (has seen b && negb (has seen a)) eqn:E2; [|contradiction].
    destruct H as [<-|[]]. apply andb_prop in E2 as [Hb _]. exists b. split; [now apply has_in|now right].
Qed.

(* An equation with one end seen and the other not has its far end in
   the round. *)
Lemma round_takes seen a b : edge a b -> In a seen -> ~ In b seen -> In b (round seen).
Proof.
  intros He Ha Hb. apply has_in in Ha. assert (Nb : has seen b = false) by (destruct (has seen b) eqn:E; [now apply has_in in E|reflexivity]).
  unfold round. apply in_flat_map. destruct He as [He|He].
  - exists (a, b). split; [exact He|]. rewrite Ha, Nb. now left.
  - exists (b, a). split; [exact He|]. rewrite Nb, Ha. cbn. now left.
Qed.

(* Everything reached is connected to something seen at the start. *)
Lemma through_connected n seen u : In u (equal_through n eqs seen) -> exists v, In v seen /\ connected v u.
Proof.
  revert seen. induction n as [|n IH]; intros seen H; [exists u; split; [exact H|apply rt_refl]|].
  rewrite through_round in H. destruct (round seen) as [|r rs] eqn:R; [exists u; split; [exact H|apply rt_refl]|].
  rewrite <- R in H. destruct (IH _ H) as (v & Hv & C). apply in_app_or in Hv as [Hv|Hv].
  - destruct (round_far seen v Hv) as (w & Hw & E). exists w. split; [exact Hw|]. eapply rt_trans; [apply rt_step, E|exact C].
  - exists v. split; [exact Hv|exact C].
Qed.

(* The equations not yet inside what is seen. *)
Definition inside (seen : list value) (e : value * value) : bool := has seen (fst e) && has seen (snd e).
Definition outside (seen : list value) : nat := length (filter (fun e => negb (inside seen e)) eqs).

Lemma filter_fewer {A} (f g : A -> bool) l :
  (forall x, In x l -> g x = true -> f x = true) -> (exists x, In x l /\ f x = true /\ g x = false) ->
  length (filter g l) < length (filter f l).
Proof.
  induction l as [|x l IH]; intros Hfg (y & Hy & Fy & Gy); [contradiction|].
  assert (Le : forall l', (forall x, In x l' -> g x = true -> f x = true) -> length (filter g l') <= length (filter f l')).
  { induction l' as [|z l' IH']; intros H; [constructor|]. cbn.
    destruct (g z) eqn:G; [rewrite (H z (or_introl eq_refl) G); cbn; apply le_n_S, IH'; intros; apply H; [now right|assumption]|].
    destruct (f z); cbn; [apply le_S|]; apply IH'; intros; apply H; [now right|assumption|now right|assumption]. }
  cbn. destruct Hy as [<-|Hy].
  - rewrite Fy, Gy. cbn. apply le_n_S, Le. intros; apply Hfg; [now right|assumption].
  - destruct (g x) eqn:G; [rewrite (Hfg x (or_introl eq_refl) G); cbn; apply le_n_S, IH|].
    + intros; apply Hfg; [now right|assumption].
    + exists y; auto.
    + destruct (f x); cbn; [apply le_S|]; apply IH; try (intros; apply Hfg; [now right|assumption]); exists y; auto.
Qed.

(* A round that adds something brings one more equation inside. *)
Lemma round_brings_inside seen r rs : round seen = r :: rs -> outside (round seen ++ seen) < outside seen.
Proof.
  intros R. unfold outside. apply filter_fewer.
  - intros e _ G. apply negb_true_iff in G. apply negb_true_iff. destruct (inside seen e) eqn:I; [|reflexivity].
    exfalso. unfold inside in *. apply andb_prop in I as [I1 I2]. apply has_in in I1, I2.
    assert (T : has (round seen ++ seen) (fst e) && has (round seen ++ seen) (snd e) = true)
      by (apply andb_true_intro; split; apply has_in, in_or_app; now right).
    congruence.
  - assert (Hr : In r (round seen)) by (rewrite R; now left).
    destruct (round_far seen r Hr) as (v & Hv & E).
    assert (Nr : ~ In r seen).
    { intros Hin. unfold round in Hr. apply in_flat_map in Hr as ([a b] & _ & H).
      destruct (has seen a && negb (has seen b)) eqn:E1.
      - destruct H as [<-|[]]. apply andb_prop in E1 as [_ N]. apply negb_true_iff in N. apply has_in in Hin. congruence.
      - destruct (has seen b && negb (has seen a)) eqn:E2; [|contradiction].
        destruct H as [<-|[]]. apply andb_prop in E2 as [_ N]. apply negb_true_iff in N. apply has_in in Hin. congruence. }
    destruct E as [E|E]; [exists (v, r)|exists (r, v)]; split; try exact E; unfold inside; cbn;
      (split; [apply negb_true_iff; apply andb_false_iff; ((right; destruct (has seen r) eqn:H; [apply has_in in H; contradiction|reflexivity])
                                                        || (left; destruct (has seen r) eqn:H; [apply has_in in H; contradiction|reflexivity]))
              |apply negb_false_iff, andb_true_intro; split; apply has_in, in_or_app; auto]).
Qed.

(* With more rounds than equations outside, what is reached is closed. *)
Lemma through_closed n seen : outside seen < n -> closed_set (equal_through n eqs seen).
Proof.
  revert seen. induction n as [|n IH]; intros seen Hn; [lia|].
  rewrite through_round. destruct (round seen) as [|r rs] eqn:R.
  - intros a b E Ha. destruct (has seen b) eqn:Hb; [now apply has_in in Hb|].
    assert (Nb : ~ In b seen) by (intros H; apply has_in in H; congruence).
    pose proof (round_takes seen a b E Ha Nb) as T. rewrite R in T. contradiction.
  - rewrite <- R. apply IH. pose proof (round_brings_inside seen r rs R). lia.
Qed.

Lemma closed_connected S v u : closed_set S -> In v S -> connected v u -> In u S.
Proof. intros C Hv K. induction K as [a b E|a|a b c _ IH1 _ IH2]; auto. eapply C; eassumption. Qed.

Lemma connected_sym a b : connected a b -> connected b a.
Proof.
  intros K. induction K as [a b [E|E]|a|a b c _ IH1 _ IH2].
  - apply rt_step. now right.
  - apply rt_step. now left.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.
End Graph.

(* ------------------------------------------------------------ classes *)

Definition pairs (l : list equality) := map (fun e => (one e, other e)) l.

Lemma class_in_eq l v : class_in l v = equal_through (S (length (pairs l))) (pairs l) [v].
Proof. reflexivity. Qed.

Lemma class_closed l v : closed_set (pairs l) (class_in l v).
Proof.
  rewrite class_in_eq. apply through_closed. unfold outside.
  assert (length (filter (fun e => negb (inside [v] e)) (pairs l)) <= length (pairs l)) by apply filter_length_le.
  lia.
Qed.

Lemma class_has l v : In v (class_in l v).
Proof. apply through_keeps. now left. Qed.

(* A value's class is what is connected to it. *)
Lemma class_iff l v u : In u (class_in l v) <-> connected (pairs l) v u.
Proof.
  split.
  - intros H. rewrite class_in_eq in H. destruct (through_connected _ _ _ _ H) as (w & [<-|[]] & K). exact K.
  - intros K. exact (closed_connected _ _ _ _ (class_closed l v) (class_has l v) K).
Qed.

Lemma in_class_same s g a b : same_class s g a b = true <-> In b (class_of s g a).
Proof. unfold same_class. apply (has_in (class_of s g a) b). Qed.

Lemma same_class_sym s g a b : same_class s g a b = true -> same_class s g b a = true.
Proof. rewrite !in_class_same. unfold class_of. rewrite !class_iff. apply connected_sym. Qed.

Lemma same_class_trans s g a b c : same_class s g a b = true -> same_class s g b c = true -> same_class s g a c = true.
Proof. rewrite !in_class_same. unfold class_of. rewrite !class_iff. apply rt_trans. Qed.

(* A closure that joins the two sides of every equality of another holds
   every class of the other. *)
Lemma classes_grow l1 l2 v u :
  (forall e, In e l1 -> In (other e) (class_in l2 (one e))) -> In u (class_in l1 v) -> In u (class_in l2 v).
Proof.
  intros H. rewrite !class_iff. intros K. induction K as [a b E|a|a b c _ IH1 _ IH2].
  - destruct E as [E|E]; apply in_map_iff in E as (e & Ee & He); injection Ee as <- <-;
      specialize (H e He); rewrite class_iff in H; [exact H|now apply connected_sym].
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.
